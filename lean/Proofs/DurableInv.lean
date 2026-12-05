/-
  DurableInv — the full writer-side durable model and the
  F8 durability invariant (PROOF-PLAN.md §4.2, §6.2 item 2
  [= §6.2.2], TODO-PROOF.md S4.1).

  `Proofs/Durable.lean` (S0.6) is deliberately minimal: it
  exhibits End-durability and publish-torn, but checkpoint
  completion, the truncation-licensing meta publish,
  truncation itself, and `open`/recovery are not steps
  there (its header says so). This module is the Stage 4
  extension layer: a richer state `WState` wrapping a
  `DurableState`, with its own total step function `wnext`
  whose labels lift the S0.6 writer steps and add

  - `endCkpt`: a checkpoint completes — an EndCheckpoint
    record is appended and the whole pending tail flushed
    (a checkpoint is complete when its End record is
    durable, §2), carrying its truncation bound `T`;
  - `publish m role`: a meta publish, where `role` marks a
    truncation-licensing publish (carrying the bound `T`
    and the EndCheckpoint `E` it names, with `T ≤ E`) as
    opposed to an ordinary publish;
  - `endPublish` and `crash`: the publish lands (by
    completion or by a landed crash resolution), and only
    then does the named bound become durable fact;
  - `truncate`: segment-granular deletion of the leading
    segments wholly below the named bound, never the
    current (last) segment;
  - `openRung1` / `openRung2` / `republishRung2`: the
    §6.5 ladder as steps — load from the selected copy;
    reconstruct when both copies are invalid but the log
    is present; the rung-2 republish of fresh generation-1
    copies (atomic here: the design performs it
    sequentially and it truncates nothing, so a crash
    during it lands back in rung 2 — §4.2 — which the
    atomic step abstracts).

  ## LSN convention

  S0.6 indices are positions in the *current* flattened
  stream; truncation deletes a prefix, so the extension
  tracks global LSNs: a record's global LSN is
  `w.deleted + (its index in w.d)`, where `deleted` counts
  the records truncation has removed. Page stamps in
  `WState` executions are global LSNs, and the WAL rule
  below is stated against the global flush frontier
  `deleted + flushedUpto` — which is invariant under
  truncation, as the real global frontier is. (At
  `deleted = 0` this is exactly `Durable.durableOk`'s WAL
  clause; the S0.6 predicate itself is not preserved by
  truncation, because its frontier is the local length.
  This is the one place the extension necessarily
  restates an S0.6 clause in global form; no S0.6
  definition is changed.)

  ## The F8 invariant

  `F8 w` (carried as the Bool `f8Ok`) is §6.2 item 2's
  invariant, in inductive form (§4.2): it holds at the
  created-database initial state and is preserved by
  every `wnext` step, open/recovery steps included
  (`f8_initial`, `f8_step`, `f8_of_execution`). Its
  components:

  - **WAL rule** (`walOk`): every page's target stamp is
    at most the global flush frontier; plus the publish
    discipline (`pubOk`: at most one publish in flight)
    and write-back monotonicity (`wbMonoOk`: an in-flight
    write-back's previous stamp never exceeds its new
    stamp — the fact the crash-absent resolution needs).
  - **(i) a valid meta copy always exists** (`validOk`):
    `selectedMeta` is `some`. The initial state is the
    *created* database, whose genesis copy (generation 0,
    copy A) is intact — before creation there is no
    database and `open` on the S0.6-empty state is the
    pinned degenerate F case, not a state of this model.
    Rung-2 states (both copies invalid) violate this
    component by definition; they are reachable only from
    outside the invariant (the out-of-model corruption
    the ladder defends against), and indeed the rung-2
    steps below are never enabled at an `F8` state —
    preservation is stated and proved uniformly over all
    steps regardless.
  - **(ii) the loaded-from copy is never the next
    publish target** (`loadOk` + `targetOk`): `loadedFrom`
    records the copy the most recent `open` loaded from,
    and is updated when a publish lands (the published
    copy is then the current one — the copy a fresh
    `open` would load from). `loadOk` keeps `loadedFrom`
    coherent with the selected copy; `targetOk` is the
    component in its §4.2 form, and
    `f8_publish_target_ne_loaded` projects it.
  - **(iii) the retained log keeps the last truncating
    checkpoint's EndCheckpoint** (`truncOk`): if
    `lastTrunc = E`, the record at global LSN `E` is
    still retained and is an EndCheckpoint. Truncation
    can never delete it: a truncation's bound satisfies
    `T ≤ E` of its own checkpoint (§2), and it deletes
    only records below its bound.
  - **Log-start, named ≤ actual** (`namedOk` +
    `boundOk`): the carried form of §2's weakened fact.
    `namedStart` (recorded when a truncation-licensing
    publish lands) is the start of the segment containing
    the bound. At every state it is either already at or
    behind the actual first retained segment
    (`namedStart ≤ deleted`) or still the start of a
    retained segment — the named segment is never
    partially deleted; and `boundOk` carries the other
    half of §2's form: everything ever deleted lies
    below the bound that licensed its deletion
    (`deleted ≤ truncBound`), i.e. no record `≥ T` is
    ever deleted. After the licensed truncation runs,
    the first form collapses to `namedStart ≤ deleted`
    exactly as §2 states.

  The FPI side condition of the S0.6 header (an FPI
  at/after recLSN precedes every span record for the
  page) is S4.4's, not this module's: page contents are
  still only stamps here.
-/

import Proofs.Model
import Proofs.Durable
import Proofs.P2Statement
import Proofs.WellFormed

namespace DurableInv

open Model Durable

/-! ### The extended state -/

/-- The Stage 4 writer state: an S0.6 durable state plus
the bookkeeping the full protocol carries — which copy
`open` loaded from, the in-flight publish (its target
copy and, for a truncation-licensing publish, the bound
and EndCheckpoint it will name once durable), the bound
and EndCheckpoint named by the currently durable meta,
the log start that meta names, the count of records
truncation has deleted from the front (the global-LSN
offset), and the last truncating checkpoint's
EndCheckpoint and bound. -/
structure WState where
  d : DurableState
  loadedFrom : Option Nat
  inflight : Option (Nat × Option (Nat × Nat))
  named : Option (Nat × Nat)
  namedStart : Nat
  deleted : Nat
  lastTrunc : Option Nat
  truncBound : Option Nat
  deriving DecidableEq

/-- The created database: genesis meta copy (generation
0) intact in copy A, empty log, nothing deleted. -/
def initialW : WState :=
  { d := { initialDurable with metaA := .intact ⟨0, none⟩ },
    loadedFrom := none, inflight := none, named := none,
    namedStart := 0, deleted := 0, lastTrunc := none,
    truncBound := none }

/-- The global flush frontier: records with global LSN
below this are durable. Invariant under truncation. -/
def globalFlushed (w : WState) : Nat :=
  w.deleted + flushedUpto w.d

/-- The copy `open` would load from: the intact copy
selection picks (higher generation; A on a tie), as an
index (`0` = A, `1` = B). Mirrors `selectedMeta`. -/
def selCopy (d : DurableState) : Option Nat :=
  match intactMeta d.metaA, intactMeta d.metaB with
  | some a, some b => if a.gen ≥ b.gen then some 0 else some 1
  | some _, none => some 0
  | none, some _ => some 1
  | none, none => none

/-- The record at global LSN `g`, if retained. -/
def recAt (w : WState) (g : Nat) : Option LogRec :=
  if w.deleted ≤ g then (durableRecs w.d)[g - w.deleted]?
  else none

/-- Is the record at global LSN `g` a retained
EndCheckpoint? -/
def endAt (w : WState) (g : Nat) : Bool :=
  match recAt w g with
  | some r => isEndCheckpoint r
  | none => false

/-- Global LSNs of the starts of the retained segments,
oldest first. -/
def segStarts : Nat → List (List LogRec) → List Nat
  | _, [] => []
  | b, s :: ss => b :: segStarts (b + s.length) ss

/-- The named log start for a bound (§2's
`log_start_for_bound`, at this abstraction): the start
of the segment containing `bound` — the largest retained
segment start at most `bound`, or the first retained
start itself when `bound` precedes it. -/
def segStartLe (w : WState) (bound : Nat) : Nat :=
  (segStarts w.deleted w.d.segs).foldl
    (fun acc s => if s ≤ bound then max acc s else acc) w.deleted

/-! ### Truncation's segment walk -/

/-- How many leading segments a truncation with
`allowance` deletable records removes: whole segments
whose records all lie within the allowance, and never
the last (current) segment. -/
def dropCount : List (List LogRec) → Nat → Nat
  | [], _ => 0
  | [_], _ => 0
  | s :: rest, allowance =>
    if s.length ≤ allowance then
      1 + dropCount rest (allowance - s.length)
    else 0

/-- The records a `dropCount` truncation removes. -/
def droppedLen (segs : List (List LogRec)) (allowance : Nat) : Nat :=
  (segs.take (dropCount segs allowance)).flatten.length

/-! ### Labels and the step function -/

/-- A labelled step of the full writer model. `lift`
carries the S0.6 writer steps that touch neither meta
copies nor the segment prefix (append, flush, rotate,
write-back and its landing — the WAL guard is restated
globally for `writeBack`, see `wnext`); publish and
crash are their own labels because the extension's
bookkeeping rides on them. -/
inductive WLabel where
  /-- An S0.6 writer step: `appendRec`, `flushLog`,
  `rotateSeg`, or `landWriteBack`. -/
  | lift (l : DLabel)
  /-- Write page `p` back at (global) stamp `stamp`:
  enabled only once the log is flushed past the stamp
  (the WAL rule as a guard). -/
  | writeBack (p : Nat) (stamp : Nat)
  /-- A checkpoint completes: append an EndCheckpoint
  record and flush the whole pending tail. `bound` is
  the checkpoint's truncation bound `T` (its provenance
  — the min of redo start, ATT minimum, and `B` — is
  S4.2's; here only `T ≤ E` is carried). -/
  | endCkpt (bound : Nat)
  /-- Begin publishing meta `m`. `role = some (T, E)`
  marks a truncation-licensing publish naming the
  EndCheckpoint at global LSN `E` with bound `T`. -/
  | publish (m : Meta) (role : Option (Nat × Nat))
  /-- An in-flight publish completes without a crash. -/
  | endPublish
  /-- Crash: the volatile tail is lost; in-flight writes
  resolve as the label says. -/
  | crash (metaRes : MetaRes) (pageRes : List (Nat × PageRes))
  /-- Truncate below the named bound: delete the leading
  segments wholly below it, never the current segment. -/
  | truncate
  /-- Open, rung 1: load from the selected copy. -/
  | openRung1
  /-- Open, rung 2: both copies invalid, log present —
  reconstruction begins (a read; no durable change). -/
  | openRung2
  /-- The rung-2 republish: fresh generation-1 copies in
  both slots, naming the retained log's last
  EndCheckpoint if any. Atomic (see the header). -/
  | republishRung2
  deriving DecidableEq

/-- Is this S0.6 label one `lift` may carry? -/
def liftable : DLabel → Bool
  | .appendRec _ => true
  | .flushLog => true
  | .rotateSeg => true
  | .landWriteBack _ => true
  | _ => false

/-- Apply a landing publish's bookkeeping: the published
copy becomes the loaded-from (current) copy, and a
truncation-licensing publish's bound becomes the named
bound, with its named log start. -/
def landPublish (w : WState) (t : Nat)
    (role : Option (Nat × Nat)) : WState :=
  match role with
  | some (bound, e) =>
    { { { { w with loadedFrom := some t } with inflight := none }
        with named := some (bound, e) }
        with namedStart := segStartLe w bound }
  | none =>
    { { w with loadedFrom := some t } with inflight := none }

/-- The extended step function: the unique successor of
a labelled step from `w`, or `none` when not enabled. -/
def wnext (w : WState) : WLabel → Option WState
  | .lift l =>
    if liftable l then
      match dnext w.d l with
      | some d' => some { w with d := d' }
      | none => none
    else none
  | .writeBack p stamp =>
    if stamp > globalFlushed w then none
    else match pageState w.d p with
      | some (.stable old) =>
        if old ≤ stamp then
          some { w with
            d := { w.d with
              pages := Model.aset w.d.pages p (.writing (some old) stamp) } }
        else none
      | some (.writing _ _) => none
      | none =>
        some { w with
          d := { w.d with
            pages := Model.aset w.d.pages p (.writing none stamp) } }
  | .endCkpt _bound =>
    -- Append the EndCheckpoint record and flush: both
    -- S0.6 steps are always enabled, in this order. The
    -- checkpoint protocol is sequential: no meta publish
    -- is in flight while a checkpoint completes.
    if w.inflight ≠ none then none
    else match dnext w.d (.appendRec ⟨.endCheckpoint, 0⟩) with
      | some d₁ =>
        match dnext d₁ .flushLog with
        | some d₂ => some { w with d := d₂ }
        | none => none
      | none => none
  | .publish m role =>
    match role with
    | some (bound, e) =>
      if bound ≤ e ∧ endAt w e = true ∧ m.ckpt = some (e - w.deleted) then
        match dnext w.d (.publishMeta m) with
        | some d' =>
          some { { w with d := d' } with
            inflight := some (publishTarget w.d, some (bound, e)) }
        | none => none
      else none
    | none =>
      match dnext w.d (.publishMeta m) with
      | some d' =>
        some { { w with d := d' } with
          inflight := some (publishTarget w.d, none) }
      | none => none
  | .endPublish =>
    match dnext w.d .endPublish with
    | some d' =>
      match w.inflight with
      | some (t, role) => some { (landPublish w t role) with d := d' }
      | none => none
    | none => none
  | .crash metaRes pageRes =>
    match dnext w.d (.crash metaRes pageRes) with
    | some d' =>
      match w.inflight, metaRes with
      | some (t, role), .landed =>
        some { (landPublish w t role) with d := d' }
      | some _, _ => some { { w with d := d' } with inflight := none }
      | none, _ => some { w with d := d' }
    | none => none
  | .truncate =>
    if w.inflight ≠ none then none
    else match w.named with
    | some (bound, e) =>
      if w.deleted ≤ bound ∧ bound ≤ e ∧ endAt w e = true then
        let k := dropCount w.d.segs (bound - w.deleted)
        some { { { { w with
          d := { w.d with segs := w.d.segs.drop k } }
          with deleted :=
            w.deleted + droppedLen w.d.segs (bound - w.deleted) }
          with lastTrunc := some e }
          with truncBound := some bound }
      else none
    | none => none
  | .openRung1 =>
    match selCopy w.d with
    | some c => some { w with loadedFrom := some c }
    | none => none
  | .openRung2 =>
    if (intactMeta w.d.metaA).isNone && (intactMeta w.d.metaB).isNone
        && !w.d.segs.isEmpty && !isPublishing w.d.metaA
        && !isPublishing w.d.metaB then
      some w
    else none
  | .republishRung2 =>
    if (intactMeta w.d.metaA).isNone && (intactMeta w.d.metaB).isNone
        && !isPublishing w.d.metaA && !isPublishing w.d.metaB then
      let m : Meta := ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩
      some { { w with
        d := { { w.d with metaA := .intact m } with metaB := .intact m } }
        with loadedFrom := some 0 }
    else none

/-- The extended step relation, through `wnext`. -/
def WStep (w : WState) (l : WLabel) (w' : WState) : Prop :=
  wnext w l = some w'

/-- Run a finite label sequence from `w`. -/
def wrunFrom (w : WState) : List WLabel → Option WState
  | [] => some w
  | l :: ls => match wnext w l with
    | none => none
    | some w' => wrunFrom w' ls

/-- A full-model execution: `ls` runs from the created
database to `w`. -/
def WExecution (ls : List WLabel) (w : WState) : Prop :=
  wrunFrom initialW ls = some w


/-! ### Auxiliary definitions for the invariant -/

/-- A meta copy is *shallow* if it is not a publish of a
publish: the publish step's guard (no publish in flight)
means a publish's remembered previous content is never
itself mid-publish, and the crash-reverted resolution
needs exactly that. -/
def shallowCopy : MetaCopy → Bool
  | .publishing (.publishing _ _) _ => false
  | _ => true

/-- The generation condition on an in-flight publish:
its meta is the current generation plus one (the publish
step's own guard, carried as an invariant so the landing
steps can see it). -/
def pubGenOk (d : DurableState) (c : MetaCopy) : Prop :=
  ∀ old m, c = MetaCopy.publishing old m → m.gen = currentGen d + 1

/-! ### The F8 invariant -/

/-- **The F8 invariant** (§4.2, §6.2 item 2), as a
structure of named components over `WState`. See the
module header for the reading of each component. -/
structure F8Inv (w : WState) : Prop where
  /-- At most one publish is in flight. -/
  pubDiscipline :
    ¬ (isPublishing w.d.metaA = true ∧ isPublishing w.d.metaB = true)
  /-- WAL rule, global form: no page's target stamp
  exceeds the global flush frontier. -/
  walRule :
    ∀ e ∈ w.d.pages, targetStamp e.2 ≤ globalFlushed w
  /-- An in-flight write-back's previous stamp never
  exceeds its new stamp. -/
  wbMono :
    ∀ e ∈ w.d.pages, ∀ o n, e.2 = .writing (some o) n → o ≤ n
  /-- Neither copy is a publish of a publish. -/
  shallowA : shallowCopy w.d.metaA = true
  shallowB : shallowCopy w.d.metaB = true
  /-- (i) A valid meta copy exists. -/
  validMeta : ∃ m, selectedMeta w.d = some m
  /-- The loaded-from copy is the selected copy. -/
  loadCoherent :
    ∀ c, w.loadedFrom = some c → selCopy w.d = some c
  /-- (ii) The loaded-from copy is never the next
  publish target. -/
  targetNe :
    ∀ c, w.loadedFrom = some c → publishTarget w.d ≠ c
  /-- The in-flight bookkeeping matches the copies:
  a publish is in flight on exactly the recorded
  target copy. -/
  inflightMatch :
    (∀ t role, w.inflight = some (t, role) →
      (t = 0 ∧ isPublishing w.d.metaA = true) ∨
      (t = 1 ∧ isPublishing w.d.metaB = true)) ∧
    (w.inflight = none →
      isPublishing w.d.metaA = false ∧ isPublishing w.d.metaB = false)
  /-- An in-flight publish carries generation
  `currentGen + 1`. -/
  inflightGenA : pubGenOk w.d w.d.metaA
  inflightGenB : pubGenOk w.d w.d.metaB
  /-- The remembered previous content of an in-flight
  publish on copy A, if intact, is strictly older than
  copy B's intact content: A was the publish target,
  and the target rule picks A only when it is strictly
  older (or B has none — excluded by the existential).
  This is what a crash-reverted resolution needs to
  leave the selected copy unchanged. -/
  pubOldOkA :
    ∀ old m m₁, w.d.metaA = MetaCopy.publishing old m →
      intactMeta old = some m₁ →
      ∃ m₂, intactMeta w.d.metaB = some m₂ ∧ m₁.gen < m₂.gen
  /-- The same for a publish on copy B, with the
  non-strict comparison (B is the target on a tie). -/
  pubOldOkB :
    ∀ old m m₁, w.d.metaB = MetaCopy.publishing old m →
      intactMeta old = some m₁ →
      ∃ m₂, intactMeta w.d.metaA = some m₂ ∧ m₁.gen ≤ m₂.gen
  /-- An in-flight truncation-licensing publish still
  names a retained EndCheckpoint at or above its
  bound. (The sequential-protocol guards on `endCkpt`
  and `truncate` are what keep this true: nothing that
  could delete or displace the named record runs while
  a publish is in flight.) -/
  inflightEndOk :
    ∀ t b e, w.inflight = some (t, some (b, e)) →
      b ≤ e ∧ endAt w e = true
  /-- (iii) The last truncating checkpoint's
  EndCheckpoint is retained. -/
  truncRetained :
    ∀ e, w.lastTrunc = some e → w.deleted ≤ e ∧ endAt w e = true
  /-- The named log start is at/behind the actual first
  retained segment, or still a retained segment start. -/
  namedStartOk :
    w.namedStart ≤ w.deleted ∨
      w.namedStart ∈ segStarts w.deleted w.d.segs
  /-- The named log start never exceeds the global
  flush frontier. -/
  namedFrontier : w.namedStart ≤ globalFlushed w
  /-- No record at or above the licensing bound has
  been deleted: everything deleted lies below the bound
  of the truncation that deleted it. -/
  boundOk :
    (w.truncBound = none → w.deleted = 0) ∧
    (∀ b, w.truncBound = some b → w.deleted ≤ b)

/-- `F8 w`: the F8 invariant holds at `w`. -/
def F8 (w : WState) : Prop := F8Inv w

/-- The invariant holds at the created database. -/
theorem f8_initial : F8 initialW := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ⟨⟨0, none⟩, rfl⟩, ?_, ?_, ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (Nat.zero_le _), ?_, ⟨?_, ?_⟩⟩
  · decide
  · intro e he; simp [initialW, Durable.initialDurable] at he
  · intro e he; simp [initialW, Durable.initialDurable] at he
  · intro c hc; simp [initialW] at hc
  · intro c hc; simp [initialW] at hc
  · intro t role ht; simp [initialW] at ht
  · decide
  · intro old m hm; simp [initialW, Durable.initialDurable] at hm
  · intro old m hm; simp [initialW, Durable.initialDurable] at hm
  · intro old m m₁ hm; simp [initialW, Durable.initialDurable] at hm
  · intro old m m₁ hm; simp [initialW, Durable.initialDurable] at hm
  · intro t b e ht; simp [initialW] at ht
  · intro e he; simp [initialW] at he
  · simp [initialW, globalFlushed, Durable.flushedUpto,
      Durable.durableRecs]
  · simp [initialW]
  · intro b hb; simp [initialW] at hb


/-! ### Segment and list lemmas -/

/-- One-step unfolding of `segStarts` on a cons. -/
theorem segStarts_cons (b : Nat) (s : List LogRec)
    (ss : List (List LogRec)) :
    segStarts b (s :: ss) = b :: segStarts (b + s.length) ss := by
  simp only [segStarts]

/-- One-step unfolding of `appendToLast` on two conses. -/
theorem appendToLast_cons_cons (s s' : List LogRec)
    (ss : List (List LogRec)) (rs : List LogRec) :
    appendToLast (s :: s' :: ss) rs
      = s :: appendToLast (s' :: ss) rs := by
  simp only [appendToLast]

/-- Flushing appends the pending records at the end of
the durable stream. -/
theorem appendToLast_flatten (segs : List (List LogRec))
    (rs : List LogRec) :
    (appendToLast segs rs).flatten = segs.flatten ++ rs := by
  induction segs with
  | nil => simp [appendToLast]
  | cons s ss ih =>
    cases ss with
    | nil => simp [appendToLast, List.flatten_append]
    | cons s' ss' =>
      simp only [appendToLast, List.flatten_cons, ih, List.append_assoc]

/-- Membership in segment starts transfers across a
flush (which extends — or, from empty, creates — the
last segment). -/
theorem segStarts_appendToLast_of_mem (b : Nat)
    (segs : List (List LogRec)) (rs : List LogRec) (x : Nat)
    (hx : x ∈ segStarts b segs) :
    x ∈ segStarts b (appendToLast segs rs) := by
  induction segs generalizing b with
  | nil => simp [segStarts] at hx
  | cons s ss ih =>
    cases ss with
    | nil =>
      have hx' : x = b := by
        simpa [segStarts] using hx
      simp [appendToLast, segStarts, hx']
    | cons s' ss' =>
      rw [segStarts_cons] at hx
      rw [appendToLast_cons_cons, segStarts_cons]
      rcases List.mem_cons.mp hx with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (ih _ h))

/-- Segment starts of an appended segment. -/
theorem segStarts_append (b : Nat)
    (segs : List (List LogRec)) (s : List LogRec) :
    segStarts b (segs ++ [s])
      = segStarts b segs ++ [b + segs.flatten.length] := by
  induction segs generalizing b with
  | nil => simp [segStarts]
  | cons x xs ih =>
    simp only [List.cons_append, segStarts, ih, List.flatten_cons,
      List.length_append, ← Nat.add_assoc]

/-- The starts list in closed form: entry `i` is the
base plus the length of the first `i` segments. -/
theorem segStarts_getElem? (b : Nat) (segs : List (List LogRec))
    (i : Nat) :
    (segStarts b segs)[i]?
      = if i < segs.length then
          some (b + (segs.take i).flatten.length)
        else none := by
  induction segs generalizing b i with
  | nil => simp [segStarts]
  | cons s ss ih =>
    cases i with
    | zero => simp [segStarts]
    | succ i =>
      simp only [segStarts, List.getElem?_cons_succ, ih,
        List.length_cons, List.take_succ_cons, List.flatten_cons,
        List.length_append, Nat.add_assoc]
      by_cases h : i < ss.length <;> simp [h]

/-- Dropping `k` leading segments drops `k` starts, with
the base advanced past the dropped records. -/
theorem segStarts_drop (b : Nat) (segs : List (List LogRec))
    (k : Nat) :
    segStarts (b + (segs.take k).flatten.length) (segs.drop k)
      = (segStarts b segs).drop k := by
  induction segs generalizing b k with
  | nil => simp [segStarts]
  | cons s ss ih =>
    cases k with
    | zero => simp [segStarts]
    | succ k =>
      simp only [List.take_succ_cons, List.flatten_cons,
        List.length_append, List.drop_succ_cons, segStarts]
      rw [← Nat.add_assoc]
      exact ih (b + s.length) k

/-- A truncation removes a prefix of the stream. -/
theorem flatten_drop (segs : List (List LogRec)) (k : Nat) :
    (segs.drop k).flatten
      = segs.flatten.drop (segs.take k).flatten.length := by
  induction segs generalizing k with
  | nil => simp
  | cons s ss ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, List.take_succ_cons,
        List.flatten_cons, List.length_append]
      rw [← List.drop_drop, List.drop_left]
      exact ih k

/-- A truncation never removes more records than its
allowance. -/
theorem droppedLen_le (segs : List (List LogRec)) (a : Nat) :
    droppedLen segs a ≤ a := by
  induction segs generalizing a with
  | nil => simp [droppedLen, dropCount]
  | cons s ss ih =>
    cases ss with
    | nil => simp [droppedLen, dropCount]
    | cons s' ss' =>
      by_cases hc : s.length ≤ a
      · have h1 : dropCount (s :: s' :: ss') a
            = 1 + dropCount (s' :: ss') (a - s.length) := by
          simp [dropCount, hc]
        have h2 : droppedLen (s :: s' :: ss') a
            = s.length + droppedLen (s' :: ss') (a - s.length) := by
          have h3 : (1 + dropCount (s' :: ss') (a - s.length))
              = dropCount (s' :: ss') (a - s.length) + 1 :=
            Nat.add_comm _ _
          simp only [droppedLen, h1, h3, List.take_succ_cons,
            List.flatten_cons, List.length_append]
        rw [h2]
        have := ih (a - s.length)
        omega
      · have h1 : dropCount (s :: s' :: ss') a = 0 := by
          simp [dropCount, hc]
        simp [droppedLen, h1]

/-- Membership in a starts list, split at a drop: an
entry is either at or behind the advanced base, or a
start of the remaining segments. -/
theorem segStarts_mem_split (b : Nat)
    (segs : List (List LogRec)) (k : Nat) (x : Nat)
    (hx : x ∈ segStarts b segs) :
    x ≤ b + (segs.take k).flatten.length ∨
      x ∈ segStarts (b + (segs.take k).flatten.length)
        (segs.drop k) := by
  induction segs generalizing b k with
  | nil => simp [segStarts] at hx
  | cons s ss ih =>
    cases k with
    | zero =>
      right
      simpa using hx
    | succ k =>
      rw [segStarts_cons] at hx
      rcases List.mem_cons.mp hx with h | h
      · left
        rw [h]
        simp only [List.take_succ_cons, List.flatten_cons,
          List.length_append]
        omega
      · rcases ih (b + s.length) k h with hle | hmem
        · left
          simp only [List.take_succ_cons, List.flatten_cons,
            List.length_append] at hle ⊢
          omega
        · right
          simp only [List.take_succ_cons, List.drop_succ_cons,
            List.flatten_cons, List.length_append]
          rw [← Nat.add_assoc]
          exact hmem

/-- The named start for a bound is the base itself or
one of the segment starts, and never exceeds the bound
or the base by more than the bound does. -/
theorem segStartLe_mem (w : WState) (bound : Nat) :
    segStartLe w bound = w.deleted ∨
      segStartLe w bound ∈ segStarts w.deleted w.d.segs := by
  have hgen : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc s => if s ≤ bound then max acc s else acc) init
        = init ∨
        l.foldl (fun acc s => if s ≤ bound then max acc s else acc) init
          ∈ l := by
    intro l
    induction l with
    | nil => intro init; left; rfl
    | cons s ss ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hs : s ≤ bound
      · simp only [hs, if_true]
        rcases ih (max init s) with h | h
        · rw [h]
          rcases Nat.le_total init s with hle | hle
          · rw [Nat.max_eq_right hle]
            right; exact List.mem_cons_self
          · rw [Nat.max_eq_left hle]
            left; rfl
        · right; exact List.mem_cons_of_mem _ h
      · simp only [hs, if_false]
        rcases ih init with h | h
        · left; exact h
        · right; exact List.mem_cons_of_mem _ h
  exact hgen _ _

/-- The named start for a bound is at most the bound
itself (or the base, if the bound precedes it). -/
theorem segStartLe_le (w : WState) (bound : Nat) :
    segStartLe w bound ≤ max w.deleted bound := by
  have hgen : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc s => if s ≤ bound then max acc s else acc) init
        ≤ max init bound := by
    intro l
    induction l with
    | nil => intro init; exact Nat.le_max_left _ _
    | cons s ss ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hs : s ≤ bound
      · simp only [hs, if_true]
        have := ih (max init s)
        have h1 : max (max init s) bound = max init bound := by omega
        omega
      · simp only [hs, if_false]
        exact ih init
  have := hgen (segStarts w.deleted w.d.segs) w.deleted
  exact this



/-! ### Meta-selection lemmas -/

/-- The publish target is never the selected copy. -/
theorem publishTarget_ne_selCopy (d : DurableState) (c : Nat)
    (h : selCopy d = some c) : publishTarget d ≠ c := by
  cases hA : intactMeta d.metaA <;> cases hB : intactMeta d.metaB
  · simp [selCopy, hA, hB] at h
  · rename_i b
    have hc : 1 = c := by simpa [selCopy, hA, hB] using h
    subst c
    simp [publishTarget, hA, hB]
  · rename_i a
    have hc : 0 = c := by simpa [selCopy, hA, hB] using h
    subst c
    simp [publishTarget, hA, hB]
  · rename_i a b
    by_cases hg : a.gen ≥ b.gen
    · have hc : 0 = c := by simpa [selCopy, hA, hB, hg] using h
      subst c
      simp [publishTarget, hA, hB, hg]
    · have hc : 1 = c := by simpa [selCopy, hA, hB, hg] using h
      subst c
      simp [publishTarget, hA, hB, hg]

/-- Any intact copy's generation is at most the current
generation. -/
theorem gen_le_currentGen (d : DurableState) (m : Meta)
    (h : intactMeta d.metaA = some m ∨ intactMeta d.metaB = some m) :
    m.gen ≤ currentGen d := by
  rcases h with hh | hh
  · cases hB : intactMeta d.metaB
    · simp [currentGen, selectedMeta, hh, hB]
    · rename_i b
      by_cases hg : m.gen ≥ b.gen <;>
        simp [currentGen, selectedMeta, hh, hB, hg] <;> omega
  · cases hA : intactMeta d.metaA
    · simp [currentGen, selectedMeta, hh, hA]
    · rename_i a
      by_cases hg : a.gen ≥ m.gen <;>
        simp [currentGen, selectedMeta, hh, hA, hg] <;> omega


/-- After a fresh copy (generation above the current
one) lands in slot A, selection picks A. -/
theorem selCopy_fresh_A (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    selCopy { d with metaA := MetaCopy.intact m } = some 0 := by
  have hA' : intactMeta
      ({ d with metaA := MetaCopy.intact m }).metaA = some m := rfl
  cases hB' : intactMeta ({ d with metaA := MetaCopy.intact m }).metaB
  · simp [selCopy, hA', hB']
  · rename_i b
    have hb : b.gen ≤ currentGen d :=
      gen_le_currentGen d b (Or.inr hB')
    by_cases hgb : b.gen ≤ m.gen
    · simp [selCopy, hA', hB', hgb]
    · exact absurd (Nat.le_trans hb (Nat.le_of_lt hm)) hgb

/-- The same for slot B. -/
theorem selCopy_fresh_B (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    selCopy { d with metaB := MetaCopy.intact m } = some 1 := by
  have hB' : intactMeta
      ({ d with metaB := MetaCopy.intact m }).metaB = some m := rfl
  cases hA' : intactMeta ({ d with metaB := MetaCopy.intact m }).metaA
  · simp [selCopy, hA', hB']
  · rename_i a
    have ha : a.gen ≤ currentGen d :=
      gen_le_currentGen d a (Or.inl hA')
    by_cases hgm : m.gen ≤ a.gen
    · omega
    · simp [selCopy, hA', hB', hgm]


/-- `selectedMeta` depends only on the two intact
contents. -/
theorem selectedMeta_eq_of_intactEq (d₁ d₂ : DurableState)
    (hA : intactMeta d₁.metaA = intactMeta d₂.metaA)
    (hB : intactMeta d₁.metaB = intactMeta d₂.metaB) :
    selectedMeta d₁ = selectedMeta d₂ := by
  simp only [selectedMeta, hA, hB]

/-- `selCopy` depends only on the two intact contents. -/
theorem selCopy_eq_of_intactEq (d₁ d₂ : DurableState)
    (hA : intactMeta d₁.metaA = intactMeta d₂.metaA)
    (hB : intactMeta d₁.metaB = intactMeta d₂.metaB) :
    selCopy d₁ = selCopy d₂ := by
  simp only [selCopy, hA, hB]

/-- `publishTarget` depends only on the two intact
contents. -/
theorem publishTarget_eq_of_intactEq (d₁ d₂ : DurableState)
    (hA : intactMeta d₁.metaA = intactMeta d₂.metaA)
    (hB : intactMeta d₁.metaB = intactMeta d₂.metaB) :
    publishTarget d₁ = publishTarget d₂ := by
  simp only [publishTarget, hA, hB]

/-- Facts about a `publishMeta` step: selection, the
selected copy, and the target are all unchanged; the
target copy becomes the publishing one and the other
copy is untouched. -/
theorem dnext_publishMeta_facts (d d' : DurableState) (m : Meta)
    (hs : dnext d (.publishMeta m) = some d') :
    selectedMeta d' = selectedMeta d ∧
    selCopy d' = selCopy d ∧
    publishTarget d' = publishTarget d ∧
    (match publishTarget d with
      | 0 => d'.metaA = MetaCopy.publishing d.metaA m
          ∧ d'.metaB = d.metaB
      | _ => d'.metaB = MetaCopy.publishing d.metaB m
          ∧ d'.metaA = d.metaA) := by
  by_cases hpub : (isPublishing d.metaA || isPublishing d.metaB) = true
  · exfalso
    have hn : dnext d (.publishMeta m) = none := by
      simp [dnext, hpub]
    rw [hn] at hs
    cases hs
  have hpA : isPublishing d.metaA = false := by
    cases hA' : isPublishing d.metaA
    · rfl
    · simp [hA'] at hpub
  have hpB : isPublishing d.metaB = false := by
    cases hB' : isPublishing d.metaB
    · rfl
    · simp [hB'] at hpub
  have hgen : m.gen = currentGen d + 1 := by
    by_cases hg : m.gen = currentGen d + 1
    · exact hg
    · exfalso
      have hn : dnext d (.publishMeta m) = none := by
        simp [dnext, hpub, hpA, hpB, hg]
      rw [hn] at hs
      cases hs
  cases hA : intactMeta d.metaA <;> cases hB : intactMeta d.metaB
  · have ht : publishTarget d = 0 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaA := MetaCopy.publishing d.metaA m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    subst hd'
    have eA : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaA = none := rfl
    have eB : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaB = intactMeta d.metaB := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [selectedMeta, eA, eB, hA, hB]
    · simp [selCopy, eA, eB, hA, hB]
    · simp [publishTarget, eA, eB, hA, hB]
    · rw [ht]; exact ⟨rfl, rfl⟩
  · rename_i b
    have ht : publishTarget d = 0 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaA := MetaCopy.publishing d.metaA m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    subst hd'
    have eA : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaA = none := rfl
    have eB : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaB = intactMeta d.metaB := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [selectedMeta, eA, eB, hA, hB]
    · simp [selCopy, eA, eB, hA, hB]
    · simp [publishTarget, eA, eB, hA, hB]
    · rw [ht]; exact ⟨rfl, rfl⟩
  · rename_i a
    have ht : publishTarget d = 1 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaB := MetaCopy.publishing d.metaB m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaB := MetaCopy.publishing d.metaB m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    subst hd'
    have eA : intactMeta ({ d with metaB := MetaCopy.publishing d.metaB m }).metaA = intactMeta d.metaA := rfl
    have eB : intactMeta ({ d with metaB := MetaCopy.publishing d.metaB m }).metaB = none := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [selectedMeta, eA, eB, hA, hB]
    · simp [selCopy, eA, eB, hA, hB]
    · simp [publishTarget, eA, eB, hA, hB]
    · rw [ht]; exact ⟨rfl, rfl⟩
  · rename_i a b
    by_cases hg : a.gen ≥ b.gen
    · have ht : publishTarget d = 1 := by
        simp [publishTarget, hA, hB, hg]
      have hs' : dnext d (.publishMeta m)
          = some { d with metaB := MetaCopy.publishing d.metaB m } := by
        simp [dnext, hpub, hgen, ht]
      have hd' : d' = { d with metaB := MetaCopy.publishing d.metaB m } :=
        (Option.some.inj (hs'.symm.trans hs)).symm
      subst hd'
      have eA : intactMeta ({ d with metaB := MetaCopy.publishing d.metaB m }).metaA = intactMeta d.metaA := rfl
      have eB : intactMeta ({ d with metaB := MetaCopy.publishing d.metaB m }).metaB = none := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [selectedMeta, eA, eB, hA, hB, hg]
      · simp [selCopy, eA, eB, hA, hB, hg]
      · simp [publishTarget, eA, eB, hA, hB, hg]
      · rw [ht]; exact ⟨rfl, rfl⟩
    · have ht : publishTarget d = 0 := by
        simp [publishTarget, hA, hB, hg]
      have hs' : dnext d (.publishMeta m)
          = some { d with metaA := MetaCopy.publishing d.metaA m } := by
        simp [dnext, hpub, hgen, ht]
      have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
        (Option.some.inj (hs'.symm.trans hs)).symm
      subst hd'
      have eA : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaA = none := rfl
      have eB : intactMeta ({ d with metaA := MetaCopy.publishing d.metaA m }).metaB = intactMeta d.metaB := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [selectedMeta, eA, eB, hA, hB, hg]
      · simp [selCopy, eA, eB, hA, hB, hg]
      · simp [publishTarget, eA, eB, hA, hB, hg]
      · rw [ht]; exact ⟨rfl, rfl⟩

/-- A crash resolution leaves a copy that is not
mid-publish untouched. -/
theorem resolveMeta_of_not_publishing (r : MetaRes) (c : MetaCopy)
    (h : isPublishing c = false) : resolveMeta r c = c := by
  cases c <;> simp [resolveMeta, isPublishing] at h ⊢ <;> cases r <;> rfl

/-! ### Projections (the components in usable form) -/

/-- (i) A valid meta copy always exists. -/
theorem f8_valid_meta {w : WState} (h : F8 w) :
    ∃ m, selectedMeta w.d = some m :=
  h.validMeta

/-- (ii) The loaded-from copy is never the next publish
target. -/
theorem f8_publish_target_ne_loaded {w : WState} (h : F8 w)
    (c : Nat) (hc : w.loadedFrom = some c) :
    publishTarget w.d ≠ c :=
  h.targetNe c hc

/-- The WAL rule at an invariant state. -/
theorem f8_wal {w : WState} (h : F8 w) :
    ∀ e ∈ w.d.pages, targetStamp e.2 ≤ globalFlushed w :=
  h.walRule

/-- (iii) The retained log keeps the last truncating
checkpoint's EndCheckpoint. -/
theorem f8_lastTrunc_retained {w : WState} (h : F8 w)
    (e : Nat) (he : w.lastTrunc = some e) :
    w.deleted ≤ e ∧ endAt w e = true :=
  h.truncRetained e he

/-- No record at or above a licensing bound is ever
deleted. -/
theorem f8_deleted_le_bound {w : WState} (h : F8 w)
    (b : Nat) (hb : w.truncBound = some b) :
    w.deleted ≤ b :=
  h.boundOk.2 b hb


/-! ### Step-preservation helpers -/

/-- What `endAt` says: a retained EndCheckpoint record
sits in the durable stream at the expected position. -/
theorem endAt_spec (w : WState) (g : Nat) (h : endAt w g = true) :
    w.deleted ≤ g ∧ ∃ pg, (durableRecs w.d)[g - w.deleted]? =
      some ⟨RecKind.endCheckpoint, pg⟩ := by
  have hr : recAt w g ≠ none := by
    intro hnone
    unfold endAt at h
    rw [hnone] at h
    simp at h
  cases hrg : recAt w g with
  | none => exact absurd hrg hr
  | some r =>
    have hk : r.kind = RecKind.endCheckpoint := by
      unfold endAt at h
      rw [hrg] at h
      have h2 : isEndCheckpoint r = true := h
      unfold isEndCheckpoint at h2
      cases hk2 : r.kind <;> simp [hk2] at h2 ⊢ <;> exact hk2
    obtain ⟨k, pg⟩ := r
    have hk3 : k = RecKind.endCheckpoint := hk
    subst hk3
    refine ⟨?_, pg, ?_⟩
    · unfold recAt at hrg
      by_cases hd : w.deleted ≤ g
      · exact hd
      · simp [hd] at hrg
    · unfold recAt at hrg
      by_cases hd : w.deleted ≤ g
      · simpa [hd] using hrg
      · simp [hd] at hrg

/-- An end-checkpoint record below the global frontier:
if `endAt w g` holds, `g` is below the global flushed
frontier. -/
theorem endAt_lt (w : WState) (g : Nat) (h : endAt w g = true) :
    g < globalFlushed w := by
  obtain ⟨hdel, pg, hget⟩ := endAt_spec w g h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
  unfold globalFlushed flushedUpto
  omega

/-- `endAt` is preserved when the durable stream only
grows at the end and the deleted count is unchanged
(flush / end-checkpoint steps). -/
theorem endAt_of_durableRecs_append (w w' : WState)
    (rs : List LogRec)
    (hd : w'.deleted = w.deleted)
    (hrec : durableRecs w'.d = durableRecs w.d ++ rs)
    (g : Nat) (h : endAt w g = true) : endAt w' g = true := by
  obtain ⟨hdel, pg, hget⟩ := endAt_spec w g h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
  have hrecAt : recAt w' g = recAt w g := by
    unfold recAt
    rw [hd]
    by_cases hc : w.deleted ≤ g
    · simp only [hc, if_true]
      rw [hrec, List.getElem?_append_left hlt]
    · simp only [hc, if_false]
  unfold endAt
  rw [hrecAt]
  exact h

/-- The flattened length of a taken prefix never
exceeds the whole flattened length. -/
theorem flatten_take_length_le (segs : List (List LogRec)) (k : Nat) :
    (segs.take k).flatten.length ≤ segs.flatten.length := by
  have h : segs.take k ++ segs.drop k = segs := List.take_append_drop k segs
  have h2 : (segs.take k ++ segs.drop k).flatten.length
      = segs.flatten.length := by rw [h]
  rw [List.flatten_append, List.length_append] at h2
  omega

/-- A lifted step from a successful S0.6 step. -/
theorem wnext_lift_of_dnext {w : WState} {l : DLabel}
    (hl : liftable l = true) {d' : DurableState}
    (hd : dnext w.d l = some d') :
    wnext w (.lift l) = some { w with d := d' } := by
  simp only [wnext, hl, hd, ite_true]

/-- A lifted step from a failed S0.6 step. -/
theorem wnext_lift_of_dnext_none {w : WState} {l : DLabel}
    (hd : dnext w.d l = none) :
    wnext w (.lift l) = none := by
  simp only [wnext, hd]
  by_cases hl : liftable l = true
  · simp [hl, hd]
  · simp [hl]



theorem wnext_lift_appendRec (w : WState) (r : LogRec) :
    wnext w (.lift (.appendRec r))
      = some { w with d := { w.d with pending := w.d.pending ++ [r] } } := by
  rfl



/-- Preservation for an appended (not yet flushed)
record: only the pending list and the global frontier
move. -/
theorem f8_step_appendRec {w w' : WState} (hf : F8 w) (r : LogRec)
    (hs : wnext w (.lift (.appendRec r)) = some w') : F8 w' := by
  have hw' : w' = { w with
      d := { w.d with pending := w.d.pending ++ [r] } } := by
    rw [wnext_lift_appendRec] at hs
    exact (Option.some.inj hs).symm
  subst hw'
  refine ⟨hf.pubDiscipline, hf.walRule, hf.wbMono, hf.shallowA,
    hf.shallowB, hf.validMeta, hf.loadCoherent, hf.targetNe,
    hf.inflightMatch, hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA,
    hf.pubOldOkB, hf.inflightEndOk, hf.truncRetained, hf.namedStartOk,
    hf.namedFrontier, hf.boundOk⟩

/-- Membership in an `aset` result: the entry is the
new one or was already there. -/
theorem mem_aset_forward {l : List (Nat × PageDurable)}
    {k : Nat} {v : PageDurable} {x : Nat × PageDurable} :
    x ∈ Model.aset l k v → x = (k, v) ∨ x ∈ l := by
  induction l with
  | nil =>
    intro h
    simp [Model.aset] at h
    exact Or.inl h
  | cons p t ih =>
    intro h
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      simp [Model.aset] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp [Model.aset, hak] at h
      rcases h with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The global frontier after a flush. -/
theorem globalFlushed_flush (w : WState) :
    globalFlushed { w with d := { w.d with
        segs := appendToLast w.d.segs w.d.pending, pending := [] } }
      = globalFlushed w + w.d.pending.length := by
  unfold globalFlushed flushedUpto durableRecs
  rw [appendToLast_flatten]
  simp only [List.length_append]
  omega

/-- Preservation for a flush: the pending records join
the durable stream; the frontier grows by their count;
segment starts only gain the flushed segment's start
(already a start or the base). -/
theorem f8_step_flushLog {w w' : WState} (hf : F8 w)
    (hs : wnext w (.lift .flushLog) = some w') : F8 w' := by
  cases hp : w.d.pending with
  | nil =>
    have hw' : w' = w := by
      have h2 : dnext w.d .flushLog = some w.d := by
        simp [dnext, hp]
      have h3 : wnext w (.lift .flushLog) = some w :=
        wnext_lift_of_dnext rfl h2
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    exact hf
  | cons r rs =>
    have hw' : w' = { w with d := { w.d with
        segs := appendToLast w.d.segs w.d.pending, pending := [] } } := by
      have h2 : dnext w.d .flushLog = some { w.d with
          segs := appendToLast w.d.segs w.d.pending, pending := [] } := by
        simp [dnext, hp]
      have h3 : wnext w (.lift .flushLog) = some { w with d := { w.d with
          segs := appendToLast w.d.segs w.d.pending, pending := [] } } :=
        wnext_lift_of_dnext rfl h2
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    have hrec : durableRecs { w.d with
          segs := appendToLast w.d.segs w.d.pending, pending := [] }
        = durableRecs w.d ++ w.d.pending := by
      simp only [durableRecs, appendToLast_flatten, List.append_nil]
    have hrec2 : durableRecs ({ w with d := { w.d with
          segs := appendToLast w.d.segs w.d.pending,
          pending := [] } }).d
        = durableRecs w.d ++ w.d.pending := hrec
    have hgf := globalFlushed_flush w
    refine ⟨hf.pubDiscipline, ?_, hf.wbMono, hf.shallowA, hf.shallowB,
      hf.validMeta, hf.loadCoherent, hf.targetNe, hf.inflightMatch,
      hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA, hf.pubOldOkB,
      ?_, ?_, ?_, ?_, hf.boundOk⟩
    · intro ps hps
      show targetStamp ps.2 ≤ globalFlushed { w with d := { w.d with
        segs := appendToLast w.d.segs w.d.pending, pending := [] } }
      rw [globalFlushed_flush]
      have := hf.walRule ps hps
      omega
    · intro t b e ht
      obtain ⟨h1, h2⟩ := hf.inflightEndOk t b e ht
      exact ⟨h1, endAt_of_durableRecs_append w { w with d := { w.d with
          segs := appendToLast w.d.segs w.d.pending, pending := [] } }
        w.d.pending rfl hrec2 e h2⟩
    · intro e he
      obtain ⟨h1, h2⟩ := hf.truncRetained e he
      refine ⟨h1, ?_⟩
      exact endAt_of_durableRecs_append w { w with d := { w.d with
          segs := appendToLast w.d.segs w.d.pending, pending := [] } }
        w.d.pending rfl hrec2 e h2
    · rcases hf.namedStartOk with h | h
      · exact Or.inl h
      · exact Or.inr (segStarts_appendToLast_of_mem _ _ _ _ h)
    · show w.namedStart ≤ globalFlushed { w with d := { w.d with
        segs := appendToLast w.d.segs w.d.pending, pending := [] } }
      rw [globalFlushed_flush]
      have := hf.namedFrontier
      omega

/-- The global frontier is unchanged by a rotation. -/
theorem globalFlushed_rotate (w : WState) :
    globalFlushed { w with d := { w.d with
        segs := w.d.segs ++ [[]] } }
      = globalFlushed w := by
  unfold globalFlushed flushedUpto durableRecs
  simp [List.flatten_append]

/-- Preservation for a segment rotation: a fresh empty
segment is appended; the durable stream is unchanged
and the starts gain exactly the frontier position. -/
theorem f8_step_rotateSeg {w w' : WState} (hf : F8 w)
    (hs : wnext w (.lift .rotateSeg) = some w') : F8 w' := by
  cases hp : w.d.pending with
  | cons r rs =>
    exfalso
    have h2 : dnext w.d .rotateSeg = none := by
      simp [dnext, hp]
    have h3 : wnext w (.lift .rotateSeg) = none :=
      wnext_lift_of_dnext_none h2
    rw [h3] at hs
    cases hs
  | nil =>
    have hw' : w' = { w with d := { w.d with
        segs := w.d.segs ++ [[]] } } := by
      have h2 : dnext w.d .rotateSeg
          = some { w.d with segs := w.d.segs ++ [[]] } := by
        simp [dnext, hp]
      have h3 : wnext w (.lift .rotateSeg) = some { w with d := { w.d with
          segs := w.d.segs ++ [[]] } } :=
        wnext_lift_of_dnext rfl h2
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    have hrec : durableRecs ({ w with d := { w.d with
          segs := w.d.segs ++ [[]] } }).d
        = durableRecs w.d ++ [] := by
      simp [durableRecs, List.flatten_append]
    refine ⟨hf.pubDiscipline, ?_, hf.wbMono, hf.shallowA,
      hf.shallowB, hf.validMeta, hf.loadCoherent, hf.targetNe,
      hf.inflightMatch, hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA,
      hf.pubOldOkB, ?_, ?_, ?_, ?_, hf.boundOk⟩
    · intro ps hps
      show targetStamp ps.2 ≤ globalFlushed { w with d := { w.d with
        segs := w.d.segs ++ [[]] } }
      rw [globalFlushed_rotate]
      exact hf.walRule ps hps
    · intro t b e ht
      obtain ⟨h1, h2⟩ := hf.inflightEndOk t b e ht
      exact ⟨h1, endAt_of_durableRecs_append w { w with d := { w.d with
          segs := w.d.segs ++ [[]] } } [] rfl hrec e h2⟩
    · intro e he
      obtain ⟨h1, h2⟩ := hf.truncRetained e he
      refine ⟨h1, ?_⟩
      exact endAt_of_durableRecs_append w { w with d := { w.d with
          segs := w.d.segs ++ [[]] } } [] rfl hrec e h2
    · rcases hf.namedStartOk with h | h
      · exact Or.inl h
      · right
        have h4 : segStarts w.deleted (w.d.segs ++ [[]])
            = segStarts w.deleted w.d.segs
              ++ [w.deleted + (durableRecs w.d).length] := by
          rw [segStarts_append]
          simp [segStarts, durableRecs]
        rw [h4]
        exact List.mem_append_left _ h
    · show w.namedStart ≤ globalFlushed { w with d := { w.d with
        segs := w.d.segs ++ [[]] } }
      rw [globalFlushed_rotate]
      exact hf.namedFrontier

/-- Preservation for a landed write-back: the page
becomes stable at exactly the stamp it was writing, so
the WAL rule is preserved and nothing else moves. -/
theorem f8_step_landWriteBack {w w' : WState} (hf : F8 w) (p : Nat)
    (hs : wnext w (.lift (.landWriteBack p)) = some w') : F8 w' := by
  cases hps : pageState w.d p with
  | none =>
    exfalso
    have h2 : dnext w.d (.landWriteBack p) = none := by
      simp [dnext, hps]
    have h3 : wnext w (.lift (.landWriteBack p)) = none :=
      wnext_lift_of_dnext_none h2
    rw [h3] at hs
    cases hs
  | some s =>
    cases s with
    | stable n =>
      exfalso
      have h2 : dnext w.d (.landWriteBack p) = none := by
        simp [dnext, hps]
      have h3 : wnext w (.lift (.landWriteBack p)) = none :=
        wnext_lift_of_dnext_none h2
      rw [h3] at hs
      cases hs
    | writing o n =>
      have hw' : w' = { w with d := { w.d with
          pages := Model.aset w.d.pages p (.stable n) } } := by
        have h2 : dnext w.d (.landWriteBack p) = some { w.d with
            pages := Model.aset w.d.pages p (.stable n) } := by
          simp [dnext, hps]
        have h3 : wnext w (.lift (.landWriteBack p)) = some { w with
            d := { w.d with
              pages := Model.aset w.d.pages p (.stable n) } } :=
          wnext_lift_of_dnext rfl h2
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      have hmem : (p, PageDurable.writing o n) ∈ w.d.pages :=
        mem_of_alookup hps
      have hwal : n ≤ globalFlushed w := hf.walRule _ hmem
      refine ⟨hf.pubDiscipline, ?_, ?_, hf.shallowA, hf.shallowB,
        hf.validMeta, hf.loadCoherent, hf.targetNe, hf.inflightMatch,
        hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA, hf.pubOldOkB,
        hf.inflightEndOk, hf.truncRetained, hf.namedStartOk,
        hf.namedFrontier, hf.boundOk⟩
      · intro ps hps2
        rcases mem_aset_forward hps2 with h | h
        · have h2 : targetStamp ps.2 = n := by
            rw [h]; rfl
          rw [h2]
          exact hwal
        · exact hf.walRule ps h
      · intro e he o n2 h2e
        rcases mem_aset_forward he with h | h
        · rw [h] at h2e
          simp at h2e
        · exact hf.wbMono e h o n2 h2e

/-- Preservation for a write-back start: the page
enters `writing` at a stamp no newer than the global
frontier (the step's own guard), and monotonicity is
exactly the S0.6 step's guard. -/
theorem f8_step_writeBack {w w' : WState} (hf : F8 w) (p stamp : Nat)
    (hs : wnext w (.writeBack p stamp) = some w') : F8 w' := by
  by_cases hgt : stamp > globalFlushed w
  · exfalso
    have hnone : wnext w (.writeBack p stamp) = none := by
      simp [wnext, hgt]
    rw [hnone] at hs
    cases hs
  have hstamp : stamp ≤ globalFlushed w := Nat.le_of_not_gt hgt
  cases hps : pageState w.d p with
  | some s =>
    cases s with
    | writing o n =>
      exfalso
      have hnone : wnext w (.writeBack p stamp) = none := by
        simp [wnext, hgt, hps]
      rw [hnone] at hs
      cases hs
    | stable old =>
      by_cases hole : old ≤ stamp
      · have hw' : w' = { w with d := { w.d with
            pages := Model.aset w.d.pages p
              (.writing (some old) stamp) } } := by
          have h3 : wnext w (.writeBack p stamp) = some { w with
              d := { w.d with
                pages := Model.aset w.d.pages p
                  (.writing (some old) stamp) } } := by
            simp [wnext, hgt, hps, hole]
          rw [h3] at hs
          exact (Option.some.inj hs).symm
        subst hw'
        refine ⟨hf.pubDiscipline, ?_, ?_, hf.shallowA, hf.shallowB,
          hf.validMeta, hf.loadCoherent, hf.targetNe, hf.inflightMatch,
          hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA, hf.pubOldOkB,
          hf.inflightEndOk, hf.truncRetained, hf.namedStartOk,
          hf.namedFrontier, hf.boundOk⟩
        · intro ps hps2
          rcases mem_aset_forward hps2 with h | h
          · rw [h]
            exact hstamp
          · exact hf.walRule ps h
        · intro e he o n2 h2e
          rcases mem_aset_forward he with h | h
          · rw [h] at h2e
            simp at h2e
            omega
          · exact hf.wbMono e h o n2 h2e
      · exfalso
        have hnone : wnext w (.writeBack p stamp) = none := by
          simp [wnext, hgt, hps, hole]
        rw [hnone] at hs
        cases hs
  | none =>
    have hw' : w' = { w with d := { w.d with
        pages := Model.aset w.d.pages p (.writing none stamp) } } := by
      have h3 : wnext w (.writeBack p stamp) = some { w with
          d := { w.d with
            pages := Model.aset w.d.pages p (.writing none stamp) } } := by
        simp [wnext, hgt, hps]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    refine ⟨hf.pubDiscipline, ?_, ?_, hf.shallowA, hf.shallowB,
      hf.validMeta, hf.loadCoherent, hf.targetNe, hf.inflightMatch,
      hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA, hf.pubOldOkB,
      hf.inflightEndOk, hf.truncRetained, hf.namedStartOk,
      hf.namedFrontier, hf.boundOk⟩
    · intro ps hps2
      rcases mem_aset_forward hps2 with h | h
      · rw [h]
        exact hstamp
      · exact hf.walRule ps h
    · intro e he o n2 h2e
      rcases mem_aset_forward he with h | h
      · rw [h] at h2e
        simp at h2e
      · exact hf.wbMono e h o n2 h2e

/-- The global frontier after a completed checkpoint
step. -/
theorem globalFlushed_endCkpt (w : WState) :
    globalFlushed { w with d := { w.d with
        segs := appendToLast w.d.segs
          (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
        pending := [] } }
      = globalFlushed w + w.d.pending.length + 1 := by
  unfold globalFlushed flushedUpto durableRecs
  rw [appendToLast_flatten]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Preservation for a completed checkpoint: an
EndCheckpoint record is appended and flushed; the
durable stream only grows at the end. -/
theorem f8_step_endCkpt {w w' : WState} (hf : F8 w) (bound : Nat)
    (hs : wnext w (.endCkpt bound) = some w') : F8 w' := by
  have hw' : w' = { w with d := { w.d with
      segs := appendToLast w.d.segs
        (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
      pending := [] } } := by
    have h1 : dnext w.d (.appendRec ⟨RecKind.endCheckpoint, 0⟩)
        = some { w.d with
          pending := w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩] } := rfl
    have h2 : dnext { w.d with
          pending := w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩] }
        .flushLog
        = some { w.d with
            segs := appendToLast w.d.segs (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
            pending := [] } := by
      simp [dnext]
    by_cases hinfl : w.inflight = none
    · have h3 : wnext w (.endCkpt bound) = some { w with d := { w.d with
          segs := appendToLast w.d.segs
            (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
          pending := [] } } := by
        simp only [wnext, hinfl, h1, h2, ite_true, ne_eq,
          eq_self_iff_true, not_true_eq_false, ite_false]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    · exfalso
      have hnone : wnext w (.endCkpt bound) = none := by
        simp only [wnext, hinfl, ne_eq, not_false_eq_true, ite_true]
      rw [hnone] at hs
      cases hs
  subst hw'
  have hrec : durableRecs { w.d with
        segs := appendToLast w.d.segs
          (w.d.pending ++ [(⟨RecKind.endCheckpoint, 0⟩ : LogRec)]),
        pending := [] }
      = durableRecs w.d
        ++ (w.d.pending
          ++ [(⟨RecKind.endCheckpoint, 0⟩ : LogRec)]) := by
    simp only [durableRecs, appendToLast_flatten, List.append_nil]
  have hrec2 : durableRecs ({ w with d := { w.d with
        segs := appendToLast w.d.segs
          (w.d.pending ++ [(⟨RecKind.endCheckpoint, 0⟩ : LogRec)]),
        pending := [] } }).d
      = durableRecs w.d
        ++ (w.d.pending
          ++ [(⟨RecKind.endCheckpoint, 0⟩ : LogRec)]) := hrec
  refine ⟨hf.pubDiscipline, ?_, hf.wbMono, hf.shallowA, hf.shallowB,
    hf.validMeta, hf.loadCoherent, hf.targetNe, hf.inflightMatch,
    hf.inflightGenA, hf.inflightGenB, hf.pubOldOkA, hf.pubOldOkB,
    ?_, ?_, ?_, ?_, hf.boundOk⟩
  · intro ps hps
    show targetStamp ps.2 ≤ globalFlushed { w with d := { w.d with
      segs := appendToLast w.d.segs
        (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]), pending := [] } }
    rw [globalFlushed_endCkpt]
    have := hf.walRule ps hps
    omega
  · intro t b e ht
    obtain ⟨h1, h2⟩ := hf.inflightEndOk t b e ht
    exact ⟨h1, endAt_of_durableRecs_append w { w with d := { w.d with
        segs := appendToLast w.d.segs
          (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
        pending := [] } }
      (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]) rfl hrec2 e h2⟩
  · intro e he
    obtain ⟨h1, h2⟩ := hf.truncRetained e he
    refine ⟨h1, ?_⟩
    exact endAt_of_durableRecs_append w { w with d := { w.d with
        segs := appendToLast w.d.segs
          (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]),
        pending := [] } }
      (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]) rfl hrec2 e h2
  · rcases hf.namedStartOk with h | h
    · exact Or.inl h
    · exact Or.inr (segStarts_appendToLast_of_mem _ _ _ _ h)
  · show w.namedStart ≤ globalFlushed { w with d := { w.d with
      segs := appendToLast w.d.segs
        (w.d.pending ++ [⟨RecKind.endCheckpoint, 0⟩]), pending := [] } }
    rw [globalFlushed_endCkpt]
    have := hf.namedFrontier
    omega


/-- The publish target is always copy 0 or copy 1. -/
theorem publishTarget_zero_or_one (d : DurableState) :
    publishTarget d = 0 ∨ publishTarget d = 1 := by
  cases hA : intactMeta d.metaA <;> cases hB : intactMeta d.metaB
  · exact Or.inl (by simp [publishTarget, hA, hB])
  · exact Or.inl (by simp [publishTarget, hA, hB])
  · exact Or.inr (by simp [publishTarget, hA, hB])
  · rename_i a b
    by_cases hg : a.gen ≥ b.gen
    · exact Or.inr (by simp [publishTarget, hA, hB, hg])
    · exact Or.inl (by simp [publishTarget, hA, hB, hg])

/-- The generation of a successful publish is the
current generation plus one. -/
theorem gen_of_publishMeta (d : DurableState) (m : Meta)
    (hnp : isPublishing d.metaA = false ∧
      isPublishing d.metaB = false)
    (hd : ∃ d', dnext d (.publishMeta m) = some d') :
    m.gen = currentGen d + 1 := by
  by_cases hg : m.gen = currentGen d + 1
  · exact hg
  · exfalso
    obtain ⟨d', hd'⟩ := hd
    have hn : dnext d (.publishMeta m) = none := by
      simp [dnext, hnp.1, hnp.2, hg]
    rw [hn] at hd'
    cases hd'

/-- A successful `publishMeta` step leaves the log,
pending list, and pages untouched. -/
theorem dnext_publishMeta_state_eq (d d' : DurableState) (m : Meta)
    (hs : dnext d (.publishMeta m) = some d') :
    d'.segs = d.segs ∧ d'.pending = d.pending ∧
      d'.pages = d.pages := by
  by_cases hpub : (isPublishing d.metaA || isPublishing d.metaB) = true
  · exfalso
    have hn : dnext d (.publishMeta m) = none := by
      simp [dnext, hpub]
    rw [hn] at hs
    cases hs
  have hpA : isPublishing d.metaA = false := by
    cases hA' : isPublishing d.metaA
    · rfl
    · simp [hA'] at hpub
  have hpB : isPublishing d.metaB = false := by
    cases hB' : isPublishing d.metaB
    · rfl
    · simp [hB'] at hpub
  have hgen : m.gen = currentGen d + 1 := by
    by_cases hg : m.gen = currentGen d + 1
    · exact hg
    · exfalso
      have hn : dnext d (.publishMeta m) = none := by
        simp [dnext, hpub, hpA, hpB, hg]
      rw [hn] at hs
      cases hs
  cases hA : intactMeta d.metaA <;> cases hB : intactMeta d.metaB
  · have ht : publishTarget d = 0 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaA := MetaCopy.publishing d.metaA m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    rw [hd']
    exact ⟨rfl, rfl, rfl⟩
  · rename_i b
    have ht : publishTarget d = 0 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaA := MetaCopy.publishing d.metaA m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    rw [hd']
    exact ⟨rfl, rfl, rfl⟩
  · rename_i a
    have ht : publishTarget d = 1 := by
      simp [publishTarget, hA, hB]
    have hs' : dnext d (.publishMeta m)
        = some { d with metaB := MetaCopy.publishing d.metaB m } := by
      simp [dnext, hpub, hgen, ht]
    have hd' : d' = { d with metaB := MetaCopy.publishing d.metaB m } :=
      (Option.some.inj (hs'.symm.trans hs)).symm
    rw [hd']
    exact ⟨rfl, rfl, rfl⟩
  · rename_i a b
    by_cases hg : a.gen ≥ b.gen
    · have ht : publishTarget d = 1 := by
        simp [publishTarget, hA, hB, hg]
      have hs' : dnext d (.publishMeta m)
          = some { d with metaB := MetaCopy.publishing d.metaB m } := by
        simp [dnext, hpub, hgen, ht]
      have hd' : d' = { d with metaB := MetaCopy.publishing d.metaB m } :=
        (Option.some.inj (hs'.symm.trans hs)).symm
      rw [hd']
      exact ⟨rfl, rfl, rfl⟩
    · have ht : publishTarget d = 0 := by
        simp [publishTarget, hA, hB, hg]
      have hs' : dnext d (.publishMeta m)
          = some { d with metaA := MetaCopy.publishing d.metaA m } := by
        simp [dnext, hpub, hgen, ht]
      have hd' : d' = { d with metaA := MetaCopy.publishing d.metaA m } :=
        (Option.some.inj (hs'.symm.trans hs)).symm
      rw [hd']
      exact ⟨rfl, rfl, rfl⟩

/-- A successful `publishMeta` step replaces exactly
the target copy with its publishing form. -/
theorem dnext_publishMeta_eq (d d' : DurableState) (m : Meta)
    (hs : dnext d (.publishMeta m) = some d') :
    (publishTarget d = 0 →
      d' = { d with metaA := MetaCopy.publishing d.metaA m }) ∧
    (publishTarget d = 1 →
      d' = { d with metaB := MetaCopy.publishing d.metaB m }) := by
  obtain ⟨-, -, -, hcop⟩ := dnext_publishMeta_facts d d' m hs
  obtain ⟨hsegs, hpend, hpages⟩ := dnext_publishMeta_state_eq d d' m hs
  constructor
  · intro ht
    rw [ht] at hcop
    obtain ⟨hA, hB⟩ := hcop
    have h5 : d' = ⟨d'.segs, d'.pending, d'.metaA, d'.metaB,
      d'.pages⟩ := rfl
    rw [h5]
    simp [hA, hB, hsegs, hpend, hpages]
  · intro ht
    rw [ht] at hcop
    obtain ⟨hA, hB⟩ := hcop
    have h5 : d' = ⟨d'.segs, d'.pending, d'.metaA, d'.metaB,
      d'.pages⟩ := rfl
    rw [h5]
    simp [hA, hB, hsegs, hpend, hpages]



/-- The shared core of publish preservation, once the
S0.6 successor is known: the invariant at the state
with the in-flight entry recorded. -/
theorem f8_publish_core {w : WState} (hf : F8 w) (m : Meta)
    (role : Option (Nat × Nat)) {d' : DurableState}
    (hd : dnext w.d (.publishMeta m) = some d')
    (hrole : (∃ b e, role = some (b, e) ∧ b ≤ e ∧
      endAt w e = true) ∨ role = none)
    (hinfl : w.inflight = none)
    (hnp : isPublishing w.d.metaA = false ∧
      isPublishing w.d.metaB = false) :
    F8 { { w with d := d' } with
      inflight := some (publishTarget w.d, role) } := by
  obtain ⟨hsel, hscopy, htgt, -⟩ := dnext_publishMeta_facts w.d d' m hd
  have hgen : m.gen = currentGen w.d + 1 :=
    gen_of_publishMeta w.d m hnp ⟨d', hd⟩
  have hcg : currentGen d' = currentGen w.d := by
    unfold currentGen
    rw [hsel]
  obtain ⟨hdeq0, hdeq1⟩ := dnext_publishMeta_eq w.d d' m hd
  rcases publishTarget_zero_or_one w.d with ht | ht
  · -- Target is copy A.
    have hd' : d' = { w.d with
        metaA := MetaCopy.publishing w.d.metaA m } := hdeq0 ht
    subst hd'
    rw [ht]
    have hcopA : ({ w.d with
        metaA := MetaCopy.publishing w.d.metaA m }).metaA
        = MetaCopy.publishing w.d.metaA m := rfl
    have hcopB : ({ w.d with
        metaA := MetaCopy.publishing w.d.metaA m }).metaB
        = w.d.metaB := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- pubDiscipline
      show ¬ (isPublishing ({ w.d with
          metaA := MetaCopy.publishing w.d.metaA m }).metaA = true ∧
        isPublishing ({ w.d with
          metaA := MetaCopy.publishing w.d.metaA m }).metaB = true)
      rw [hcopB]
      intro h
      rw [hnp.2] at h
      cases h.2
    · -- walRule
      intro e he
      exact hf.walRule e he
    · -- wbMono
      intro e he o n h2e
      exact hf.wbMono e he o n h2e
    · -- shallowA
      show shallowCopy (MetaCopy.publishing w.d.metaA m) = true
      cases hc : w.d.metaA with
      | absent => rfl
      | torn => rfl
      | intact mm => rfl
      | publishing old mm =>
        exfalso
        have hpub : isPublishing w.d.metaA = true := by
          simp only [hc, isPublishing]
        rw [hnp.1] at hpub
        cases hpub
    · -- shallowB
      exact hf.shallowB
    · -- validMeta
      obtain ⟨m₀, hm₀⟩ := hf.validMeta
      refine ⟨m₀, ?_⟩
      show selectedMeta { w.d with
          metaA := MetaCopy.publishing w.d.metaA m } = some m₀
      rw [hsel]
      exact hm₀
    · -- loadCoherent
      intro c hc
      show selCopy { w.d with
          metaA := MetaCopy.publishing w.d.metaA m } = some c
      rw [hscopy]
      exact hf.loadCoherent c hc
    · -- targetNe
      intro c hc
      show publishTarget { w.d with
          metaA := MetaCopy.publishing w.d.metaA m } ≠ c
      rw [htgt]
      exact hf.targetNe c hc
    · -- inflightMatch
      constructor
      · intro t r2 ht2
        have ht2' : some (0, role) = some (t, r2) := ht2
        have hinj : (t, r2) = (0, role) := (Option.some.inj ht2').symm
        obtain ⟨ht0, -⟩ := Prod.mk.inj hinj
        subst ht0
        exact Or.inl ⟨rfl, rfl⟩
      · intro hn
        have hsome : ({ { w with d := { w.d with
            metaA := MetaCopy.publishing w.d.metaA m } } with
            inflight := some (0, role) }).inflight
            = some (0, role) := rfl
        rw [hsome] at hn
        cases hn
    · -- inflightGenA
      intro old mm h
      have h' : MetaCopy.publishing w.d.metaA m
          = MetaCopy.publishing old mm := h
      injection h' with h1 h2
      subst h1
      subst h2
      show m.gen = currentGen { w.d with
          metaA := MetaCopy.publishing w.d.metaA m } + 1
      rw [hcg]
      exact hgen
    · -- inflightGenB
      intro old mm h
      have h' : w.d.metaB = MetaCopy.publishing old mm := h
      have := hf.inflightGenB old mm h'
      show mm.gen = currentGen { w.d with
          metaA := MetaCopy.publishing w.d.metaA m } + 1
      rw [hcg]
      exact this
    · -- pubOldOkA
      intro old mm m₁ h h1
      have h' : MetaCopy.publishing w.d.metaA m
          = MetaCopy.publishing old mm := h
      injection h' with h1o h2m
      subst h1o
      subst h2m
      have h1' : intactMeta w.d.metaA = some m₁ := h1
      cases hA : intactMeta w.d.metaA <;> cases hB : intactMeta w.d.metaB
      · rw [hA] at h1'
        cases h1'
      · rw [hA] at h1'
        cases h1'
      · rename_i a
        exfalso
        have ht1 : publishTarget w.d = 1 := by
          simp only [publishTarget, hA, hB]
        rw [ht] at ht1
        cases ht1
      · rename_i a b
        by_cases hg : a.gen ≥ b.gen
        · exfalso
          have ht1 : publishTarget w.d = 1 := by
            simp only [publishTarget, hA, hB, hg, ite_true]
          rw [ht] at ht1
          cases ht1
        · have hm1 : m₁ = a := Option.some.inj (h1'.symm.trans hA)
          have hg1 : m₁.gen = a.gen := by rw [hm1]
          refine ⟨b, ?_, by omega⟩
          rfl
    · -- pubOldOkB
      intro old mm m₁ h h1
      have h' : w.d.metaB = MetaCopy.publishing old mm := h
      have hpub : isPublishing w.d.metaB = true := by
        simp only [h', isPublishing]
      rw [hnp.2] at hpub
      cases hpub
    · -- inflightEndOk
      intro t b e ht2
      have ht2' : some (0, role) = some (t, some (b, e)) := ht2
      have hinj : (t, some (b, e)) = (0, role) :=
        (Option.some.inj ht2').symm
      obtain ⟨-, hrole2⟩ := Prod.mk.inj hinj
      rcases hrole with ⟨b₀, e₀, hr, hb, he⟩ | hr
      · rw [hr] at hrole2
        have hinj2 : (b, e) = (b₀, e₀) := Option.some.inj hrole2
        obtain ⟨hbb, hee⟩ := Prod.mk.inj hinj2
        subst hbb
        subst hee
        exact ⟨hb, he⟩
      · rw [hr] at hrole2
        cases hrole2
    · -- truncRetained
      exact hf.truncRetained
    · -- namedStartOk
      exact hf.namedStartOk
    · -- namedFrontier
      exact hf.namedFrontier
    · -- boundOk
      exact hf.boundOk
  · -- Target is copy B.
    have hd' : d' = { w.d with
        metaB := MetaCopy.publishing w.d.metaB m } := hdeq1 ht
    subst hd'
    rw [ht]
    have hcopA : ({ w.d with
        metaB := MetaCopy.publishing w.d.metaB m }).metaA
        = w.d.metaA := rfl
    have hcopB : ({ w.d with
        metaB := MetaCopy.publishing w.d.metaB m }).metaB
        = MetaCopy.publishing w.d.metaB m := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · show ¬ (isPublishing ({ w.d with
          metaB := MetaCopy.publishing w.d.metaB m }).metaA = true ∧
        isPublishing ({ w.d with
          metaB := MetaCopy.publishing w.d.metaB m }).metaB = true)
      rw [hcopA]
      intro h
      rw [hnp.1] at h
      cases h.1
    · intro e he
      exact hf.walRule e he
    · intro e he o n h2e
      exact hf.wbMono e he o n h2e
    · exact hf.shallowA
    · show shallowCopy (MetaCopy.publishing w.d.metaB m) = true
      cases hc : w.d.metaB with
      | absent => rfl
      | torn => rfl
      | intact mm => rfl
      | publishing old mm =>
        exfalso
        have hpub : isPublishing w.d.metaB = true := by
          simp only [hc, isPublishing]
        rw [hnp.2] at hpub
        cases hpub
    · obtain ⟨m₀, hm₀⟩ := hf.validMeta
      refine ⟨m₀, ?_⟩
      show selectedMeta { w.d with
          metaB := MetaCopy.publishing w.d.metaB m } = some m₀
      rw [hsel]
      exact hm₀
    · intro c hc
      show selCopy { w.d with
          metaB := MetaCopy.publishing w.d.metaB m } = some c
      rw [hscopy]
      exact hf.loadCoherent c hc
    · intro c hc
      show publishTarget { w.d with
          metaB := MetaCopy.publishing w.d.metaB m } ≠ c
      rw [htgt]
      exact hf.targetNe c hc
    · constructor
      · intro t r2 ht2
        have ht2' : some (1, role) = some (t, r2) := ht2
        have hinj : (t, r2) = (1, role) := (Option.some.inj ht2').symm
        obtain ⟨ht0, -⟩ := Prod.mk.inj hinj
        subst ht0
        exact Or.inr ⟨rfl, rfl⟩
      · intro hn
        have hsome : ({ { w with d := { w.d with
            metaB := MetaCopy.publishing w.d.metaB m } } with
            inflight := some (1, role) }).inflight
            = some (1, role) := rfl
        rw [hsome] at hn
        cases hn
    · intro old mm h
      have h' : w.d.metaA = MetaCopy.publishing old mm := h
      have := hf.inflightGenA old mm h'
      show mm.gen = currentGen { w.d with
          metaB := MetaCopy.publishing w.d.metaB m } + 1
      rw [hcg]
      exact this
    · intro old mm h
      have h' : MetaCopy.publishing w.d.metaB m
          = MetaCopy.publishing old mm := h
      injection h' with h1 h2
      subst h1
      subst h2
      show m.gen = currentGen { w.d with
          metaB := MetaCopy.publishing w.d.metaB m } + 1
      rw [hcg]
      exact hgen
    · intro old mm m₁ h h1
      have h' : w.d.metaA = MetaCopy.publishing old mm := h
      have hpub : isPublishing w.d.metaA = true := by
        simp only [h', isPublishing]
      rw [hnp.1] at hpub
      cases hpub
    · intro old mm m₁ h h1
      have h' : MetaCopy.publishing w.d.metaB m
          = MetaCopy.publishing old mm := h
      injection h' with h1o h2m
      subst h1o
      subst h2m
      have h1' : intactMeta w.d.metaB = some m₁ := h1
      cases hA : intactMeta w.d.metaA <;> cases hB : intactMeta w.d.metaB
      · rw [hB] at h1'
        cases h1'
      · rename_i b
        exfalso
        have ht0 : publishTarget w.d = 0 := by
          simp only [publishTarget, hA, hB]
        rw [ht] at ht0
        cases ht0
      · rw [hB] at h1'
        cases h1'
      · rename_i a b
        by_cases hg : a.gen ≥ b.gen
        · have hm1 : m₁ = b := Option.some.inj (h1'.symm.trans hB)
          have hg1 : m₁.gen = b.gen := by rw [hm1]
          refine ⟨a, ?_, by omega⟩
          rfl
        · exfalso
          have ht0 : publishTarget w.d = 0 := by
            simp only [publishTarget, hA, hB, hg, ite_false]
          rw [ht] at ht0
          cases ht0
    · -- inflightEndOk
      intro t b e ht2
      have ht2' : some (1, role) = some (t, some (b, e)) := ht2
      have hinj : (t, some (b, e)) = (1, role) :=
        (Option.some.inj ht2').symm
      obtain ⟨-, hrole2⟩ := Prod.mk.inj hinj
      rcases hrole with ⟨b₀, e₀, hr, hb, he⟩ | hr
      · rw [hr] at hrole2
        have hinj2 : (b, e) = (b₀, e₀) := Option.some.inj hrole2
        obtain ⟨hbb, hee⟩ := Prod.mk.inj hinj2
        subst hbb
        subst hee
        exact ⟨hb, he⟩
      · rw [hr] at hrole2
        cases hrole2
    · exact hf.truncRetained
    · exact hf.namedStartOk
    · exact hf.namedFrontier
    · exact hf.boundOk



/-- Preservation for a publish step: the target copy
enters `publishing` with the fresh generation; the
recorded in-flight entry matches; the previous content
of the target is older than the selected copy's (the
target rule), which the crash-revert case will use. -/
theorem f8_step_publish {w w' : WState} (hf : F8 w) (m : Meta)
    (role : Option (Nat × Nat))
    (hs : wnext w (.publish m role) = some w') : F8 w' := by
  obtain ⟨him1, him2⟩ := hf.inflightMatch
  cases hinfl : w.inflight with
  | some tr =>
    exfalso
    obtain ⟨t, r2⟩ := tr
    have hpub : isPublishing w.d.metaA = true ∨
        isPublishing w.d.metaB = true := by
      rcases him1 t r2 hinfl with ⟨h0, hp⟩ | ⟨h1, hp⟩
      · exact Or.inl hp
      · exact Or.inr hp
    have hn : dnext w.d (.publishMeta m) = none := by
      rcases hpub with hp | hp <;> simp [dnext, hp]
    have hwn : wnext w (.publish m role) = none := by
      cases role with
      | none => simp [wnext, hn]
      | some br => simp [wnext, hn]
    rw [hwn] at hs
    cases hs
  | none =>
    have hnp : isPublishing w.d.metaA = false ∧
        isPublishing w.d.metaB = false := him2 hinfl
    -- Extract the S0.6 successor and the step's guard facts.
    cases role with
    | none =>
      have hex : ∃ d', dnext w.d (.publishMeta m) = some d' ∧
          w' = { { w with d := d' } with
            inflight := some (publishTarget w.d, none) } := by
        cases hd : dnext w.d (.publishMeta m) with
        | none =>
          exfalso
          have hwn : wnext w (.publish m none) = none := by
            simp [wnext, hd]
          rw [hwn] at hs
          cases hs
        | some d' =>
          refine ⟨d', rfl, ?_⟩
          have h3 : wnext w (.publish m none) = some { { w with
              d := d' } with
              inflight := some (publishTarget w.d, none) } := by
            simp [wnext, hd]
          rw [h3] at hs
          exact (Option.some.inj hs).symm
      obtain ⟨d', hd, hw'⟩ := hex
      subst hw'
      exact f8_publish_core hf m none hd (Or.inr rfl) hinfl hnp
    | some br =>
      obtain ⟨bound, e⟩ := br
      have hex : ∃ d', dnext w.d (.publishMeta m) = some d' ∧
          bound ≤ e ∧ endAt w e = true ∧
          m.ckpt = some (e - w.deleted) ∧
          w' = { { w with d := d' } with
            inflight := some (publishTarget w.d, some (bound, e)) } := by
        cases hd : dnext w.d (.publishMeta m) with
        | none =>
          exfalso
          have hwn : wnext w (.publish m (some (bound, e))) = none := by
            simp [wnext, hd]
          rw [hwn] at hs
          cases hs
        | some d' =>
          by_cases hg : bound ≤ e ∧ endAt w e = true ∧
              m.ckpt = some (e - w.deleted)
          · refine ⟨d', rfl, hg.1, hg.2.1, hg.2.2, ?_⟩
            have h3 : wnext w (.publish m (some (bound, e)))
                = some { { w with d := d' } with
                  inflight := some (publishTarget w.d,
                    some (bound, e)) } := by
              simp [wnext, hd, hg]
            rw [h3] at hs
            exact (Option.some.inj hs).symm
          · exfalso
            have hwn : wnext w (.publish m (some (bound, e))) = none := by
              simp [wnext, hd, hg]
            rw [hwn] at hs
            cases hs
      obtain ⟨d', hd, hble, hend, hckpt, hw'⟩ := hex
      subst hw'
      exact f8_publish_core hf m (some (bound, e)) hd
        (Or.inl ⟨bound, e, rfl, hble, hend⟩) hinfl hnp


/-- `endAt` depends only on the deleted count and the
durable stream. -/
theorem endAt_eq_of (w₁ w₂ : WState) (hd : w₁.deleted = w₂.deleted)
    (hrec : durableRecs w₁.d = durableRecs w₂.d) (g : Nat) :
    endAt w₁ g = endAt w₂ g := by
  unfold endAt recAt
  rw [hd, hrec]

/-- Selection after a fresh copy lands in slot A reads
the fresh copy. -/
theorem selectedMeta_of_fresh_A (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    selectedMeta { d with metaA := MetaCopy.intact m } = some m := by
  have hA' : intactMeta
      ({ d with metaA := MetaCopy.intact m }).metaA = some m := rfl
  cases hB' : intactMeta ({ d with metaA := MetaCopy.intact m }).metaB
  · simp [selectedMeta, hA', hB']
  · rename_i b
    have hb : b.gen ≤ currentGen d :=
      gen_le_currentGen d b (Or.inr hB')
    by_cases hgb : m.gen ≥ b.gen
    · simp [selectedMeta, hA', hB', hgb]
    · exact absurd (Nat.le_trans hb (Nat.le_of_lt hm)) hgb

/-- Selection after a fresh copy lands in slot B reads
the fresh copy. -/
theorem selectedMeta_of_fresh_B (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    selectedMeta { d with metaB := MetaCopy.intact m } = some m := by
  have hB' : intactMeta
      ({ d with metaB := MetaCopy.intact m }).metaB = some m := rfl
  cases hA' : intactMeta ({ d with metaB := MetaCopy.intact m }).metaA
  · simp [selectedMeta, hA', hB']
  · rename_i a
    have ha : a.gen ≤ currentGen d :=
      gen_le_currentGen d a (Or.inl hA')
    by_cases hgm : a.gen ≥ m.gen
    · exfalso
      have hlt : a.gen < m.gen := Nat.lt_of_le_of_lt ha hm
      omega
    · simp [selectedMeta, hA', hB', hgm]

/-- The publish target after a fresh copy lands in
slot A is B. -/
theorem publishTarget_fresh_A (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    publishTarget { d with metaA := MetaCopy.intact m } = 1 := by
  have hA' : intactMeta
      ({ d with metaA := MetaCopy.intact m }).metaA = some m := rfl
  cases hB' : intactMeta ({ d with metaA := MetaCopy.intact m }).metaB
  · simp [publishTarget, hA', hB']
  · rename_i b
    have hb : b.gen ≤ currentGen d :=
      gen_le_currentGen d b (Or.inr hB')
    by_cases hgb : m.gen ≥ b.gen
    · simp [publishTarget, hA', hB', hgb]
    · exact absurd (Nat.le_trans hb (Nat.le_of_lt hm)) hgb

/-- The publish target after a fresh copy lands in
slot B is A. -/
theorem publishTarget_fresh_B (d : DurableState) (m : Meta)
    (hm : currentGen d < m.gen) :
    publishTarget { d with metaB := MetaCopy.intact m } = 0 := by
  have hB' : intactMeta
      ({ d with metaB := MetaCopy.intact m }).metaB = some m := rfl
  cases hA' : intactMeta ({ d with metaB := MetaCopy.intact m }).metaA
  · simp [publishTarget, hA', hB']
  · rename_i a
    have ha : a.gen ≤ currentGen d :=
      gen_le_currentGen d a (Or.inl hA')
    by_cases hgm : a.gen ≥ m.gen
    · exfalso
      have hlt : a.gen < m.gen := Nat.lt_of_le_of_lt ha hm
      omega
    · simp [publishTarget, hA', hB', hgm]

/-- Landing never changes the deleted count. -/
theorem landPublish_deleted (w : WState) (t : Nat)
    (role : Option (Nat × Nat)) :
    (landPublish w t role).deleted = w.deleted := by
  cases role <;> rfl

/-- The shared landing core: a publish on copy `t`
with meta `m` lands in the durable state `d'` (the
copy now intact, the other copy and the log/pages
unchanged), and the bookkeeping is `landPublish`'s.
The invariant is re-established: the landed copy is
selected (fresh generation), the target flips, the
named bound (if any) is recorded with its named start,
and no copy is publishing any more. -/
theorem f8_land_core {w : WState} (hf : F8 w) {t : Nat} {m : Meta}
    (role : Option (Nat × Nat)) {d' : DurableState}
    (ht01 : t = 0 ∨ t = 1)
    (hinfl : w.inflight = some (t, role))
    (hpreA : t = 0 → ∃ old, w.d.metaA = MetaCopy.publishing old m)
    (hpreB : t = 1 → ∃ old, w.d.metaB = MetaCopy.publishing old m)
    (hlandA : t = 0 → d'.metaA = MetaCopy.intact m ∧
      d'.metaB = w.d.metaB)
    (hlandB : t = 1 → d'.metaB = MetaCopy.intact m ∧
      d'.metaA = w.d.metaA)
    (hsegs : d'.segs = w.d.segs)
    (hwal : ∀ e ∈ d'.pages, targetStamp e.2 ≤ globalFlushed w)
    (hmono : ∀ e ∈ d'.pages, ∀ o n,
      e.2 = PageDurable.writing (some o) n → o ≤ n) :
    F8 { landPublish w t role with d := d' } := by
  have hd0 : ({ landPublish w t role with d := d' }).deleted
      = w.deleted := landPublish_deleted w t role
  have hgf : globalFlushed { landPublish w t role with d := d' }
      = globalFlushed w := by
    unfold globalFlushed flushedUpto durableRecs
    rw [hd0, hsegs]
  have hend : ∀ e, endAt { landPublish w t role with d := d' } e
      = endAt w e := by
    intro e
    apply endAt_eq_of
    · exact hd0
    · unfold durableRecs
      rw [hsegs]
  -- The copy that was not the publish target was not
  -- publishing (discipline), and the landed meta is
  -- fresh.
  have hnpA_pre : t = 1 → isPublishing w.d.metaA = false := by
    intro ht
    obtain ⟨old, hold⟩ := hpreB ht
    have h1 : isPublishing w.d.metaB = true := by
      simp only [hold, isPublishing]
    cases h2 : w.d.metaA with
    | absent => simp only [h2, isPublishing]
    | torn => simp only [h2, isPublishing]
    | intact mm => simp only [h2, isPublishing]
    | publishing old₂ m₂ =>
      exfalso
      have h2' : isPublishing w.d.metaA = true := by
        simp only [h2, isPublishing]
      exact hf.pubDiscipline ⟨h2', h1⟩
  have hnpB_pre : t = 0 → isPublishing w.d.metaB = false := by
    intro ht
    obtain ⟨old, hold⟩ := hpreA ht
    have h1 : isPublishing w.d.metaA = true := by
      simp only [hold, isPublishing]
    cases h2 : w.d.metaB with
    | absent => simp only [h2, isPublishing]
    | torn => simp only [h2, isPublishing]
    | intact mm => simp only [h2, isPublishing]
    | publishing old₂ m₂ =>
      exfalso
      have h2' : isPublishing w.d.metaB = true := by
        simp only [h2, isPublishing]
      exact hf.pubDiscipline ⟨h1, h2'⟩
  have hmgen : m.gen = currentGen w.d + 1 := by
    rcases ht01 with ht | ht
    · obtain ⟨old, hold⟩ := hpreA ht
      exact hf.inflightGenA old m hold
    · obtain ⟨old, hold⟩ := hpreB ht
      exact hf.inflightGenB old m hold
  have hmlt : currentGen w.d < m.gen := by omega
  rcases role with _ | ⟨bound, e⟩
  · -- plain publish lands (no truncation licence)
    rcases ht01 with rfl | rfl
    · -- target A
      obtain ⟨hAi, hBi⟩ := hlandA rfl
      have e1 : intactMeta d'.metaA
          = intactMeta ({ w.d with
              metaA := MetaCopy.intact m }).metaA := by rw [hAi]
      have e2 : intactMeta d'.metaB
          = intactMeta ({ w.d with
              metaA := MetaCopy.intact m }).metaB := by rw [hBi]
      have hsel : selectedMeta d' = some m := by
        rw [selectedMeta_eq_of_intactEq d' _ e1 e2]
        exact selectedMeta_of_fresh_A w.d m hmlt
      have hscopy : selCopy d' = some 0 := by
        rw [selCopy_eq_of_intactEq d' _ e1 e2]
        exact selCopy_fresh_A w.d m hmlt
      have htgt : publishTarget d' = 1 := by
        rw [publishTarget_eq_of_intactEq d' _ e1 e2]
        exact publishTarget_fresh_A w.d m hmlt
      have hnpA' : isPublishing d'.metaA = false := by
        simp only [hAi, isPublishing]
      have hnpB' : isPublishing d'.metaB = false := by
        rw [hBi]; exact hnpB_pre rfl
      refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ⟨m, hsel⟩, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
      · intro h
        rw [hnpA'] at h
        cases h.1
      · intro x hx
        rw [hgf]
        exact hwal x hx
      · intro x hx o n h
        exact hmono x hx o n h
      · show shallowCopy d'.metaA = true
        cases h2 : d'.metaA with
        | absent => rfl
        | torn => rfl
        | intact mm => rfl
        | publishing old mm => rw [hAi] at h2; cases h2
      · rw [hBi]; exact hf.shallowB
      · intro c hc
        have hc' : (some 0 : Option Nat) = some c := hc
        have hcc : c = 0 := (Option.some.inj hc').symm
        rw [hcc]
        exact hscopy
      · intro c hc
        have hc' : (some 0 : Option Nat) = some c := hc
        have hcc : c = 0 := (Option.some.inj hc').symm
        rw [hcc, htgt]
        omega
      · intro t' r' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', r') := ht'
        cases ht''
      · intro _
        exact ⟨hnpA', hnpB'⟩
      · intro old mm h
        have h' : d'.metaA = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaA = true := by
          simp only [h', isPublishing]
        rw [hnpA'] at h1
        cases h1
      · intro old mm h
        have h' : d'.metaB = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaB = true := by
          simp only [h', isPublishing]
        rw [hnpB'] at h1
        cases h1
      · intro old mm m₁ h h1
        have h'' : d'.metaA = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaA = true := by
          simp only [h'', isPublishing]
        rw [hnpA'] at h2'
        cases h2'
      · intro old mm m₁ h h1
        have h'' : d'.metaB = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaB = true := by
          simp only [h'', isPublishing]
        rw [hnpB'] at h2'
        cases h2'
      · intro t' b e' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', some (b, e')) := ht'
        cases ht''
      · intro e' he
        rw [hend e']
        exact hf.truncRetained e' he
      · show w.namedStart ≤ w.deleted ∨
          w.namedStart ∈ segStarts w.deleted d'.segs
        rw [hsegs]
        exact hf.namedStartOk
      · show w.namedStart ≤
          globalFlushed { landPublish w 0 none with d := d' }
        rw [hgf]
        exact hf.namedFrontier
      · exact hf.boundOk
    · -- target B
      obtain ⟨hBi, hAi⟩ := hlandB rfl
      have e1 : intactMeta d'.metaA
          = intactMeta ({ w.d with
              metaB := MetaCopy.intact m }).metaA := by rw [hAi]
      have e2 : intactMeta d'.metaB
          = intactMeta ({ w.d with
              metaB := MetaCopy.intact m }).metaB := by rw [hBi]
      have hsel : selectedMeta d' = some m := by
        rw [selectedMeta_eq_of_intactEq d' _ e1 e2]
        exact selectedMeta_of_fresh_B w.d m hmlt
      have hscopy : selCopy d' = some 1 := by
        rw [selCopy_eq_of_intactEq d' _ e1 e2]
        exact selCopy_fresh_B w.d m hmlt
      have htgt : publishTarget d' = 0 := by
        rw [publishTarget_eq_of_intactEq d' _ e1 e2]
        exact publishTarget_fresh_B w.d m hmlt
      have hnpA' : isPublishing d'.metaA = false := by
        rw [hAi]; exact hnpA_pre rfl
      have hnpB' : isPublishing d'.metaB = false := by
        simp only [hBi, isPublishing]
      refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ⟨m, hsel⟩, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
      · intro h
        rw [hnpB'] at h
        cases h.2
      · intro x hx
        rw [hgf]
        exact hwal x hx
      · intro x hx o n h
        exact hmono x hx o n h
      · rw [hAi]; exact hf.shallowA
      · show shallowCopy d'.metaB = true
        cases h2 : d'.metaB with
        | absent => rfl
        | torn => rfl
        | intact mm => rfl
        | publishing old mm => rw [hBi] at h2; cases h2
      · intro c hc
        have hc' : (some 1 : Option Nat) = some c := hc
        have hcc : c = 1 := (Option.some.inj hc').symm
        rw [hcc]
        exact hscopy
      · intro c hc
        have hc' : (some 1 : Option Nat) = some c := hc
        have hcc : c = 1 := (Option.some.inj hc').symm
        rw [hcc, htgt]
        omega
      · intro t' r' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', r') := ht'
        cases ht''
      · intro _
        exact ⟨hnpA', hnpB'⟩
      · intro old mm h
        have h' : d'.metaA = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaA = true := by
          simp only [h', isPublishing]
        rw [hnpA'] at h1
        cases h1
      · intro old mm h
        have h' : d'.metaB = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaB = true := by
          simp only [h', isPublishing]
        rw [hnpB'] at h1
        cases h1
      · intro old mm m₁ h h1
        have h'' : d'.metaA = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaA = true := by
          simp only [h'', isPublishing]
        rw [hnpA'] at h2'
        cases h2'
      · intro old mm m₁ h h1
        have h'' : d'.metaB = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaB = true := by
          simp only [h'', isPublishing]
        rw [hnpB'] at h2'
        cases h2'
      · intro t' b e' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', some (b, e')) := ht'
        cases ht''
      · intro e' he
        rw [hend e']
        exact hf.truncRetained e' he
      · show w.namedStart ≤ w.deleted ∨
          w.namedStart ∈ segStarts w.deleted d'.segs
        rw [hsegs]
        exact hf.namedStartOk
      · show w.namedStart ≤
          globalFlushed { landPublish w 1 none with d := d' }
        rw [hgf]
        exact hf.namedFrontier
      · exact hf.boundOk
  · -- a truncation-licensing publish lands
    obtain ⟨hbe, hende⟩ := hf.inflightEndOk t bound e hinfl
    have hendlt : e < globalFlushed w := endAt_lt w e hende
    have hdel : w.deleted ≤ e := (endAt_spec w e hende).1
    rcases ht01 with rfl | rfl
    · -- target A
      obtain ⟨hAi, hBi⟩ := hlandA rfl
      have e1 : intactMeta d'.metaA
          = intactMeta ({ w.d with
              metaA := MetaCopy.intact m }).metaA := by rw [hAi]
      have e2 : intactMeta d'.metaB
          = intactMeta ({ w.d with
              metaA := MetaCopy.intact m }).metaB := by rw [hBi]
      have hsel : selectedMeta d' = some m := by
        rw [selectedMeta_eq_of_intactEq d' _ e1 e2]
        exact selectedMeta_of_fresh_A w.d m hmlt
      have hscopy : selCopy d' = some 0 := by
        rw [selCopy_eq_of_intactEq d' _ e1 e2]
        exact selCopy_fresh_A w.d m hmlt
      have htgt : publishTarget d' = 1 := by
        rw [publishTarget_eq_of_intactEq d' _ e1 e2]
        exact publishTarget_fresh_A w.d m hmlt
      have hnpA' : isPublishing d'.metaA = false := by
        simp only [hAi, isPublishing]
      have hnpB' : isPublishing d'.metaB = false := by
        rw [hBi]; exact hnpB_pre rfl
      refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ⟨m, hsel⟩, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
      · intro h
        rw [hnpA'] at h
        cases h.1
      · intro x hx
        rw [hgf]
        exact hwal x hx
      · intro x hx o n h
        exact hmono x hx o n h
      · show shallowCopy d'.metaA = true
        cases h2 : d'.metaA with
        | absent => rfl
        | torn => rfl
        | intact mm => rfl
        | publishing old mm => rw [hAi] at h2; cases h2
      · rw [hBi]; exact hf.shallowB
      · intro c hc
        have hc' : (some 0 : Option Nat) = some c := hc
        have hcc : c = 0 := (Option.some.inj hc').symm
        rw [hcc]
        exact hscopy
      · intro c hc
        have hc' : (some 0 : Option Nat) = some c := hc
        have hcc : c = 0 := (Option.some.inj hc').symm
        rw [hcc, htgt]
        omega
      · intro t' r' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', r') := ht'
        cases ht''
      · intro _
        exact ⟨hnpA', hnpB'⟩
      · intro old mm h
        have h' : d'.metaA = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaA = true := by
          simp only [h', isPublishing]
        rw [hnpA'] at h1
        cases h1
      · intro old mm h
        have h' : d'.metaB = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaB = true := by
          simp only [h', isPublishing]
        rw [hnpB'] at h1
        cases h1
      · intro old mm m₁ h h1
        have h'' : d'.metaA = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaA = true := by
          simp only [h'', isPublishing]
        rw [hnpA'] at h2'
        cases h2'
      · intro old mm m₁ h h1
        have h'' : d'.metaB = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaB = true := by
          simp only [h'', isPublishing]
        rw [hnpB'] at h2'
        cases h2'
      · intro t' b e' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', some (b, e')) := ht'
        cases ht''
      · intro e' he
        rw [hend e']
        exact hf.truncRetained e' he
      · show segStartLe w bound ≤ w.deleted ∨
          segStartLe w bound ∈ segStarts w.deleted d'.segs
        rw [hsegs]
        rcases segStartLe_mem w bound with h | h
        · exact Or.inl (Nat.le_of_eq h)
        · exact Or.inr h
      · show segStartLe w bound ≤
          globalFlushed { landPublish w 0 (some (bound, e)) with
            d := d' }
        rw [hgf]
        have h1 := segStartLe_le w bound
        exact Nat.le_trans h1
          (Nat.le_trans (Nat.max_le.mpr ⟨hdel, hbe⟩)
            (Nat.le_of_lt hendlt))
      · exact hf.boundOk
    · -- target B
      obtain ⟨hBi, hAi⟩ := hlandB rfl
      have e1 : intactMeta d'.metaA
          = intactMeta ({ w.d with
              metaB := MetaCopy.intact m }).metaA := by rw [hAi]
      have e2 : intactMeta d'.metaB
          = intactMeta ({ w.d with
              metaB := MetaCopy.intact m }).metaB := by rw [hBi]
      have hsel : selectedMeta d' = some m := by
        rw [selectedMeta_eq_of_intactEq d' _ e1 e2]
        exact selectedMeta_of_fresh_B w.d m hmlt
      have hscopy : selCopy d' = some 1 := by
        rw [selCopy_eq_of_intactEq d' _ e1 e2]
        exact selCopy_fresh_B w.d m hmlt
      have htgt : publishTarget d' = 0 := by
        rw [publishTarget_eq_of_intactEq d' _ e1 e2]
        exact publishTarget_fresh_B w.d m hmlt
      have hnpA' : isPublishing d'.metaA = false := by
        rw [hAi]; exact hnpA_pre rfl
      have hnpB' : isPublishing d'.metaB = false := by
        simp only [hBi, isPublishing]
      refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ⟨m, hsel⟩, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
      · intro h
        rw [hnpB'] at h
        cases h.2
      · intro x hx
        rw [hgf]
        exact hwal x hx
      · intro x hx o n h
        exact hmono x hx o n h
      · rw [hAi]; exact hf.shallowA
      · show shallowCopy d'.metaB = true
        cases h2 : d'.metaB with
        | absent => rfl
        | torn => rfl
        | intact mm => rfl
        | publishing old mm => rw [hBi] at h2; cases h2
      · intro c hc
        have hc' : (some 1 : Option Nat) = some c := hc
        have hcc : c = 1 := (Option.some.inj hc').symm
        rw [hcc]
        exact hscopy
      · intro c hc
        have hc' : (some 1 : Option Nat) = some c := hc
        have hcc : c = 1 := (Option.some.inj hc').symm
        rw [hcc, htgt]
        omega
      · intro t' r' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', r') := ht'
        cases ht''
      · intro _
        exact ⟨hnpA', hnpB'⟩
      · intro old mm h
        have h' : d'.metaA = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaA = true := by
          simp only [h', isPublishing]
        rw [hnpA'] at h1
        cases h1
      · intro old mm h
        have h' : d'.metaB = MetaCopy.publishing old mm := h
        have h1 : isPublishing d'.metaB = true := by
          simp only [h', isPublishing]
        rw [hnpB'] at h1
        cases h1
      · intro old mm m₁ h h1
        have h'' : d'.metaA = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaA = true := by
          simp only [h'', isPublishing]
        rw [hnpA'] at h2'
        cases h2'
      · intro old mm m₁ h h1
        have h'' : d'.metaB = MetaCopy.publishing old mm := h
        have h2' : isPublishing d'.metaB = true := by
          simp only [h'', isPublishing]
        rw [hnpB'] at h2'
        cases h2'
      · intro t' b e' ht'
        have ht'' : (none : Option (Nat × Option (Nat × Nat)))
            = some (t', some (b, e')) := ht'
        cases ht''
      · intro e' he
        rw [hend e']
        exact hf.truncRetained e' he
      · show segStartLe w bound ≤ w.deleted ∨
          segStartLe w bound ∈ segStarts w.deleted d'.segs
        rw [hsegs]
        rcases segStartLe_mem w bound with h | h
        · exact Or.inl (Nat.le_of_eq h)
        · exact Or.inr h
      · show segStartLe w bound ≤
          globalFlushed { landPublish w 1 (some (bound, e)) with
            d := d' }
        rw [hgf]
        have h1 := segStartLe_le w bound
        exact Nat.le_trans h1
          (Nat.le_trans (Nat.max_le.mpr ⟨hdel, hbe⟩)
            (Nat.le_of_lt hendlt))
      · exact hf.boundOk


/-- Crash-resolved pages still obey the WAL rule:
resolution produces stable entries at stamps the
pre-crash entries already bounded. -/
theorem resolvePages_wal {w : WState} (hf : F8 w)
    (pr : List (Nat × PageRes)) :
    ∀ e ∈ resolvePages pr w.d.pages,
      targetStamp e.2 ≤ globalFlushed w := by
  intro e he
  obtain ⟨a, ha, har⟩ := List.mem_filterMap.mp he
  obtain ⟨p, pd⟩ := a
  cases pd with
  | stable s =>
    have h2 : resolvePage pr (p, .stable s)
        = some (p, .stable s) := rfl
    rw [h2] at har
    have he2 : e = (p, .stable s) := (Option.some.inj har).symm
    rw [he2]
    exact hf.walRule (p, .stable s) ha
  | writing old new =>
    cases hlook : Model.alookup pr p with
    | some res =>
      cases res with
      | landed =>
        have h2 : resolvePage pr (p, .writing old new)
            = some (p, .stable new) := by
          simp [resolvePage, hlook]
        rw [h2] at har
        have he2 : e = (p, .stable new) :=
          (Option.some.inj har).symm
        rw [he2]
        exact hf.walRule (p, .writing old new) ha
      | absent =>
        cases old with
        | none =>
          exfalso
          have h2 : resolvePage pr (p, .writing none new)
              = none := by
            simp [resolvePage, hlook]
          rw [h2] at har
          cases har
        | some o =>
          have h2 : resolvePage pr (p, .writing (some o) new)
              = some (p, .stable o) := by
            simp [resolvePage, hlook]
          rw [h2] at har
          have he2 : e = (p, .stable o) :=
            (Option.some.inj har).symm
          rw [he2]
          exact Nat.le_trans
            (hf.wbMono (p, .writing (some o) new) ha o new rfl)
            (hf.walRule (p, .writing (some o) new) ha)
    | none =>
      cases old with
      | none =>
        exfalso
        have h2 : resolvePage pr (p, .writing none new)
            = none := by
          simp [resolvePage, hlook]
        rw [h2] at har
        cases har
      | some o =>
        have h2 : resolvePage pr (p, .writing (some o) new)
            = some (p, .stable o) := by
          simp [resolvePage, hlook]
        rw [h2] at har
        have he2 : e = (p, .stable o) :=
          (Option.some.inj har).symm
        rw [he2]
        exact Nat.le_trans
          (hf.wbMono (p, .writing (some o) new) ha o new rfl)
          (hf.walRule (p, .writing (some o) new) ha)

/-- Crash-resolved pages contain no writing entry, so
write-back monotonicity is vacuous for them. -/
theorem resolvePages_mono {w : WState} (hf : F8 w)
    (pr : List (Nat × PageRes)) :
    ∀ e ∈ resolvePages pr w.d.pages, ∀ o n,
      e.2 = PageDurable.writing (some o) n → o ≤ n := by
  intro e he o n h
  obtain ⟨a, ha, har⟩ := List.mem_filterMap.mp he
  obtain ⟨p, pd⟩ := a
  cases pd with
  | stable s =>
    have h2 : resolvePage pr (p, .stable s)
        = some (p, .stable s) := rfl
    rw [h2] at har
    have he2 : e = (p, .stable s) := (Option.some.inj har).symm
    rw [he2] at h
    change PageDurable.stable s
      = PageDurable.writing (some o) n at h
    cases h
  | writing old new =>
    cases hlook : Model.alookup pr p with
    | some res =>
      cases res with
      | landed =>
        have h2 : resolvePage pr (p, .writing old new)
            = some (p, .stable new) := by
          simp [resolvePage, hlook]
        rw [h2] at har
        have he2 : e = (p, .stable new) :=
          (Option.some.inj har).symm
        rw [he2] at h
        change PageDurable.stable new
          = PageDurable.writing (some o) n at h
        cases h
      | absent =>
        cases old with
        | none =>
          exfalso
          have h2 : resolvePage pr (p, .writing none new)
              = none := by
            simp [resolvePage, hlook]
          rw [h2] at har
          cases har
        | some o' =>
          have h2 : resolvePage pr (p, .writing (some o') new)
              = some (p, .stable o') := by
            simp [resolvePage, hlook]
          rw [h2] at har
          have he2 : e = (p, .stable o') :=
            (Option.some.inj har).symm
          rw [he2] at h
          change PageDurable.stable o'
            = PageDurable.writing (some o) n at h
          cases h
    | none =>
      cases old with
      | none =>
        exfalso
        have h2 : resolvePage pr (p, .writing none new)
            = none := by
          simp [resolvePage, hlook]
        rw [h2] at har
        cases har
      | some o' =>
        have h2 : resolvePage pr (p, .writing (some o') new)
            = some (p, .stable o') := by
          simp [resolvePage, hlook]
        rw [h2] at har
        have he2 : e = (p, .stable o') :=
          (Option.some.inj har).symm
        rw [he2] at h
        change PageDurable.stable o'
          = PageDurable.writing (some o) n at h
        cases h

/-- The three meta views at an intact pair `(none,
some b)`. -/
theorem views_none_some (d : DurableState) (b : Meta)
    (hA : intactMeta d.metaA = none)
    (hB : intactMeta d.metaB = some b) :
    selCopy d = some 1 ∧ publishTarget d = 0 ∧
      selectedMeta d = some b := by
  have e1 : intactMeta d.metaA
      = intactMeta ({ { d with metaA := MetaCopy.torn } with
          metaB := MetaCopy.intact b }).metaA := by
    show intactMeta d.metaA = none; exact hA
  have e2 : intactMeta d.metaB
      = intactMeta ({ { d with metaA := MetaCopy.torn } with
          metaB := MetaCopy.intact b }).metaB := by
    show intactMeta d.metaB = some b; exact hB
  have hA' : intactMeta ({ { d with metaA := MetaCopy.torn } with
      metaB := MetaCopy.intact b }).metaA = none := rfl
  have hB' : intactMeta ({ { d with metaA := MetaCopy.torn } with
      metaB := MetaCopy.intact b }).metaB = some b := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [selCopy_eq_of_intactEq d _ e1 e2]
    simp [selCopy, hA', hB']
  · rw [publishTarget_eq_of_intactEq d _ e1 e2]
    simp [publishTarget, hA', hB']
  · rw [selectedMeta_eq_of_intactEq d _ e1 e2]
    simp [selectedMeta, hA', hB']

/-- The three meta views at an intact pair `(some a,
none)`. -/
theorem views_some_none (d : DurableState) (a : Meta)
    (hA : intactMeta d.metaA = some a)
    (hB : intactMeta d.metaB = none) :
    selCopy d = some 0 ∧ publishTarget d = 1 ∧
      selectedMeta d = some a := by
  have e1 : intactMeta d.metaA
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.torn }).metaA := by
    show intactMeta d.metaA = some a; exact hA
  have e2 : intactMeta d.metaB
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.torn }).metaB := by
    show intactMeta d.metaB = none; exact hB
  have hA' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.torn }).metaA = some a := rfl
  have hB' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.torn }).metaB = none := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [selCopy_eq_of_intactEq d _ e1 e2]
    simp [selCopy, hA', hB']
  · rw [publishTarget_eq_of_intactEq d _ e1 e2]
    simp [publishTarget, hA', hB']
  · rw [selectedMeta_eq_of_intactEq d _ e1 e2]
    simp [selectedMeta, hA', hB']

/-- The three meta views at an intact pair `(some a,
some b)` with `a` strictly older. -/
theorem views_pair_lt (d : DurableState) (a b : Meta)
    (hA : intactMeta d.metaA = some a)
    (hB : intactMeta d.metaB = some b) (h : a.gen < b.gen) :
    selCopy d = some 1 ∧ publishTarget d = 0 ∧
      selectedMeta d = some b := by
  have e1 : intactMeta d.metaA
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.intact b }).metaA := by
    show intactMeta d.metaA = some a; exact hA
  have e2 : intactMeta d.metaB
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.intact b }).metaB := by
    show intactMeta d.metaB = some b; exact hB
  have hA' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.intact b }).metaA = some a := rfl
  have hB' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.intact b }).metaB = some b := rfl
  have hng : ¬ a.gen ≥ b.gen := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [selCopy_eq_of_intactEq d _ e1 e2]
    simp [selCopy, hA', hB', hng]
  · rw [publishTarget_eq_of_intactEq d _ e1 e2]
    simp [publishTarget, hA', hB', hng]
  · rw [selectedMeta_eq_of_intactEq d _ e1 e2]
    simp [selectedMeta, hA', hB', hng]

/-- The three meta views at an intact pair `(some a,
some b)` with `b` not newer. -/
theorem views_pair_ge (d : DurableState) (a b : Meta)
    (hA : intactMeta d.metaA = some a)
    (hB : intactMeta d.metaB = some b) (h : b.gen ≤ a.gen) :
    selCopy d = some 0 ∧ publishTarget d = 1 ∧
      selectedMeta d = some a := by
  have e1 : intactMeta d.metaA
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.intact b }).metaA := by
    show intactMeta d.metaA = some a; exact hA
  have e2 : intactMeta d.metaB
      = intactMeta ({ { d with metaA := MetaCopy.intact a } with
          metaB := MetaCopy.intact b }).metaB := by
    show intactMeta d.metaB = some b; exact hB
  have hA' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.intact b }).metaA = some a := rfl
  have hB' : intactMeta ({ { d with metaA := MetaCopy.intact a } with
      metaB := MetaCopy.intact b }).metaB = some b := rfl
  have hge : a.gen ≥ b.gen := h
  refine ⟨?_, ?_, ?_⟩
  · rw [selCopy_eq_of_intactEq d _ e1 e2]
    simp [selCopy, hA', hB', hge]
  · rw [publishTarget_eq_of_intactEq d _ e1 e2]
    simp [publishTarget, hA', hB', hge]
  · rw [selectedMeta_eq_of_intactEq d _ e1 e2]
    simp [selectedMeta, hA', hB', hge]

/-- Preservation for `endPublish`: the publish
completes, so this is the landing core at the S0.6
successor. -/
theorem f8_step_endPublish {w w' : WState} (hf : F8 w)
    (hs : wnext w .endPublish = some w') : F8 w' := by
  obtain ⟨him1, him2⟩ := hf.inflightMatch
  cases hinfl : w.inflight with
  | none =>
    exfalso
    have hnp := him2 hinfl
    have hn : dnext w.d .endPublish = none := by
      cases hcA : w.d.metaA with
      | publishing old m =>
        exfalso
        have h2 : isPublishing w.d.metaA = true := by
          simp only [hcA, isPublishing]
        rw [hnp.1] at h2
        cases h2
      | absent =>
        cases hcB : w.d.metaB with
        | publishing old m =>
          exfalso
          have h2 : isPublishing w.d.metaB = true := by
            simp only [hcB, isPublishing]
          rw [hnp.2] at h2
          cases h2
        | absent => simp [dnext, hcA, hcB]
        | torn => simp [dnext, hcA, hcB]
        | intact mm => simp [dnext, hcA, hcB]
      | torn =>
        cases hcB : w.d.metaB with
        | publishing old m =>
          exfalso
          have h2 : isPublishing w.d.metaB = true := by
            simp only [hcB, isPublishing]
          rw [hnp.2] at h2
          cases h2
        | absent => simp [dnext, hcA, hcB]
        | torn => simp [dnext, hcA, hcB]
        | intact mm => simp [dnext, hcA, hcB]
      | intact mm =>
        cases hcB : w.d.metaB with
        | publishing old m =>
          exfalso
          have h2 : isPublishing w.d.metaB = true := by
            simp only [hcB, isPublishing]
          rw [hnp.2] at h2
          cases h2
        | absent => simp [dnext, hcA, hcB]
        | torn => simp [dnext, hcA, hcB]
        | intact mm => simp [dnext, hcA, hcB]
    have hwn : wnext w .endPublish = none := by
      simp [wnext, hn]
    rw [hwn] at hs
    cases hs
  | some tr =>
    obtain ⟨t, role⟩ := tr
    rcases him1 t role hinfl with ⟨ht0, hpA⟩ | ⟨ht1, hpB⟩
    · cases hcA : w.d.metaA with
      | publishing old m =>
        have hd : dnext w.d .endPublish
            = some { w.d with metaA := MetaCopy.intact m } := by
          simp [dnext, hcA]
        have hw' : w' = { landPublish w t role with
            d := { w.d with metaA := MetaCopy.intact m } } := by
          have h3 : wnext w .endPublish = some
              { landPublish w t role with
                d := { w.d with metaA := MetaCopy.intact m } } := by
            simp [wnext, hd, hinfl]
          rw [h3] at hs
          exact (Option.some.inj hs).symm
        subst hw'
        apply f8_land_core hf role
        · exact Or.inl ht0
        · exact hinfl
        · intro _; exact ⟨old, hcA⟩
        · intro hcon; rw [ht0] at hcon; cases hcon
        · intro _; exact ⟨rfl, rfl⟩
        · intro hcon; rw [ht0] at hcon; cases hcon
        · rfl
        · intro e he; exact hf.walRule e he
        · intro e he o n h; exact hf.wbMono e he o n h
      | absent => simp [hcA, isPublishing] at hpA
      | torn => simp [hcA, isPublishing] at hpA
      | intact mm => simp [hcA, isPublishing] at hpA
    · cases hcB : w.d.metaB with
      | publishing old m =>
        have hnpA : isPublishing w.d.metaA = false := by
          cases hcA : w.d.metaA with
          | absent => rfl
          | torn => rfl
          | intact mm => rfl
          | publishing old₂ m₂ =>
            exfalso
            have h2 : isPublishing w.d.metaA = true := by
              simp only [hcA, isPublishing]
            exact hf.pubDiscipline ⟨h2, hpB⟩
        have hd : dnext w.d .endPublish
            = some { w.d with metaB := MetaCopy.intact m } := by
          cases hcA : w.d.metaA with
          | publishing old₂ m₂ =>
            exfalso
            have h2 : isPublishing w.d.metaA = true := by
              simp only [hcA, isPublishing]
            exact hf.pubDiscipline ⟨h2, hpB⟩
          | absent => simp [dnext, hcA, hcB]
          | torn => simp [dnext, hcA, hcB]
          | intact mm => simp [dnext, hcA, hcB]
        have hw' : w' = { landPublish w t role with
            d := { w.d with metaB := MetaCopy.intact m } } := by
          have h3 : wnext w .endPublish = some
              { landPublish w t role with
                d := { w.d with metaB := MetaCopy.intact m } } := by
            simp [wnext, hd, hinfl]
          rw [h3] at hs
          exact (Option.some.inj hs).symm
        subst hw'
        apply f8_land_core hf role
        · exact Or.inr ht1
        · exact hinfl
        · intro hcon; rw [ht1] at hcon; cases hcon
        · intro _; exact ⟨old, hcB⟩
        · intro hcon; rw [ht1] at hcon; cases hcon
        · intro _; exact ⟨rfl, rfl⟩
        · rfl
        · intro e he; exact hf.walRule e he
        · intro e he o n h; exact hf.wbMono e he o n h
      | absent => simp [hcB, isPublishing] at hpB
      | torn => simp [hcB, isPublishing] at hpB
      | intact mm => simp [hcB, isPublishing] at hpB


/-- The crash core for a crash with no publish in
flight: both copies resolve to themselves (neither was
publishing), the log is untouched, and only the pages
are resolved. -/
theorem f8_crash_idle_core {w : WState} (hf : F8 w) (mr : MetaRes)
    {d' : DurableState}
    (hA : d'.metaA = resolveMeta mr w.d.metaA)
    (hB : d'.metaB = resolveMeta mr w.d.metaB)
    (hsegs : d'.segs = w.d.segs)
    (hwal : ∀ e ∈ d'.pages, targetStamp e.2 ≤ globalFlushed w)
    (hmono : ∀ e ∈ d'.pages, ∀ o n,
      e.2 = PageDurable.writing (some o) n → o ≤ n)
    (hnp : isPublishing w.d.metaA = false ∧
      isPublishing w.d.metaB = false) :
    F8 { w with d := d' } := by
  have hrA : resolveMeta mr w.d.metaA = w.d.metaA :=
    resolveMeta_of_not_publishing mr _ hnp.1
  have hrB : resolveMeta mr w.d.metaB = w.d.metaB :=
    resolveMeta_of_not_publishing mr _ hnp.2
  have hAi : intactMeta d'.metaA = intactMeta w.d.metaA := by
    rw [hA, hrA]
  have hBi : intactMeta d'.metaB = intactMeta w.d.metaB := by
    rw [hB, hrB]
  have hsel : selectedMeta d' = selectedMeta w.d :=
    selectedMeta_eq_of_intactEq d' _ hAi hBi
  have hscopy : selCopy d' = selCopy w.d :=
    selCopy_eq_of_intactEq d' _ hAi hBi
  have htgt : publishTarget d' = publishTarget w.d :=
    publishTarget_eq_of_intactEq d' _ hAi hBi
  have hcg : currentGen d' = currentGen w.d := by
    unfold currentGen
    rw [hsel]
  have hgf : globalFlushed { w with d := d' } = globalFlushed w := by
    unfold globalFlushed flushedUpto durableRecs
    rw [hsegs]
  have hend : ∀ e, endAt { w with d := d' } e = endAt w e := by
    intro e
    apply endAt_eq_of
    · rfl
    · unfold durableRecs
      rw [hsegs]
  have hnpA' : isPublishing d'.metaA = false := by
    rw [hA, hrA]; exact hnp.1
  have hnpB' : isPublishing d'.metaB = false := by
    rw [hB, hrB]; exact hnp.2
  refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
  · intro h
    have h1 : isPublishing d'.metaA = true := h.1
    rw [hnpA'] at h1
    cases h1
  · intro x hx
    rw [hgf]
    exact hwal x hx
  · intro x hx o n h
    exact hmono x hx o n h
  · show shallowCopy d'.metaA = true
    rw [hA, hrA]
    exact hf.shallowA
  · show shallowCopy d'.metaB = true
    rw [hB, hrB]
    exact hf.shallowB
  · obtain ⟨m0, hm0⟩ := hf.validMeta
    exact ⟨m0, by rw [hsel]; exact hm0⟩
  · intro c hc
    have hc' : w.loadedFrom = some c := hc
    show selCopy d' = some c
    rw [hscopy]
    exact hf.loadCoherent c hc'
  · intro c hc
    have hc' : w.loadedFrom = some c := hc
    show publishTarget d' ≠ c
    rw [htgt]
    exact hf.targetNe c hc'
  · intro t r ht
    have ht' : w.inflight = some (t, r) := ht
    rcases hf.inflightMatch.1 t r ht' with ⟨-, hp⟩ | ⟨-, hp⟩
    · rw [hnp.1] at hp
      cases hp
    · rw [hnp.2] at hp
      cases hp
  · intro _
    exact ⟨hnpA', hnpB'⟩
  · intro old mm h
    have h' : d'.metaA = MetaCopy.publishing old mm := h
    have h1 : isPublishing d'.metaA = true := by
      simp only [h', isPublishing]
    rw [hnpA'] at h1
    cases h1
  · intro old mm h
    have h' : d'.metaB = MetaCopy.publishing old mm := h
    have h1 : isPublishing d'.metaB = true := by
      simp only [h', isPublishing]
    rw [hnpB'] at h1
    cases h1
  · intro old mm m₁ h h1
    have h' : d'.metaA = MetaCopy.publishing old mm := h
    have h2 : isPublishing d'.metaA = true := by
      simp only [h', isPublishing]
    rw [hnpA'] at h2
    cases h2
  · intro old mm m₁ h h1
    have h' : d'.metaB = MetaCopy.publishing old mm := h
    have h2 : isPublishing d'.metaB = true := by
      simp only [h', isPublishing]
    rw [hnpB'] at h2
    cases h2
  · intro t b e ht
    have ht' : w.inflight = some (t, some (b, e)) := ht
    obtain ⟨h1, h2⟩ := hf.inflightEndOk t b e ht'
    exact ⟨h1, by rw [hend e]; exact h2⟩
  · intro e he
    have he' : w.lastTrunc = some e := he
    obtain ⟨h1, h2⟩ := hf.truncRetained e he'
    exact ⟨h1, by rw [hend e]; exact h2⟩
  · show w.namedStart ≤ w.deleted ∨
      w.namedStart ∈ segStarts w.deleted d'.segs
    rw [hsegs]
    exact hf.namedStartOk
  · show w.namedStart ≤ globalFlushed { w with d := d' }
    rw [hgf]
    exact hf.namedFrontier
  · exact hf.boundOk


/-- The crash core for a crash that resolves an
in-flight publish as torn or reverted: the publish is
forgotten (in-flight bookkeeping cleared), the target
copy falls back to a non-publishing state whose intact
content — if any — is older than the other copy's
(`pubOldOkA/B`), so selection and the publish target
are exactly what they were before the crash. -/
theorem f8_crash_revert_core {w : WState} (hf : F8 w) (mr : MetaRes)
    {t : Nat} (role : Option (Nat × Nat)) {d' : DurableState}
    (hinfl : w.inflight = some (t, role))
    (ht01 : t = 0 ∨ t = 1)
    (hmr : mr = MetaRes.torn ∨ mr = MetaRes.reverted)
    (hA : d'.metaA = resolveMeta mr w.d.metaA)
    (hB : d'.metaB = resolveMeta mr w.d.metaB)
    (hsegs : d'.segs = w.d.segs)
    (hwal : ∀ e ∈ d'.pages, targetStamp e.2 ≤ globalFlushed w)
    (hmono : ∀ e ∈ d'.pages, ∀ o n,
      e.2 = PageDurable.writing (some o) n → o ≤ n) :
    F8 { { w with d := d' } with inflight := none } := by
  have hgf : globalFlushed { { w with d := d' } with
      inflight := none } = globalFlushed w := by
    unfold globalFlushed flushedUpto durableRecs
    rw [hsegs]
  have hend : ∀ e, endAt { { w with d := d' } with
      inflight := none } e = endAt w e := by
    intro e
    apply endAt_eq_of
    · rfl
    · unfold durableRecs
      rw [hsegs]
  obtain ⟨him1, -⟩ := hf.inflightMatch
  rcases ht01 with rfl | rfl
  · -- the publish was on A
    rcases him1 0 role hinfl with ⟨-, hpA⟩ | ⟨hcon, -⟩
    · cases hcA : w.d.metaA with
      | publishing old m =>
        have hnpB : isPublishing w.d.metaB = false := by
          cases h2 : w.d.metaB with
          | absent => rfl
          | torn => rfl
          | intact mm => rfl
          | publishing old₂ m₂ =>
            exfalso
            have h2' : isPublishing w.d.metaB = true := by
              simp only [h2, isPublishing]
            exact hf.pubDiscipline ⟨hpA, h2'⟩
        have hrB : resolveMeta mr w.d.metaB = w.d.metaB :=
          resolveMeta_of_not_publishing mr _ hnpB
        have hBi : intactMeta d'.metaB = intactMeta w.d.metaB := by
          rw [hB, hrB]
        have hresA : d'.metaA
            = resolveMeta mr (MetaCopy.publishing old m) := by
          rw [hA, hcA]
        have hAi0 : intactMeta w.d.metaA = none := by
          simp only [hcA, intactMeta]
        have hsh : shallowCopy (MetaCopy.publishing old m)
            = true := by
          have h := hf.shallowA
          rw [hcA] at h
          exact h
        have holdnp : isPublishing old = false ∧
            shallowCopy old = true := by
          cases old with
          | publishing old₂ m₂ =>
            exfalso
            have hbad : shallowCopy (MetaCopy.publishing
                (MetaCopy.publishing old₂ m₂) m) = false := rfl
            rw [hbad] at hsh
            cases hsh
          | absent => exact ⟨rfl, rfl⟩
          | torn => exact ⟨rfl, rfl⟩
          | intact mm => exact ⟨rfl, rfl⟩
        cases hB2 : intactMeta w.d.metaB with
        | none =>
          exfalso
          obtain ⟨m0, hm0⟩ := hf.validMeta
          have hsel0 : selectedMeta w.d = none := by
            have e1 : intactMeta w.d.metaA
                = intactMeta ({ w.d with
                    metaA := MetaCopy.torn }).metaA := by
              show intactMeta w.d.metaA = none; exact hAi0
            have e2 : intactMeta w.d.metaB
                = intactMeta ({ w.d with
                    metaA := MetaCopy.torn }).metaB := rfl
            rw [selectedMeta_eq_of_intactEq w.d _ e1 e2]
            have hA' : intactMeta ({ w.d with
                metaA := MetaCopy.torn }).metaA = none := rfl
            have hB' : intactMeta ({ w.d with
                metaA := MetaCopy.torn }).metaB = none := by
              show intactMeta w.d.metaB = none; exact hB2
            simp [selectedMeta, hA', hB']
          rw [hsel0] at hm0
          cases hm0
        | some m₂ =>
          have hpre : selCopy w.d = some 1 ∧
              publishTarget w.d = 0 ∧
              selectedMeta w.d = some m₂ :=
            views_none_some w.d m₂ hAi0 hB2
          have hpost : selCopy d' = some 1 ∧
              publishTarget d' = 0 ∧
              selectedMeta d' = some m₂ ∧
              isPublishing d'.metaA = false ∧
              shallowCopy d'.metaA = true := by
            rcases hmr with rfl | rfl
            · have hresA' : d'.metaA = MetaCopy.torn := hresA
              have hAi' : intactMeta d'.metaA = none := by
                simp only [hresA', intactMeta]
              have hBi' : intactMeta d'.metaB = some m₂ := by
                rw [hBi]; exact hB2
              obtain ⟨v1, v2, v3⟩ :=
                views_none_some d' m₂ hAi' hBi'
              refine ⟨v1, v2, v3, ?_, ?_⟩
              · simp only [hresA', isPublishing]
              · simp only [hresA', shallowCopy]
            · have hresA' : d'.metaA = old := hresA
              cases hOld : intactMeta old with
              | none =>
                have hAi' : intactMeta d'.metaA = none := by
                  rw [hresA']; exact hOld
                have hBi' : intactMeta d'.metaB = some m₂ := by
                  rw [hBi]; exact hB2
                obtain ⟨v1, v2, v3⟩ :=
                  views_none_some d' m₂ hAi' hBi'
                exact ⟨v1, v2, v3, by rw [hresA']; exact holdnp.1,
                  by rw [hresA']; exact holdnp.2⟩
              | some m₁ =>
                obtain ⟨m₂', hm₂', hlt⟩ :=
                  hf.pubOldOkA old m m₁ hcA hOld
                have hm₂'2 : m₂' = m₂ :=
                  Option.some.inj (hm₂'.symm.trans hB2)
                have hlt2 : m₁.gen < m₂.gen := hm₂'2 ▸ hlt
                have hAi' : intactMeta d'.metaA = some m₁ := by
                  rw [hresA']; exact hOld
                have hBi' : intactMeta d'.metaB = some m₂ := by
                  rw [hBi]; exact hB2
                obtain ⟨v1, v2, v3⟩ :=
                  views_pair_lt d' m₁ m₂ hAi' hBi' hlt2
                exact ⟨v1, v2, v3, by rw [hresA']; exact holdnp.1,
                  by rw [hresA']; exact holdnp.2⟩
          obtain ⟨hv1, hv2, hv3, hnpA', hshA'⟩ := hpost
          have hnpB' : isPublishing d'.metaB = false := by
            rw [hB, hrB]; exact hnpB
          have hshB' : shallowCopy d'.metaB = true := by
            show shallowCopy d'.metaB = true
            rw [hB, hrB]; exact hf.shallowB
          refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
          · intro h
            have h1 : isPublishing d'.metaA = true := h.1
            rw [hnpA'] at h1
            cases h1
          · intro x hx
            rw [hgf]
            exact hwal x hx
          · intro x hx o n h
            exact hmono x hx o n h
          · show shallowCopy d'.metaA = true
            exact hshA'
          · exact hshB'
          · exact ⟨m₂, hv3⟩
          · intro c hc
            have hc' : w.loadedFrom = some c := hc
            have hcc : c = 1 := by
              have h1 := hf.loadCoherent c hc'
              rw [hpre.1] at h1
              exact (Option.some.inj h1).symm
            rw [hcc]
            exact hv1
          · intro c hc
            have hc' : w.loadedFrom = some c := hc
            have hcc : c = 1 := by
              have h1 := hf.loadCoherent c hc'
              rw [hpre.1] at h1
              exact (Option.some.inj h1).symm
            rw [hcc]
            show publishTarget d' ≠ 1
            rw [hv2]
            intro hcon
            cases hcon
          · intro t r ht
            have ht' : (none : Option (Nat × Option (Nat × Nat)))
                = some (t, r) := ht
            cases ht'
          · intro _
            exact ⟨hnpA', hnpB'⟩
          · intro old' mm h
            have h' : d'.metaA = MetaCopy.publishing old' mm := h
            have h1 : isPublishing d'.metaA = true := by
              simp only [h', isPublishing]
            rw [hnpA'] at h1
            cases h1
          · intro old' mm h
            have h' : d'.metaB = MetaCopy.publishing old' mm := h
            have h1 : isPublishing d'.metaB = true := by
              simp only [h', isPublishing]
            rw [hnpB'] at h1
            cases h1
          · intro old' mm m₁ h h1
            have h' : d'.metaA = MetaCopy.publishing old' mm := h
            have h2 : isPublishing d'.metaA = true := by
              simp only [h', isPublishing]
            rw [hnpA'] at h2
            cases h2
          · intro old' mm m₁ h h1
            have h' : d'.metaB = MetaCopy.publishing old' mm := h
            have h2 : isPublishing d'.metaB = true := by
              simp only [h', isPublishing]
            rw [hnpB'] at h2
            cases h2
          · intro t b e ht
            have ht' : (none : Option (Nat × Option (Nat × Nat)))
                = some (t, some (b, e)) := ht
            cases ht'
          · intro e he
            have he' : w.lastTrunc = some e := he
            obtain ⟨h1, h2⟩ := hf.truncRetained e he'
            exact ⟨h1, by rw [hend e]; exact h2⟩
          · show w.namedStart ≤ w.deleted ∨
              w.namedStart ∈ segStarts w.deleted d'.segs
            rw [hsegs]
            exact hf.namedStartOk
          · show w.namedStart ≤
              globalFlushed { { w with d := d' } with
                inflight := none }
            rw [hgf]
            exact hf.namedFrontier
          · exact hf.boundOk
      | absent => simp [hcA, isPublishing] at hpA
      | torn => simp [hcA, isPublishing] at hpA
      | intact mm => simp [hcA, isPublishing] at hpA
    · cases hcon
  · -- the publish was on B
    rcases him1 1 role hinfl with ⟨hcon, -⟩ | ⟨-, hpB⟩
    · cases hcon
    · cases hcB : w.d.metaB with
      | publishing old m =>
        have hnpA : isPublishing w.d.metaA = false := by
          cases h2 : w.d.metaA with
          | absent => rfl
          | torn => rfl
          | intact mm => rfl
          | publishing old₂ m₂ =>
            exfalso
            have h2' : isPublishing w.d.metaA = true := by
              simp only [h2, isPublishing]
            exact hf.pubDiscipline ⟨h2', hpB⟩
        have hrA : resolveMeta mr w.d.metaA = w.d.metaA :=
          resolveMeta_of_not_publishing mr _ hnpA
        have hAi : intactMeta d'.metaA = intactMeta w.d.metaA := by
          rw [hA, hrA]
        have hresB : d'.metaB
            = resolveMeta mr (MetaCopy.publishing old m) := by
          rw [hB, hcB]
        have hBi0 : intactMeta w.d.metaB = none := by
          simp only [hcB, intactMeta]
        have hsh : shallowCopy (MetaCopy.publishing old m)
            = true := by
          have h := hf.shallowB
          rw [hcB] at h
          exact h
        have holdnp : isPublishing old = false ∧
            shallowCopy old = true := by
          cases old with
          | publishing old₂ m₂ =>
            exfalso
            have hbad : shallowCopy (MetaCopy.publishing
                (MetaCopy.publishing old₂ m₂) m) = false := rfl
            rw [hbad] at hsh
            cases hsh
          | absent => exact ⟨rfl, rfl⟩
          | torn => exact ⟨rfl, rfl⟩
          | intact mm => exact ⟨rfl, rfl⟩
        cases hA2 : intactMeta w.d.metaA with
        | none =>
          exfalso
          obtain ⟨m0, hm0⟩ := hf.validMeta
          have hsel0 : selectedMeta w.d = none := by
            have e1 : intactMeta w.d.metaA
                = intactMeta ({ w.d with
                    metaB := MetaCopy.torn }).metaA := rfl
            have e2 : intactMeta w.d.metaB
                = intactMeta ({ w.d with
                    metaB := MetaCopy.torn }).metaB := by
              show intactMeta w.d.metaB = none; exact hBi0
            rw [selectedMeta_eq_of_intactEq w.d _ e1 e2]
            have hA' : intactMeta ({ w.d with
                metaB := MetaCopy.torn }).metaA = none := by
              show intactMeta w.d.metaA = none; exact hA2
            have hB' : intactMeta ({ w.d with
                metaB := MetaCopy.torn }).metaB = none := rfl
            simp [selectedMeta, hA', hB']
          rw [hsel0] at hm0
          cases hm0
        | some m₁ =>
          have hpre : selCopy w.d = some 0 ∧
              publishTarget w.d = 1 ∧
              selectedMeta w.d = some m₁ :=
            views_some_none w.d m₁ hA2 hBi0
          have hpost : selCopy d' = some 0 ∧
              publishTarget d' = 1 ∧
              selectedMeta d' = some m₁ ∧
              isPublishing d'.metaB = false ∧
              shallowCopy d'.metaB = true := by
            rcases hmr with rfl | rfl
            · have hresB' : d'.metaB = MetaCopy.torn := hresB
              have hBi' : intactMeta d'.metaB = none := by
                simp only [hresB', intactMeta]
              have hAi' : intactMeta d'.metaA = some m₁ := by
                rw [hAi]; exact hA2
              obtain ⟨v1, v2, v3⟩ :=
                views_some_none d' m₁ hAi' hBi'
              refine ⟨v1, v2, v3, ?_, ?_⟩
              · simp only [hresB', isPublishing]
              · simp only [hresB', shallowCopy]
            · have hresB' : d'.metaB = old := hresB
              cases hOld : intactMeta old with
              | none =>
                have hBi' : intactMeta d'.metaB = none := by
                  rw [hresB']; exact hOld
                have hAi' : intactMeta d'.metaA = some m₁ := by
                  rw [hAi]; exact hA2
                obtain ⟨v1, v2, v3⟩ :=
                  views_some_none d' m₁ hAi' hBi'
                exact ⟨v1, v2, v3, by rw [hresB']; exact holdnp.1,
                  by rw [hresB']; exact holdnp.2⟩
              | some m₂ =>
                obtain ⟨m₁', hm₁', hle⟩ :=
                  hf.pubOldOkB old m m₂ hcB hOld
                have hm₁'2 : m₁' = m₁ :=
                  Option.some.inj (hm₁'.symm.trans hA2)
                have hle2 : m₂.gen ≤ m₁.gen := hm₁'2 ▸ hle
                have hBi' : intactMeta d'.metaB = some m₂ := by
                  rw [hresB']; exact hOld
                have hAi' : intactMeta d'.metaA = some m₁ := by
                  rw [hAi]; exact hA2
                obtain ⟨v1, v2, v3⟩ :=
                  views_pair_ge d' m₁ m₂ hAi' hBi' hle2
                exact ⟨v1, v2, v3, by rw [hresB']; exact holdnp.1,
                  by rw [hresB']; exact holdnp.2⟩
          obtain ⟨hv1, hv2, hv3, hnpB', hshB'⟩ := hpost
          have hnpA' : isPublishing d'.metaA = false := by
            rw [hA, hrA]; exact hnpA
          have hshA' : shallowCopy d'.metaA = true := by
            show shallowCopy d'.metaA = true
            rw [hA, hrA]; exact hf.shallowA
          refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
          · intro h
            have h1 : isPublishing d'.metaB = true := h.2
            rw [hnpB'] at h1
            cases h1
          · intro x hx
            rw [hgf]
            exact hwal x hx
          · intro x hx o n h
            exact hmono x hx o n h
          · exact hshA'
          · show shallowCopy d'.metaB = true
            exact hshB'
          · exact ⟨m₁, hv3⟩
          · intro c hc
            have hc' : w.loadedFrom = some c := hc
            have hcc : c = 0 := by
              have h1 := hf.loadCoherent c hc'
              rw [hpre.1] at h1
              exact (Option.some.inj h1).symm
            rw [hcc]
            exact hv1
          · intro c hc
            have hc' : w.loadedFrom = some c := hc
            have hcc : c = 0 := by
              have h1 := hf.loadCoherent c hc'
              rw [hpre.1] at h1
              exact (Option.some.inj h1).symm
            rw [hcc]
            show publishTarget d' ≠ 0
            rw [hv2]
            intro hcon
            cases hcon
          · intro t r ht
            have ht' : (none : Option (Nat × Option (Nat × Nat)))
                = some (t, r) := ht
            cases ht'
          · intro _
            exact ⟨hnpA', hnpB'⟩
          · intro old' mm h
            have h' : d'.metaA = MetaCopy.publishing old' mm := h
            have h1 : isPublishing d'.metaA = true := by
              simp only [h', isPublishing]
            rw [hnpA'] at h1
            cases h1
          · intro old' mm h
            have h' : d'.metaB = MetaCopy.publishing old' mm := h
            have h1 : isPublishing d'.metaB = true := by
              simp only [h', isPublishing]
            rw [hnpB'] at h1
            cases h1
          · intro old' mm m₁' h h1
            have h' : d'.metaA = MetaCopy.publishing old' mm := h
            have h2 : isPublishing d'.metaA = true := by
              simp only [h', isPublishing]
            rw [hnpA'] at h2
            cases h2
          · intro old' mm m₁' h h1
            have h' : d'.metaB = MetaCopy.publishing old' mm := h
            have h2 : isPublishing d'.metaB = true := by
              simp only [h', isPublishing]
            rw [hnpB'] at h2
            cases h2
          · intro t b e ht
            have ht' : (none : Option (Nat × Option (Nat × Nat)))
                = some (t, some (b, e)) := ht
            cases ht'
          · intro e he
            have he' : w.lastTrunc = some e := he
            obtain ⟨h1, h2⟩ := hf.truncRetained e he'
            exact ⟨h1, by rw [hend e]; exact h2⟩
          · show w.namedStart ≤ w.deleted ∨
              w.namedStart ∈ segStarts w.deleted d'.segs
            rw [hsegs]
            exact hf.namedStartOk
          · show w.namedStart ≤
              globalFlushed { { w with d := d' } with
                inflight := none }
            rw [hgf]
            exact hf.namedFrontier
          · exact hf.boundOk
      | absent => simp [hcB, isPublishing] at hpB
      | torn => simp [hcB, isPublishing] at hpB
      | intact mm => simp [hcB, isPublishing] at hpB


/-- Preservation for `crash`: the three resolutions of
an in-flight publish are the landing core (landed) and
the revert core (torn/reverted); with no publish in
flight it is the idle core. Page resolutions are
bounded by `resolvePages_wal/mono`. -/
theorem f8_step_crash {w w' : WState} (hf : F8 w) (mr : MetaRes)
    (pr : List (Nat × PageRes))
    (hs : wnext w (.crash mr pr) = some w') : F8 w' := by
  have hd : dnext w.d (.crash mr pr) = some { w.d with
      pending := [], metaA := resolveMeta mr w.d.metaA,
      metaB := resolveMeta mr w.d.metaB,
      pages := resolvePages pr w.d.pages } := rfl
  cases hinfl : w.inflight with
  | none =>
    have hw' : w' = { w with d := { w.d with
        pending := [], metaA := resolveMeta mr w.d.metaA,
        metaB := resolveMeta mr w.d.metaB,
        pages := resolvePages pr w.d.pages } } := by
      have h3 : wnext w (.crash mr pr) = some { w with
          d := { w.d with
            pending := [], metaA := resolveMeta mr w.d.metaA,
            metaB := resolveMeta mr w.d.metaB,
            pages := resolvePages pr w.d.pages } } := by
        simp [wnext, hd, hinfl]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    obtain ⟨-, him2⟩ := hf.inflightMatch
    exact f8_crash_idle_core hf mr rfl rfl rfl
      (fun e he => resolvePages_wal hf pr e he)
      (fun e he o n h => resolvePages_mono hf pr e he o n h)
      (him2 hinfl)
  | some tr =>
    obtain ⟨t, role⟩ := tr
    obtain ⟨him1, -⟩ := hf.inflightMatch
    have ht01 : t = 0 ∨ t = 1 := by
      rcases him1 t role hinfl with ⟨h0, -⟩ | ⟨h1, -⟩
      · exact Or.inl h0
      · exact Or.inr h1
    cases mr with
    | landed =>
      have hw' : w' = { landPublish w t role with
          d := { w.d with
            pending := [],
            metaA := resolveMeta .landed w.d.metaA,
            metaB := resolveMeta .landed w.d.metaB,
            pages := resolvePages pr w.d.pages } } := by
        have h3 : wnext w (.crash .landed pr) = some
            { landPublish w t role with
              d := { w.d with
                pending := [],
                metaA := resolveMeta .landed w.d.metaA,
                metaB := resolveMeta .landed w.d.metaB,
                pages := resolvePages pr w.d.pages } } := by
          simp [wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      rcases him1 t role hinfl with ⟨ht0, hpA⟩ | ⟨ht1, hpB⟩
      · cases hcA : w.d.metaA with
        | publishing old m =>
          have hnpB : isPublishing w.d.metaB = false := by
            cases h2 : w.d.metaB with
            | absent => rfl
            | torn => rfl
            | intact mm => rfl
            | publishing old₂ m₂ =>
              exfalso
              have h2' : isPublishing w.d.metaB = true := by
                simp only [h2, isPublishing]
              exact hf.pubDiscipline ⟨hpA, h2'⟩
          apply f8_land_core hf role
          · exact Or.inl ht0
          · exact hinfl
          · intro _; exact ⟨old, hcA⟩
          · intro hcon; rw [ht0] at hcon; cases hcon
          · intro _
            refine ⟨?_, ?_⟩
            · rfl
            · show resolveMeta .landed w.d.metaB = w.d.metaB
              exact resolveMeta_of_not_publishing _ _ hnpB
          · intro hcon; rw [ht0] at hcon; cases hcon
          · rfl
          · intro e he; exact resolvePages_wal hf pr e he
          · intro e he o n h; exact resolvePages_mono hf pr e he o n h
        | absent => simp [hcA, isPublishing] at hpA
        | torn => simp [hcA, isPublishing] at hpA
        | intact mm => simp [hcA, isPublishing] at hpA
      · cases hcB : w.d.metaB with
        | publishing old m =>
          have hnpA : isPublishing w.d.metaA = false := by
            cases h2 : w.d.metaA with
            | absent => rfl
            | torn => rfl
            | intact mm => rfl
            | publishing old₂ m₂ =>
              exfalso
              have h2' : isPublishing w.d.metaA = true := by
                simp only [h2, isPublishing]
              exact hf.pubDiscipline ⟨h2', hpB⟩
          apply f8_land_core hf role
          · exact Or.inr ht1
          · exact hinfl
          · intro hcon; rw [ht1] at hcon; cases hcon
          · intro _; exact ⟨old, hcB⟩
          · intro hcon; rw [ht1] at hcon; cases hcon
          · intro _
            refine ⟨?_, ?_⟩
            · rfl
            · show resolveMeta .landed w.d.metaA = w.d.metaA
              exact resolveMeta_of_not_publishing _ _ hnpA
          · rfl
          · intro e he; exact resolvePages_wal hf pr e he
          · intro e he o n h; exact resolvePages_mono hf pr e he o n h
        | absent => simp [hcB, isPublishing] at hpB
        | torn => simp [hcB, isPublishing] at hpB
        | intact mm => simp [hcB, isPublishing] at hpB
    | torn =>
      have hw' : w' = { { w with d := { w.d with
          pending := [], metaA := resolveMeta .torn w.d.metaA,
          metaB := resolveMeta .torn w.d.metaB,
          pages := resolvePages pr w.d.pages } } with
          inflight := none } := by
        have h3 : wnext w (.crash .torn pr) = some
            { { w with d := { w.d with
                pending := [],
                metaA := resolveMeta .torn w.d.metaA,
                metaB := resolveMeta .torn w.d.metaB,
                pages := resolvePages pr w.d.pages } } with
              inflight := none } := by
          simp [wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      exact f8_crash_revert_core hf .torn role hinfl ht01
        (Or.inl rfl) rfl rfl rfl
        (fun e he => resolvePages_wal hf pr e he)
        (fun e he o n h => resolvePages_mono hf pr e he o n h)
    | reverted =>
      have hw' : w' = { { w with d := { w.d with
          pending := [], metaA := resolveMeta .reverted w.d.metaA,
          metaB := resolveMeta .reverted w.d.metaB,
          pages := resolvePages pr w.d.pages } } with
          inflight := none } := by
        have h3 : wnext w (.crash .reverted pr) = some
            { { w with d := { w.d with
                pending := [],
                metaA := resolveMeta .reverted w.d.metaA,
                metaB := resolveMeta .reverted w.d.metaB,
                pages := resolvePages pr w.d.pages } } with
              inflight := none } := by
          simp [wnext, hd, hinfl]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      exact f8_crash_revert_core hf .reverted role hinfl ht01
        (Or.inr rfl) rfl rfl rfl
        (fun e he => resolvePages_wal hf pr e he)
        (fun e he o n h => resolvePages_mono hf pr e he o n h)


/-- Dropping a durable prefix does not change the
record at a global LSN at or above the new deleted
count: the record is the same, at a shifted local
index. -/
theorem recAt_drop_prefix (w : WState) (segs' : List (List LogRec))
    (del' L g : Nat)
    (hrec : (segs'.flatten) = (durableRecs w.d).drop L)
    (hg : del' ≤ g) (hdel : del' = w.deleted + L)
    (hgd : w.deleted ≤ g) :
    recAt { w with d := { w.d with segs := segs' }, deleted := del' } g = recAt w g := by
  have h1 : recAt { w with d := { w.d with segs := segs' }, deleted := del' } g
      = (durableRecs { w.d with segs := segs' })[g - del']? := by
    unfold recAt
    rw [if_pos hg]
  have h2 : recAt w g = (durableRecs w.d)[g - w.deleted]? := by
    unfold recAt
    rw [if_pos hgd]
  rw [h1, h2]
  have h3 : durableRecs { w.d with segs := segs' }
      = segs'.flatten := rfl
  rw [h3, hrec, List.getElem?_drop]
  have h4 : L + (g - del') = g - w.deleted := by omega
  rw [h4]

/-- The state after a truncation step: leading whole
segments dropped, the deleted count grown by the
dropped length, and the licensing checkpoint and
bound recorded. -/
def truncState (w : WState) (bound e : Nat) : WState :=
  { { { { w with
      d := { w.d with segs := w.d.segs.drop (dropCount w.d.segs (bound - w.deleted)) } }
      with deleted := w.deleted + droppedLen w.d.segs (bound - w.deleted) }
      with lastTrunc := some e }
      with truncBound := some bound }

/-- Preservation for `truncate`: whole leading
segments below the named bound are dropped. The
global frontier is unchanged (the deleted count grows
by exactly the dropped length), the named
EndCheckpoint — at or above the bound, hence at or
above the new deleted count — is retained at a
shifted index, and the named start stays a retained
segment start (or behind the deleted count). -/
theorem f8_step_truncate {w w' : WState} (hf : F8 w)
    (hs : wnext w .truncate = some w') : F8 w' := by
  cases hinfl : w.inflight with
  | some tr =>
    exfalso
    have hwn : wnext w .truncate = none := by
      simp [wnext, hinfl]
    rw [hwn] at hs
    cases hs
  | none =>
    cases hnamed : w.named with
    | none =>
      exfalso
      have hwn : wnext w .truncate = none := by
        simp [wnext, hinfl, hnamed]
      rw [hwn] at hs
      cases hs
    | some be =>
      obtain ⟨bound, e⟩ := be
      have hguard : w.deleted ≤ bound ∧ bound ≤ e ∧
          endAt w e = true := by
        by_cases hg : w.deleted ≤ bound ∧ bound ≤ e ∧
            endAt w e = true
        · exact hg
        · exfalso
          have hwn : wnext w .truncate = none := by
            simp [wnext, hinfl, hnamed, hg]
          rw [hwn] at hs
          cases hs
      obtain ⟨hdelb, hbe, hende⟩ := hguard
      have hguard' : w.deleted ≤ bound ∧ bound ≤ e ∧
          endAt w e = true := ⟨hdelb, hbe, hende⟩
      have hw' : w' = truncState w bound e := by
        have h3 : wnext w .truncate
            = some (truncState w bound e) := by
          simp [wnext, hinfl, hnamed, hguard', truncState]
        rw [h3] at hs
        exact (Option.some.inj hs).symm
      subst hw'
      have hL : droppedLen w.d.segs (bound - w.deleted)
          = (w.d.segs.take
            (dropCount w.d.segs (bound - w.deleted))).flatten.length :=
        rfl
      have hdel' : w.deleted
          + droppedLen w.d.segs (bound - w.deleted) ≤ bound :=
        Nat.le_trans (Nat.add_le_add_left
          (droppedLen_le w.d.segs (bound - w.deleted)) w.deleted)
          (by omega)
      have hgf : globalFlushed (truncState w bound e)
          = globalFlushed w := by
        show (w.deleted
            + droppedLen w.d.segs (bound - w.deleted))
          + ((w.d.segs.drop
            (dropCount w.d.segs (bound - w.deleted))).flatten).length
          = w.deleted + (w.d.segs.flatten).length
        rw [flatten_drop, List.length_drop, hL]
        have hle := flatten_take_length_le w.d.segs
          (dropCount w.d.segs (bound - w.deleted))
        omega
      have hendS : ∀ g, w.deleted
          + droppedLen w.d.segs (bound - w.deleted) ≤ g →
          w.deleted ≤ g →
          endAt (truncState w bound e) g = endAt w g := by
        intro g hg hgd
        have hrec : recAt (truncState w bound e) g
            = recAt w g :=
          recAt_drop_prefix w
            (w.d.segs.drop (dropCount w.d.segs (bound - w.deleted)))
            (w.deleted + droppedLen w.d.segs (bound - w.deleted))
            (droppedLen w.d.segs (bound - w.deleted)) g
            (by rw [hL]; exact flatten_drop _ _) hg rfl hgd
        unfold endAt
        rw [hrec]
      refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
      · exact hf.pubDiscipline
      · intro x hx
        rw [hgf]
        exact hf.walRule x hx
      · intro x hx o n h
        exact hf.wbMono x hx o n h
      · exact hf.shallowA
      · exact hf.shallowB
      · exact hf.validMeta
      · exact hf.loadCoherent
      · exact hf.targetNe
      · intro t r ht
        have ht' : w.inflight = some (t, r) := ht
        rw [hinfl] at ht'
        cases ht'
      · intro _
        refine ⟨?_, ?_⟩
        · show isPublishing w.d.metaA = false
          exact (hf.inflightMatch.2 hinfl).1
        · show isPublishing w.d.metaB = false
          exact (hf.inflightMatch.2 hinfl).2
      · exact hf.inflightGenA
      · exact hf.inflightGenB
      · exact hf.pubOldOkA
      · exact hf.pubOldOkB
      · intro t b e' ht
        have ht' : w.inflight = some (t, some (b, e')) := ht
        rw [hinfl] at ht'
        cases ht'
      · intro e' he
        have he' : (some e : Option Nat) = some e' := he
        have hee : e' = e := (Option.some.inj he').symm
        refine ⟨?_, ?_⟩
        · show w.deleted
            + droppedLen w.d.segs (bound - w.deleted) ≤ e'
          rw [hee]
          exact Nat.le_trans hdel' hbe
        · rw [hee, hendS e (by omega) (by omega)]
          exact hende
      · -- the named start: unchanged, and the segment
        -- starts shift by the dropped prefix
        rcases hf.namedStartOk with h | h
        · exact Or.inl (Nat.le_trans h (Nat.le_add_right _ _))
        · rcases segStarts_mem_split w.deleted w.d.segs
            (dropCount w.d.segs (bound - w.deleted))
            w.namedStart h with h1 | h1
          · rw [← hL] at h1
            exact Or.inl h1
          · refine Or.inr ?_
            show w.namedStart ∈ segStarts (w.deleted
              + droppedLen w.d.segs (bound - w.deleted))
              (w.d.segs.drop
                (dropCount w.d.segs (bound - w.deleted)))
            have h2 : segStarts (w.deleted
                + droppedLen w.d.segs (bound - w.deleted))
                (w.d.segs.drop
                  (dropCount w.d.segs (bound - w.deleted)))
                = segStarts (w.deleted
                  + (w.d.segs.take (dropCount w.d.segs
                    (bound - w.deleted))).flatten.length)
                  (w.d.segs.drop
                    (dropCount w.d.segs (bound - w.deleted))) := by
              rw [hL]
            rw [h2]
            exact h1
      · show w.namedStart ≤ globalFlushed (truncState w bound e)
        rw [hgf]
        exact hf.namedFrontier
      · refine ⟨?_, ?_⟩
        · intro h
          have h' : (some bound : Option Nat) = none := h
          cases h'
        · intro b hb
          have hb' : (some bound : Option Nat) = some b := hb
          have hbb : b = bound := (Option.some.inj hb').symm
          subst hbb
          exact hdel'

/-- Preservation for `openRung1`: the loaded-from
copy is set to the selected copy; the target rule
(`publishTarget_ne_selCopy`) is exactly the needed
fact. -/
theorem f8_step_openRung1 {w w' : WState} (hf : F8 w)
    (hs : wnext w .openRung1 = some w') : F8 w' := by
  cases hsc : selCopy w.d with
  | none =>
    exfalso
    have hwn : wnext w .openRung1 = none := by
      simp [wnext, hsc]
    rw [hwn] at hs
    cases hs
  | some c =>
    have hw' : w' = { w with loadedFrom := some c } := by
      have h3 : wnext w .openRung1
          = some { w with loadedFrom := some c } := by
        simp [wnext, hsc]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ?_, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
    · exact hf.pubDiscipline
    · exact hf.walRule
    · exact hf.wbMono
    · exact hf.shallowA
    · exact hf.shallowB
    · exact hf.validMeta
    · intro c' hc
      have hc' : (some c : Option Nat) = some c' := hc
      have hcc : c' = c := (Option.some.inj hc').symm
      rw [hcc]
      exact hsc
    · intro c' hc
      have hc' : (some c : Option Nat) = some c' := hc
      have hcc : c' = c := (Option.some.inj hc').symm
      rw [hcc]
      exact publishTarget_ne_selCopy w.d c hsc
    · exact hf.inflightMatch
    · exact hf.inflightGenA
    · exact hf.inflightGenB
    · exact hf.pubOldOkA
    · exact hf.pubOldOkB
    · exact hf.inflightEndOk
    · exact hf.truncRetained
    · exact hf.namedStartOk
    · exact hf.namedFrontier
    · exact hf.boundOk

/-- Preservation for `openRung2`: the step is the
identity (the rung-2 open succeeds with nothing to
repair). -/
theorem f8_step_openRung2 {w w' : WState} (hf : F8 w)
    (hs : wnext w .openRung2 = some w') : F8 w' := by
  by_cases hcond : ((intactMeta w.d.metaA).isNone
      && (intactMeta w.d.metaB).isNone
      && !w.d.segs.isEmpty && !isPublishing w.d.metaA
      && !isPublishing w.d.metaB) = true
  · have h3 : wnext w .openRung2 = some w := by
      simp [wnext, hcond]
    rw [h3] at hs
    have : w' = w := (Option.some.inj hs).symm
    subst this
    exact hf
  · exfalso
    have hwn : wnext w .openRung2 = none := by
      simp [wnext, hcond]
    rw [hwn] at hs
    cases hs

/-- The republished state (both copies carrying the
same fresh meta `m`, loaded-from copy 0) satisfies
the invariant: the two copies agree, so selection is
copy 0 and the target is copy 1; everything else
transfers. -/
theorem f8_republish_state {w : WState} (hf : F8 w) (m : Meta)
    (hnpA : isPublishing w.d.metaA = false)
    (hnpB : isPublishing w.d.metaB = false) :
    F8 { { w with
        d := { { w.d with metaA := MetaCopy.intact m } with
          metaB := MetaCopy.intact m } }
        with loadedFrom := some 0 } := by
  have hviews : selCopy { { w.d with
      metaA := MetaCopy.intact m } with
      metaB := MetaCopy.intact m } = some 0 ∧
      publishTarget { { w.d with
        metaA := MetaCopy.intact m } with
        metaB := MetaCopy.intact m } = 1 ∧
      selectedMeta { { w.d with
        metaA := MetaCopy.intact m } with
        metaB := MetaCopy.intact m } = some m :=
    views_pair_ge _ _ _ rfl rfl (Nat.le_refl _)
  refine { pubDiscipline := ?_, walRule := ?_, wbMono := ?_, shallowA := ?_, shallowB := ?_, validMeta := ?_, loadCoherent := ?_, targetNe := ?_, inflightMatch := ⟨?_, ?_⟩, inflightGenA := ?_, inflightGenB := ?_, pubOldOkA := ?_, pubOldOkB := ?_, inflightEndOk := ?_, truncRetained := ?_, namedStartOk := ?_, namedFrontier := ?_, boundOk := ?_ }
  · intro h
    have h1 : isPublishing (MetaCopy.intact m) = true := h.1
    simp only [isPublishing] at h1
    cases h1
  · exact hf.walRule
  · exact hf.wbMono
  · show shallowCopy (MetaCopy.intact m) = true
    rfl
  · show shallowCopy (MetaCopy.intact m) = true
    rfl
  · exact ⟨m, hviews.2.2⟩
  · intro c hc
    have hc' : (some 0 : Option Nat) = some c := hc
    have hcc : c = 0 := (Option.some.inj hc').symm
    rw [hcc]
    exact hviews.1
  · intro c hc
    have hc' : (some 0 : Option Nat) = some c := hc
    have hcc : c = 0 := (Option.some.inj hc').symm
    rw [hcc]
    show publishTarget { { w.d with
        metaA := MetaCopy.intact m } with
        metaB := MetaCopy.intact m } ≠ 0
    rw [hviews.2.1]
    intro hcon
    cases hcon
  · intro t r ht
    have ht' : w.inflight = some (t, r) := ht
    rcases hf.inflightMatch.1 t r ht' with ⟨-, hp⟩ | ⟨-, hp⟩
    · rw [hnpA] at hp
      cases hp
    · rw [hnpB] at hp
      cases hp
  · intro _
    exact ⟨by show isPublishing (MetaCopy.intact m) = false; rfl,
      by show isPublishing (MetaCopy.intact m) = false; rfl⟩
  · intro old mm h
    have h' : MetaCopy.intact m
        = MetaCopy.publishing old mm := h
    cases h'
  · intro old mm h
    have h' : MetaCopy.intact m
        = MetaCopy.publishing old mm := h
    cases h'
  · intro old mm m₁ h h1
    have h' : MetaCopy.intact m
        = MetaCopy.publishing old mm := h
    cases h'
  · intro old mm m₁ h h1
    have h' : MetaCopy.intact m
        = MetaCopy.publishing old mm := h
    cases h'
  · exact hf.inflightEndOk
  · exact hf.truncRetained
  · exact hf.namedStartOk
  · exact hf.namedFrontier
  · exact hf.boundOk

/-- Preservation for `republishRung2`: both copies
are republished with the genesis-shaped meta naming
the last EndCheckpoint of the valid prefix. -/
theorem f8_step_republishRung2 {w w' : WState} (hf : F8 w)
    (hs : wnext w .republishRung2 = some w') : F8 w' := by
  by_cases hcond : ((intactMeta w.d.metaA).isNone
      && (intactMeta w.d.metaB).isNone
      && !isPublishing w.d.metaA
      && !isPublishing w.d.metaB) = true
  · have hnpA : isPublishing w.d.metaA = false := by
      cases h : isPublishing w.d.metaA with
      | false => rfl
      | true =>
        exfalso
        simp [h] at hcond
    have hnpB : isPublishing w.d.metaB = false := by
      cases h : isPublishing w.d.metaB with
      | false => rfl
      | true =>
        exfalso
        simp [h] at hcond
    have hw' : w' = { { w with
        d := { { w.d with metaA := MetaCopy.intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } with metaB := MetaCopy.intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } }
        with loadedFrom := some 0 } := by
      have h3 : wnext w .republishRung2 = some { { w with
          d := { { w.d with metaA := MetaCopy.intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } with metaB := MetaCopy.intact ⟨1, P2.lastEndIdx (P2.validPrefix w.d)⟩ } }
          with loadedFrom := some 0 } := by
        simp [wnext, hcond]
      rw [h3] at hs
      exact (Option.some.inj hs).symm
    subst hw'
    exact f8_republish_state hf _ hnpA hnpB
  · exfalso
    have hwn : wnext w .republishRung2 = none := by
      simp [wnext, hcond]
    rw [hwn] at hs
    cases hs

/-- **Preservation (headline).** Every extended step
preserves the F8 invariant. -/
theorem f8_step {w w' : WState} (hf : F8 w) {l : WLabel}
    (hs : wnext w l = some w') : F8 w' := by
  cases l with
  | lift l =>
    cases l with
    | appendRec r => exact f8_step_appendRec hf r hs
    | flushLog => exact f8_step_flushLog hf hs
    | rotateSeg => exact f8_step_rotateSeg hf hs
    | landWriteBack p => exact f8_step_landWriteBack hf p hs
    | writeBack p s =>
      exfalso
      have hwn : wnext w (.lift (.writeBack p s)) = none := by
        simp [wnext, liftable]
      rw [hwn] at hs
      cases hs
    | publishMeta m =>
      exfalso
      have hwn : wnext w (.lift (.publishMeta m)) = none := by
        simp [wnext, liftable]
      rw [hwn] at hs
      cases hs
    | endPublish =>
      exfalso
      have hwn : wnext w (.lift .endPublish) = none := by
        simp [wnext, liftable]
      rw [hwn] at hs
      cases hs
    | crash mr pr =>
      exfalso
      have hwn : wnext w (.lift (.crash mr pr)) = none := by
        simp [wnext, liftable]
      rw [hwn] at hs
      cases hs
  | writeBack p stamp => exact f8_step_writeBack hf p stamp hs
  | endCkpt bound => exact f8_step_endCkpt hf bound hs
  | publish m role => exact f8_step_publish hf m role hs
  | endPublish => exact f8_step_endPublish hf hs
  | crash mr pr => exact f8_step_crash hf mr pr hs
  | truncate => exact f8_step_truncate hf hs
  | openRung1 => exact f8_step_openRung1 hf hs
  | openRung2 => exact f8_step_openRung2 hf hs
  | republishRung2 => exact f8_step_republishRung2 hf hs

/-- **The F8 invariant holds of every reachable
state (headline).** Induction over the execution,
from `f8_initial` by `f8_step`. -/
theorem f8_of_execution : ∀ (ls : List WLabel) (w : WState),
    WExecution ls w → F8 w := by
  intro ls
  induction ls with
  | nil =>
    intro w hw
    have h : wrunFrom initialW [] = some w := hw
    simp only [wrunFrom] at h
    have hweq : w = initialW := (Option.some.inj h).symm
    subst hweq
    exact f8_initial
  | cons l ls ih =>
    intro w hw
    cases h1 : wnext initialW l with
    | none =>
      exfalso
      have hw' : wrunFrom initialW (l :: ls) = some w := hw
      have h : wrunFrom initialW (l :: ls) = none := by
        simp [wrunFrom, h1]
      rw [h] at hw'
      cases hw'
    | some w₁ =>
      have hw₁ : F8 w₁ := f8_step f8_initial h1
      have hw' : wrunFrom initialW (l :: ls) = some w := hw
      have hw2 : wrunFrom w₁ ls = some w := by
        have h : wrunFrom initialW (l :: ls)
            = wrunFrom w₁ ls := by
          simp [wrunFrom, h1]
        rw [h] at hw'
        exact hw'
      -- apply the generalized induction hypothesis:
      -- `ih` is stated from `initialW`, so re-prove by
      -- induction on the tail from `w₁` via a helper
      -- claim proved by a nested induction.
      have claim : ∀ (ls : List WLabel) (w₀ w : WState),
          F8 w₀ → wrunFrom w₀ ls = some w → F8 w := by
        intro ls
        induction ls with
        | nil =>
          intro w₀ w hf hw
          simp only [wrunFrom] at hw
          have hweq : w = w₀ := (Option.some.inj hw).symm
          subst hweq
          exact hf
        | cons l' ls' ih' =>
          intro w₀ w hf hw
          cases h2 : wnext w₀ l' with
          | none =>
            exfalso
            have h : wrunFrom w₀ (l' :: ls') = none := by
              simp [wrunFrom, h2]
            rw [h] at hw
            cases hw
          | some w₂ =>
            have hw₂ : F8 w₂ := f8_step hf h2
            have hw3 : wrunFrom w₂ ls' = some w := by
              have h : wrunFrom w₀ (l' :: ls')
                  = wrunFrom w₂ ls' := by
                simp [wrunFrom, h2]
              rw [h] at hw
              exact hw
            exact ih' w₂ w hw₂ hw3
      exact claim ls w₁ w hw₁ hw2


end DurableInv
