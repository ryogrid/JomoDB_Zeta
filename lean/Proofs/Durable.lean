/-
  Durable — the minimal writer/crash durable model for P2
  (PROOF-PLAN.md §4.1, TODO-PROOF.md S0.6).

  A pure state machine over the *durable* world, separate
  from `Proofs/Model.lean`'s runtime model (plan §4.1): the
  WAL segments and the flush frontier, the two meta copies,
  and the durable page states, with writer steps (append,
  flush, write-back, meta publish) and a `crash` step that
  discards volatile state and resolves every in-flight write.
  It is deliberately minimal — just enough to exhibit the two
  phenomena Stage 0 needs:

  - **End-durable**: an `EndCheckpoint` record that has been
    flushed into the durable segments survives any crash
    resolution; one that was only appended (still volatile)
    does not. Both directions are kernel-checked below.
  - **Publish-torn**: a meta publish in flight at the crash
    can resolve to `torn` — the target copy is invalid and
    selection falls back to the other copy, so a torn publish
    costs at most the update itself (design `03` §6.1).

  Style follows `Proofs/Model.lean`: finite association
  lists, `Bool`-valued side conditions, structural recursion
  only, and the step relation defined through a total step
  function (`dnext`), hence decidable and kernel-runnable.

  ## The torn-data-page decision (F-11) — TAKEN at S0.6

  **Decision: page write-back is modelled as landed-or-absent,
  never torn.** `PageDurable` below has no torn constructor:
  an in-flight write-back resolves at a crash to the new stamp
  (landed) or to the previous durable state (absent). This is
  a named **platform assumption**, carried here in
  `DurableStateOk`'s documentation and in TODO-PROOF's
  assumed list beside mutex/latch atomicity — a single 4 KiB
  `pwrite` is not architecturally atomic, so it is an
  assumption, not a fact (plan §4.1). The asymmetry is
  deliberate: meta copies *do* have a torn state (the A/B
  selection makes publish-torn survivable), and a torn log
  tail is absorbed as "not durable" (the torn records are
  simply absent from the durable segments; the byte-level
  refinement is S1.4's).

  Checked against `recovery.cpp`'s fetch-failure paths, the
  recommendation is not merely convenient — admitting torn
  data pages would make P2-det **false as stated** for the
  implementation as written:

  - `fetch_for_recovery` (src/recovery/recovery.cpp:253–262):
    its comment states that a checksum failure on fetch means
    "the on-disk page is torn and no PageImage has repaired
    it — the one unrecoverable page case of 03 section 3.2,
    reported as Corrupt", and that a PageImage installation
    is the only path that bypasses the checksum. The pool
    enforces it: a disk read failing `verify_page_checksum`
    yields `Error::Corrupt` (src/storage/buffer_pool.cpp:
    392–393), so fetch fails on a torn page.
  - `apply_forward` (recovery.cpp:299–320): only
    `PageImage`/`PageRewrite` records route to
    `install_page_image`, which falls back to `load_image`
    when the fetch fails (recovery.cpp:273–295). Every other
    record — the span `Update`/CLR records whose redo splices
    spans into the page's current image — goes through
    `fetch_for_recovery` and propagates its failure. There is
    **no rescue path for a span update against a torn page**:
    redo needs the page's before-image, and a torn page has
    none.
  - The undo anchors say the same (recovery.cpp:1135–1137):
    a page whose fetch fails "has no disk anchor and the
    rebuild must start from a PageImage (or fail)".
  - The design states the residual failure openly (design
    `03` §3.2 "Torn pages"; `04` §5): a torn page with no
    PageImage at or after its recLSN — possible only from the
    checkpoint's own write-back, since an FPI precedes the
    first post-checkpoint modification of a page — makes
    `open` fail with `Error::Corrupt`. The checkpoint
    protocol's ordering is designed to make that case
    unreachable in practice, but it is a stated failure, not
    a proved impossibility.

  So the FPI rescue is real but conditional, and the
  condition (an FPI at/after recLSN precedes every span
  record for the page) is a Stage 4 invariant, not something
  the minimal durable model can exhibit. At this level the
  checkpoint-write-back tear is excluded by the assumption
  above; Stage 4 (S4.1/S4.4) is where the FPI side of the
  argument is made. If a later probe exhibits a recovery
  failure inside the assumed region, the falsification
  protocol's alternative (admit torn pages, restrict the
  theorem) remains available.

  ## What is deliberately abstract here

  - **Records** carry only a kind and a page: no bytes, no
    LSN field (a record's LSN is its index in the flattened
    durable stream), no CRC. The byte-level ties are Stage
    1's (S1.3 codec, S1.4 segmented `validPrefix`).
  - **Meta validity** is the `intact`/`torn` distinction
    itself; the CRC/magic/version checks that decide it in
    the implementation are the S1.5 codec tie. A meta copy
    names a generation and (optionally) the flattened index
    of the EndCheckpoint it names — enough for S0.7's
    `lastCompletedCheckpoint` and S4.1's named ≤ actual form.
  - **Segments** are record lists, not byte streams; the
    torn tail and the scanner's five stop conditions are
    S1.4's refinement, absorbed here as above.
  - **Page content** is only its pageLSN stamp — the stamp
    is what the WAL rule and redo's pageLSN test read.
    Contents arrive at Stage 4 via the `spliceSpans` tie.
  - **Truncation** and the recovery passes themselves are
    not steps here: truncation is S4.2's extension of this
    model, `open`/`recover` are S0.7's stated functions.
-/

import Proofs.Model

namespace Durable

/-! ### The durable log -/

/-- The record kinds P2 distinguishes at this level. `update`
is a span Update/CLR (physiological: redo needs the page's
current image); `pageImage` is a PageImage/PageRewrite (FPI:
installs wholesale, bypassing the page checksum); the rest
are non-redoable bookkeeping, with `endCheckpoint` named
because End-durability is one of the exhibited phenomena. -/
inductive RecKind where
  | update
  | pageImage
  | commit
  | endCheckpoint
  | other
  deriving DecidableEq, Repr

/-- An abstract log record: its kind, and the page it touches
(meaningful for `update`/`pageImage`; `0` otherwise). Its LSN
is its index in the flattened durable stream — not a field. -/
structure LogRec where
  kind : RecKind
  page : Nat
  deriving DecidableEq, Repr

/-- Is this record an EndCheckpoint? -/
def isEndCheckpoint (r : LogRec) : Bool :=
  match r.kind with
  | .endCheckpoint => true
  | _ => false

/-! ### Meta copies -/

/-- The content of a valid meta copy (design `03` §6.2,
reduced to what P2 reads): the generation (selection is by
higher generation) and the flattened durable index of the
EndCheckpoint it names, if any. -/
structure Meta where
  gen : Nat
  ckpt : Option Nat
  deriving DecidableEq, Repr

/-- One meta copy's durable state. A copy being published at
the crash instant resolves to `torn` (CRC-detectable, ignored
by selection), to the new content (landed), or to its previous
content (the write never landed). `publishing` remembers the
previous content for the third resolution. Data pages have
no analogue of `torn` — see the decision in the header. -/
inductive MetaCopy where
  | absent
  | intact (m : Meta)
  | torn
  | publishing (old : MetaCopy) (new : Meta)
  deriving DecidableEq

/-- The valid content of a copy, if it has any. A copy mid-
publish contributes nothing: its previous content is strictly
older than the other copy's (the publish-target rule), so
selection never needs it. -/
def intactMeta : MetaCopy → Option Meta
  | .intact m => some m
  | _ => none

/-- Is a publish in flight on this copy? -/
def isPublishing : MetaCopy → Bool
  | .publishing _ _ => true
  | _ => false

/-! ### Pages -/

/-- A page's durable state: its pageLSN stamp once stable,
or an in-flight write-back remembering the previous durable
stamp (`none` = the page did not exist durably) and the
stamp being written. **No torn constructor** — the
landed-or-absent platform assumption of the header. -/
inductive PageDurable where
  | stable (stamp : Nat)
  | writing (old : Option Nat) (newStamp : Nat)
  deriving DecidableEq, Repr

/-- The stamp a page carries once its in-flight write-back
(if any) lands: what the WAL rule must bound. -/
def targetStamp : PageDurable → Nat
  | .stable n => n
  | .writing _ n => n

/-! ### State -/

/-- The durable state (plan §4.1). `segs` are the durable
WAL segments, oldest first, holding only records that have
been flushed; `pending` is the volatile appended tail, lost
at a crash. Steps after a crash model recovery's own writes
(the rung-2 meta rewrite, the recovery-end checkpoint) —
the state does not distinguish "running" from "crashed". -/
structure DurableState where
  segs : List (List LogRec)
  pending : List LogRec
  metaA : MetaCopy
  metaB : MetaCopy
  pages : List (Nat × PageDurable)
  deriving DecidableEq

/-- The empty durable state: no log, no meta, no pages. -/
def initialDurable : DurableState :=
  ⟨[], [], .absent, .absent, []⟩

/-- The durable records, oldest first: the flattened stream
whose indices are the model's LSNs. -/
def durableRecs (d : DurableState) : List LogRec :=
  d.segs.flatten

/-- The flush frontier: records with index `< flushedUpto d`
are durable. The WAL rule is stated against this. -/
def flushedUpto (d : DurableState) : Nat :=
  (durableRecs d).length

/-- An EndCheckpoint record is durable in `d`. -/
def endDurable (d : DurableState) : Bool :=
  (durableRecs d).any isEndCheckpoint

/-- Meta selection (design `03` §6.1): the intact copy with
the higher generation; a torn or mid-publish copy is
ignored, so a torn publish costs at most the update. -/
def selectedMeta (d : DurableState) : Option Meta :=
  match intactMeta d.metaA, intactMeta d.metaB with
  | some a, some b => if a.gen ≥ b.gen then some a else some b
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- The current generation: the selected copy's, or `0`. -/
def currentGen (d : DurableState) : Nat :=
  match selectedMeta d with
  | some m => m.gen
  | none => 0

/-- Which copy a publish targets (`0` = A, `1` = B): the one
*not* holding the current content — the selected copy is
never overwritten (design `03` §6.1). A when neither holds
any. -/
def publishTarget (d : DurableState) : Nat :=
  match intactMeta d.metaA, intactMeta d.metaB with
  | some a, some b => if a.gen ≥ b.gen then 1 else 0
  | some _, none => 1
  | none, some _ => 0
  | none, none => 0

/-- A page's durable state, if it has one. -/
def pageState (d : DurableState) (p : Nat) : Option PageDurable :=
  Model.alookup d.pages p

/-- Append records to the last segment (or a first segment). -/
def appendToLast : List (List LogRec) → List LogRec → List (List LogRec)
  | [], rs => [rs]
  | [s], rs => [s ++ rs]
  | s :: t, rs => s :: appendToLast t rs

/-! ### Crash resolutions -/

/-- How an in-flight meta publish resolves at a crash. -/
inductive MetaRes where
  | landed
  | torn
  | reverted
  deriving DecidableEq, Repr

/-- How an in-flight page write-back resolves at a crash:
landed, or absent (the previous durable state). **Never
torn** — the platform assumption of the header, enforced by
this type having no third constructor. -/
inductive PageRes where
  | landed
  | absent
  deriving DecidableEq, Repr

/-- Resolve one meta copy at a crash: only a copy mid-
publish changes. -/
def resolveMeta (res : MetaRes) (c : MetaCopy) : MetaCopy :=
  match c with
  | .publishing old new =>
    match res with
    | .landed => .intact new
    | .torn => .torn
    | .reverted => old
  | c => c

/-- Resolve one page entry at a crash: a stable page is
untouched; a writing page lands or reverts (and a first
write-back that does not land removes the page). Pages not
named in `res` default to `absent`. -/
def resolvePage (res : List (Nat × PageRes)) :
    Nat × PageDurable → Option (Nat × PageDurable)
  | (p, .writing old new) =>
    match Model.alookup res p with
    | some .landed => some (p, .stable new)
    | _ => match old with
      | some o => some (p, .stable o)
      | none => none
  | e => some e

/-- Resolve every page entry at a crash. -/
def resolvePages (res : List (Nat × PageRes))
    (ps : List (Nat × PageDurable)) : List (Nat × PageDurable) :=
  ps.filterMap (resolvePage res)

/-! ### Labels and the step function -/

/-- A labelled durable step: the writer's flush/write-back/
publish protocol, and the crash. The crash label carries
the resolutions of the in-flight writes — the model's one
source of nondeterminism, made explicit as data (as
`Model.Label.get` carries its observation). -/
inductive DLabel where
  /-- Append a record to the volatile tail. -/
  | appendRec (r : LogRec)
  /-- Flush: every pending record becomes durable. -/
  | flushLog
  /-- Close the current segment and open a new one (a
  segment boundary is a flush point: requires no pending). -/
  | rotateSeg
  /-- Begin writing page `p` back at stamp `stamp`. The WAL
  rule is the guard: the log must already be flushed past
  the stamp. -/
  | writeBack (p : Nat) (stamp : Nat)
  /-- An in-flight write-back completes without a crash. -/
  | landWriteBack (p : Nat)
  /-- Begin publishing meta `m` to the non-current copy
  (its generation must be the current one plus one). -/
  | publishMeta (m : Meta)
  /-- An in-flight publish completes without a crash. -/
  | endPublish
  /-- Crash: the volatile tail is lost; in-flight writes
  resolve as the label says. -/
  | crash (metaRes : MetaRes) (pageRes : List (Nat × PageRes))
  deriving DecidableEq

/-- The durable step function: the unique successor of a
labelled step from `d`, or `none` when not enabled. -/
def dnext (d : DurableState) : DLabel → Option DurableState
  | .appendRec r => some { d with pending := d.pending ++ [r] }
  | .flushLog =>
    if d.pending.isEmpty then some d
    else some { d with
      segs := appendToLast d.segs d.pending, pending := [] }
  | .rotateSeg =>
    if d.pending.isEmpty then some { d with segs := d.segs ++ [[]] }
    else none
  | .writeBack p stamp =>
    if stamp > flushedUpto d then none
    else match pageState d p with
      | some (.stable old) =>
        if old ≤ stamp then
          some { d with pages := Model.aset d.pages p (.writing (some old) stamp) }
        else none
      | some (.writing _ _) => none
      | none => some { d with pages := Model.aset d.pages p (.writing none stamp) }
  | .landWriteBack p =>
    match pageState d p with
    | some (.writing _ new) =>
      some { d with pages := Model.aset d.pages p (.stable new) }
    | _ => none
  | .publishMeta m =>
    if isPublishing d.metaA || isPublishing d.metaB then none
    else if m.gen ≠ currentGen d + 1 then none
    else if publishTarget d = 0 then
      some { d with metaA := .publishing d.metaA m }
    else
      some { d with metaB := .publishing d.metaB m }
  | .endPublish =>
    match d.metaA, d.metaB with
    | .publishing _ new, _ => some { d with metaA := .intact new }
    | _, .publishing _ new => some { d with metaB := .intact new }
    | _, _ => none
  | .crash metaRes pageRes =>
    some { d with
      pending := [],
      metaA := resolveMeta metaRes d.metaA,
      metaB := resolveMeta metaRes d.metaB,
      pages := resolvePages pageRes d.pages }

/-- The durable step relation, defined through `dnext`,
hence decidable (as `Model.Step`). -/
def DStep (d : DurableState) (l : DLabel) (d' : DurableState) : Prop :=
  dnext d l = some d'

instance (d : DurableState) (l : DLabel) (d' : DurableState) :
    Decidable (DStep d l d') :=
  inferInstanceAs (Decidable (dnext d l = some d'))

/-- Run a finite label sequence from `d`. -/
def drunFrom (d : DurableState) : List DLabel → Option DurableState
  | [] => some d
  | l :: ls => match dnext d l with
    | none => none
    | some d' => drunFrom d' ls

/-- A writer/crash execution: `ls` runs from the initial
durable state to `d`. -/
def DExecution (ls : List DLabel) (d : DurableState) : Prop :=
  drunFrom initialDurable ls = some d

instance (ls : List DLabel) (d : DurableState) :
    Decidable (DExecution ls d) :=
  inferInstanceAs (Decidable (drunFrom initialDurable ls = some d))

/-! ### `DurableStateOk` — the writer-side invariant

The conditions the writer maintains that recovery relies
on (plan §4.1: "a step invariant of the writer side, exactly
as the original port isolated `DurableStateOk`"). Stated
here; its preservation over all steps — extended with the
F8 invariant — is S4.1's proof.

- **WAL rule**: no page's (target) stamp exceeds the flush
  frontier — a page is written back only after the log is
  flushed past its pageLSN.
- **Publish discipline**: at most one publish is in flight
  (the publish step targets the non-current copy by
  construction).
- **Landed-or-absent (platform assumption)**: page
  write-back is never torn. This clause has no `Bool` content
  because the assumption is discharged by construction —
  `PageDurable` has no torn constructor and `PageRes` no
  torn resolution. It is recorded here, where the plan
  carries it, so the assumed list in TODO-PROOF §5.2 and
  this predicate name the same thing. -/
def durableOk (d : DurableState) : Bool :=
  !(isPublishing d.metaA && isPublishing d.metaB) &&
  d.pages.all (fun e => decide (targetStamp e.2 ≤ flushedUpto d))

/-- `DurableStateOk`: `d` satisfies the writer-side
invariant above, including the landed-or-absent platform
assumption recorded there. -/
def DurableStateOk (d : DurableState) : Prop :=
  durableOk d = true

/-! ### Smoke checks

The phenomena of the header, decided by the kernel (`rfl`)
against `drunFrom`. -/

/-- End-durable, positive: a flushed EndCheckpoint survives
a crash (here with the harshest meta resolution). -/
example : (drunFrom initialDurable
    [.appendRec ⟨.endCheckpoint, 0⟩, .flushLog,
     .crash .torn []]).map endDurable = some true := rfl

/-- End-durable, negative: an EndCheckpoint that was only
appended — never flushed — is lost at the crash. End-
durability is exactly flush-mediated. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.endCheckpoint, 0⟩,
     .crash .landed []]).map endDurable = some false := rfl

/-- Publish-torn: the second publish is in flight when the
crash tears it; selection still yields generation 1 — the
torn publish cost at most the update itself. -/
example : (drunFrom initialDurable
    [.publishMeta ⟨1, none⟩, .endPublish,
     .publishMeta ⟨2, some 0⟩, .crash .torn []]).map
      (fun d => (selectedMeta d).map Meta.gen)
    = some (some 1) := rfl

/-- The same publish, landed at the crash: generation 2 is
current. -/
example : (drunFrom initialDurable
    [.publishMeta ⟨1, none⟩, .endPublish,
     .publishMeta ⟨2, some 0⟩, .crash .landed []]).map
      (fun d => (selectedMeta d).map Meta.gen)
    = some (some 2) := rfl

/-- The same publish, reverted at the crash: generation 1
is current and the target copy is back to absent. -/
example : (drunFrom initialDurable
    [.publishMeta ⟨1, none⟩, .endPublish,
     .publishMeta ⟨2, some 0⟩, .crash .reverted []]).map
      (fun d => (selectedMeta d, d.metaB))
    = some (some ⟨1, none⟩, MetaCopy.absent) := rfl

/-- Write-back, absent resolution: a first write-back that
does not land leaves no durable page. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.update, 7⟩, .flushLog, .writeBack 7 1,
     .crash .landed []]).map (fun d => pageState d 7)
    = some none := rfl

/-- Write-back, landed resolution: the page is stable at
the new stamp. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.update, 7⟩, .flushLog, .writeBack 7 1,
     .crash .landed [(7, .landed)]]).map (fun d => pageState d 7)
    = some (some (.stable 1)) := rfl

/-- The WAL rule is a step guard: a write-back past the
flush frontier is disabled. -/
example : drunFrom initialDurable [.writeBack 7 1] = none := rfl

/-- `durableOk` holds along a mixed writer run. -/
example : (drunFrom initialDurable
    [.appendRec ⟨.update, 7⟩, .flushLog, .writeBack 7 1,
     .landWriteBack 7, .publishMeta ⟨1, none⟩,
     .endPublish]).map durableOk = some true := rfl

end Durable
