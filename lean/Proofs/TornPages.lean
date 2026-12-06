/-
# Torn pages and FPI coverage (Stage 6, S6.1)

This module re-opens the F-11 decision of `Proofs/Durable.lean`
(S0.6).  There, data-page write-back was modelled as
**landed-or-absent**: `PageDurable` has no torn constructor and
`PageRes` no torn resolution, because a single 4 KiB `pwrite`
is not architecturally atomic and the assumption is therefore
a platform assumption, not a fact.  Stage 6 admits torn data
pages.  This module is purely additive, in the style of
`Proofs/SnapshotModel.lean`: a new layer over the S4.1 writer
model (`DurableInv.WState` / `wnext` / `F8`) that

1. tracks a set of **torn pages** — pages whose durable image
   is unusable (checksum-detectable garbage; content becomes
   readable again only when a later write-back lands a whole
   in-memory image, or — at the recovery level, S6.2's concern
   — when redo installs a PageImage wholesale);
2. enforces the design's **FPI discipline** as a writer-side
   guard (design `03` §3.1): within each checkpoint epoch —
   the interval since the last *completed* checkpoint's
   EndCheckpoint — the first record touching a page must be a
   PageImage (the FPI, trigger 1), so a span (Update/CLR)
   record for a page is appended only after an FPI for that
   page appears earlier in the epoch.  Trigger 2 (first
   publication of a new page is its PageImage) is the same
   guard at epoch 0 / first touch.  The implementation's
   trigger test is `page_lsn(P) < last_ckpt_end_lsn`
   (`Tx.appendFpi` in the port); the guard here is the
   discipline itself, stated over the append history;
3. defines the **analysis-rebuilt recLSN** exactly as design
   `04` §4 builds it at recovery: seed = the DPT snapshot
   carried by the last completed checkpoint's EndCheckpoint
   (the runtime buffer-pool DPT — design `04` §3.3, first
   dirtying record since the last write-back, entry removed
   by a write-back — copied just after BeginCheckpoint, `03`
   §4.1 step 2), then a scan from that checkpoint's Begin
   LSN `B` that adds an entry `(page, LSN)` at the first
   touching record for a page not already present
   (add-if-absent; an FPI adds the entry with `recLSN` = the
   FPI's own LSN, `04` §4.2's table).  Analysis cannot
   observe flushes or write-backs, so a rebuilt entry is
   never advanced or removed by them.  In this module:
   `snapDpt`/`snapBegin` are the snapshot ghost recorded at
   `beginCkpt` and published at `endCkpt`; `anaDpt` is the
   seeded scan over the retained log; `anaRecLsn` is the
   rebuilt recLSN.  **This** is the recLSN the coverage
   invariant below is about — not the live frame recLSN.

## The commissioned invariant is FALSE — two pinned shapes

The commission (TODO-PROOF S6.1 item 3) asked for: *for every
page `p`, in the retained log from `recLSN(p)`, either an FPI
for `p` occurs before the first span record for `p`, or `p`'s
durable image is intact*, with the truncation-retention
clause `bound ≤ recLSN(p) ≤ FPI position`.  Since the record
at `recLSN(p)` is itself a touching record for `p`, the
coverage clause is equivalent to: **the record at the
rebuilt `recLSN(p)` is an FPI**.  That statement is false in
this model, under the full invariant (`TInv`: F8, the FPI
discipline, and every ghost tie), in two shapes, both pinned
below by kernel-checked executions (`alphaFinal`,
`gammaFinal`):

* **(α) The snapshot carries a span.**  A page is modified in
  an epoch (FPI, then spans), written back, and re-dirtied
  *by a span* in the same epoch — no new FPI, because its
  stamp is already past the last completed End (trigger 1
  does not fire).  The frame recLSN becomes that span.  The
  page is still dirty at the next Begin, so the step-2
  snapshot seeds the rebuilt DPT with `(p, span)`.  A later
  FPI (after that checkpoint completes, the stamp test fires
  again) sits *after* the seeded recLSN and cannot help:
  redo reaches the span at `recLSN` first, fetches the torn
  page, and fails.  FPIs exist before and after `recLSN`;
  neither precedes the first span at/after `recLSN`.

* **(γ) The scan creates the entry at a span — and
  truncation deletes the FPI.**  (The coordinator's shape,
  from design `03` §3.1/§3.2, `04` §4/§5.)  Page `P` is
  modified after completed checkpoint `C0` (FPI at `x`, then
  updates) and written back clean *before* `C1` begins, so
  `C1`'s step-2 snapshot does **not** contain `P`.  `P` is
  re-modified at `y`, `B < y`, with no new FPI — trigger 1
  compares against `C0`'s End, and `P` was already modified
  after it.  Analysis seeds nothing for `P` and its scan
  from `B` creates the entry at `y` — an Update.  `C1`
  completes; the truncation bound, computed from the
  snapshot (`03` §5.1), can exceed `x`, unlinking the
  segment that holds the only FPI.  `P`, still dirty from
  `y`, is later written back (victim eviction, or `C2`'s
  step-3 flush) and that write-back tears at a crash:
  rebuilt `recLSN(P) = y`, the record at `y` is an Update,
  and no FPI at/after `y` exists in the retained log.
  Open fails with `Error::Corrupt`.

  On the coordinator's question (a): **nothing in the
  protocol excludes step 5 of that interleaving.**  The
  snapshot is taken at step 2, just after Begin (`03`
  §4.1), and the EndCheckpoint carries *that* snapshot and
  a redo point derived from it (§4.2: minimum recLSN over
  the DPT snapshot); neither is re-derived at completion.
  The truncation bound's three terms (§5.1) are the
  snapshot's redo start, the snapshot ATT's first LSNs, and
  `B` — no term references pages absent from the snapshot
  but modified in `(B, E)`, and with an empty snapshot DPT
  the bound can be as large as `B > x`.  §5.1's remark that
  "a page dirty *across* the checkpoint is redone from its
  recLSN, which may precede `B`" covers pages *in* the
  snapshot; the (γ) page is not in it.

  Consequently (γ) also falsifies the design's stated
  confinement (`03` §3.2): "a torn page with no PageImage
  at or after its recLSN was not modified since the last
  completed checkpoint, so its tear can only have come from
  the checkpoint's own write-back".  In (γ), after `C1`
  completes, `P` has no PageImage at/after its rebuilt
  recLSN, yet its tear comes from a *later* write-back of a
  page dirtied at `y` during `C1`'s own window — a page
  `C1` never wrote back (it is not in `C1`'s snapshot, so
  step 3 never flushed it).  The guarantee sentence's
  reasoning — "trigger 1 precedes the first such
  modification, and that modification is what put the page
  in the DPT" — conflates two different firsts: the first
  modification after the last completed End (trigger 1's,
  at `x`) and the first touch at/after `B` that creates the
  rebuilt DPT entry (at `y`).  When a page is modified in
  `(E_prev, B)`, clean at `B`, and re-modified in `(B, E)`,
  the two differ, and the guarantee fails.  Note the plain
  "flushed mid-epoch then re-modified" case is *not*
  exposed by itself: if the FPI is at/after `B`, or the
  page is in the snapshot, the rebuilt recLSN lands on the
  FPI.  Exposure needs the conjunction above.

  A modelling note for Stage 4's boundary: S4.3's snapshot
  discharge (`SnapshotModel`) publishes the *fold* DPT
  (first touch in the whole stream, never reset by
  write-backs).  Under a fold snapshot the (γ) page would
  be seeded with `recLSN = x` (the FPI) and covered.  The
  design and the port snapshot the *runtime* DPT (`04`
  §3.3; `BufferPool.snapshotDirtyPages`).  For intact-page
  redo the difference is immaterial (an older recLSN is
  conservative); for torn pages it is exactly the gap
  above.  This module follows the design/port.

## What IS proved

* **The discipline holds** (`spanOk`, in `TInv`): every
  span record in the append history is preceded, in its
  own epoch, by an FPI for the same page.  Hence the
  **epoch first touch** (`epoch_first_touch`): the first
  touching record for a page in each epoch is an FPI.
* **Retention** (`anaRecLsn_retained`): every bound the
  protocol has named satisfies `bound ≤ anaRecLsn(p)`, and
  `anaRecLsn(p)` is a retained position — truncation never
  removes the record at the rebuilt recLSN.  (The
  `endCkpt` guard enforces the redo-start and `B` terms of
  `Truncation.CkptBound` at the snapshot; the ATT term is
  undo territory, S4.2.  Retention of positions at/above
  the bound then follows `DurableInv`'s `boundOk`.)
* **Coverage in the FPI case** (`coverage_of_fpi_at_recLsn`):
  if the record at the rebuilt `recLSN(p)` is an FPI, the
  page is covered — that FPI precedes the first span
  at/after `recLSN(p)`, and by retention it is still in
  the retained log.  This is the commissioned invariant
  restricted to the case its own proof obligation turns
  on, and it is the strongest form the design supports.
* **Shape of the uncovered case** (`span_shape`): if the
  record at `recLSN(p)` is a span, then an FPI for `p`
  exists earlier in the same epoch — the FPI is never
  missing; it *predates* the rebuilt recLSN.  The residue
  is exactly shapes (α) and (γ): the entry was created by
  a span because the epoch's FPI fell on the other side of
  a write-back (α: snapshot seed) or of the checkpoint's
  Begin (γ: scan creation).

Whether a torn page can fail to appear in the rebuilt DPT
at all (`anaRecLsn p = none`, where `covered` is vacuous)
is S6.2's question, not settled here.

No existing file is modified by this module's definitions;
registration is the import in `Proofs.lean` and the audit
lines in `Proofs/AxiomAudit.lean`.
-/

import Proofs.DurableInv
import Proofs.Truncation

namespace TornPages

open Model Durable DurableInv

/-! ### Record predicates -/

/-- A record touches page `p`: a span Update/CLR or a
PageImage.  Mirrors the DPT fold's touching set in design
`04` §4.2. -/
def Touches (r : LogRec) (p : Nat) : Prop :=
  (r.kind = .update ∨ r.kind = .pageImage) ∧ r.page = p

/-- A record is an FPI for `p`: a PageImage of `p`. -/
def IsFpi (r : LogRec) (p : Nat) : Prop :=
  r.kind = .pageImage ∧ r.page = p

/-- Boolean form of `Touches`, for the computable folds. -/
def touchesB (r : LogRec) (p : Nat) : Bool :=
  decide ((r.kind = .update ∨ r.kind = .pageImage) ∧ r.page = p)

/-- Boolean form of `IsFpi`. -/
def isFpiB (r : LogRec) (p : Nat) : Bool :=
  decide (r.kind = .pageImage ∧ r.page = p)

theorem touchesB_true {r : LogRec} {p : Nat} :
    touchesB r p = true ↔ Touches r p := by
  simp [touchesB, Touches]

theorem isFpiB_true {r : LogRec} {p : Nat} :
    isFpiB r p = true ↔ IsFpi r p := by
  simp [isFpiB, IsFpi]

/-! ### The extended state -/

/-- The torn-page layer over `WState`: the S4.1 writer
state; the truncated-away prefix of the append history
(the full history is `hist`, below); the torn pages; the
ghost runtime frame DPT (page → recLSN, reset when a
write-back lands — design `04` §3.3); the stream position
of each page's last landed write-back; the pages that
have an FPI in the current epoch (the discipline's
memory); the in-progress checkpoint's snapshot ghost
(Begin LSN and the frame DPT copied just after Begin,
`03` §4.1 step 2); the last completed checkpoint's
published snapshot (what analysis seeds from), its Begin
LSN, its End position, and its truncation bound. -/
structure TState where
  w : WState
  gone : List LogRec
  torn : List Nat
  frame : List (Nat × Nat)
  landed : List (Nat × Nat)
  fpi : List Nat
  pendingSnap : Option (Nat × List (Nat × Nat))
  snapDpt : List (Nat × Nat)
  snapBegin : Nat
  lastEnd : Option Nat
  lastBound : Nat
  deriving DecidableEq

instance : Inhabited TState :=
  ⟨{ w := initialW, gone := [], torn := [], frame := [], landed := [],
     fpi := [], pendingSnap := none, snapDpt := [], snapBegin := 0,
     lastEnd := none, lastBound := 0 }⟩

/-- The created database in the extended model. -/
def initialT : TState :=
  { w := initialW, gone := [], torn := [], frame := [], landed := [],
    fpi := [], pendingSnap := none, snapDpt := [], snapBegin := 0,
    lastEnd := none, lastBound := 0 }

/-- The full append history: truncated-away prefix, then
the durable records, then the volatile tail.  A record's
index in `hist` is its global LSN; the retained log is
the window `[w.deleted, w.deleted + (durableRecs w.d).length)`. -/
def hist (tw : TState) : List LogRec :=
  tw.gone ++ durableRecs tw.w.d ++ tw.w.d.pending

/-- The total stream length: the next record's global LSN. -/
def streamLen (tw : TState) : Nat := (hist tw).length

/-- The current epoch's start: just after the last
completed checkpoint's End (0 before any checkpoint). -/
def epochStart (tw : TState) : Nat :=
  match tw.lastEnd with
  | some e => e + 1
  | none => 0

/-- Every truncation bound currently in force: the last
executed truncation's bound and the durable meta's named
bound. -/
def bounds (tw : TState) : List Nat :=
  tw.w.truncBound.toList ++ (tw.w.named.map Prod.fst).toList

/-! ### Crash helpers -/

/-- Does page `p`'s in-flight write-back resolve *landed*
under `pageRes'`? -/
def landedResB (tw : TState) (pageRes' : List (Nat × PageRes))
    (p : Nat) : Bool :=
  match pageState tw.w.d p with
  | some (.writing _ _) =>
    decide (Model.alookup pageRes' p = some PageRes.landed)
  | _ => false

/-- The torn set after a crash: the pages the label tears,
plus previously torn pages that still exist afterwards
and whose in-flight write-back did not land a whole
image over the tear. -/
def crashTorn (tw : TState) (w' : WState)
    (pageRes' : List (Nat × PageRes)) (tear : List Nat) : List Nat :=
  tear ++ tw.torn.filter (fun p =>
    !(tear.contains p) && (pageState w'.d p).isSome
      && !landedResB tw pageRes' p)

/-- One fold step of `crashLanded`. -/
def crashLandStep (pageRes' : List (Nat × PageRes)) (n : Nat)
    (acc : List (Nat × Nat)) (e : Nat × PageDurable) :
    List (Nat × Nat) :=
  match e.2 with
  | .writing _ _ =>
    if decide (Model.alookup pageRes' e.1 = some PageRes.landed)
    then Model.aset acc e.1 n else acc
  | .stable _ => acc

/-- The `landed` ghost after a crash: every in-flight
write-back that resolved landed records the post-crash
stream length as its page's last landing position. -/
def crashLanded (tw : TState) (pageRes' : List (Nat × PageRes))
    (n : Nat) : List (Nat × Nat) :=
  tw.w.d.pages.foldl (crashLandStep pageRes' n) tw.landed

/-- Scan for an FPI for `p` at positions `≥ start`,
carrying the index. -/
def fpiScan : List LogRec → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | r :: rs, start, p, i =>
    (decide (start ≤ i) && isFpiB r p) || fpiScan rs start p (i + 1)

/-- Is there an FPI for `p` in `hs` at a position
`≥ start`?  Used at a crash to recompute the epoch memory
over the surviving (durable) history. -/
def hasFpiFrom (hs : List LogRec) (start p : Nat) : Bool :=
  fpiScan hs start p 0

/-! ### Labels and the step function -/

/-- A labelled step of the torn-page model.  Most labels
carry the corresponding `WLabel`; `beginCkpt` is
ghost-only at the `WState` level except for the
BeginCheckpoint record itself (an `other` record in the
S0.6 vocabulary — the abstract stream has no Begin kind;
its position is what `snapBegin` records).  `crash`
additionally carries the set of in-flight write-backs
that resolve **torn** — the resolution F-11 excluded. -/
inductive TLabel where
  | append (r : LogRec)
  | flushLog
  | rotateSeg
  | writeBack (p : Nat) (stamp : Nat)
  | landWriteBack (p : Nat)
  | beginCkpt
  | endCkpt (bound : Nat)
  | publish (m : Meta) (role : Option (Nat × Nat))
  | endPublish
  | crash (metaRes : MetaRes) (pageRes : List (Nat × PageRes))
      (tear : List Nat)
  | truncate
  | openRung1
  | openRung2
  | republishRung2
  deriving DecidableEq

/-- The extended step function.  The FPI discipline is
the guard on `append`: no record forges an EndCheckpoint,
and a span record for `p` is enabled only when `p`
already has an FPI in the current epoch.  The `endCkpt`
guard carries the truncation bound's redo-start and `B`
terms (`03` §5.1) at the snapshot: the bound does not
exceed `B`, nor any snapshot recLSN.  The `publish`
guard ties a licensing publish to the last completed
checkpoint (`03` §4.1 step 5 publishes "last completed
checkpoint = E", with that checkpoint's bound), and a
publish may not start mid-checkpoint. -/
def tnext (tw : TState) : TLabel → Option TState
  | .append r =>
    if decide (r.kind = .endCheckpoint) then none
    else if decide (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi)) then none
    else match wnext tw.w (.lift (.appendRec r)) with
      | some w' => some
        { { { tw with w := w' } with
          frame := if touchesB r r.page
              && (Model.alookup tw.frame r.page).isNone
            then Model.aset tw.frame r.page (streamLen tw)
            else tw.frame } with
          fpi := if decide (r.kind = .pageImage ∧ ¬ (r.page ∈ tw.fpi))
            then r.page :: tw.fpi else tw.fpi }
      | none => none
  | .flushLog =>
    match wnext tw.w (.lift .flushLog) with
    | some w' => some { tw with w := w' }
    | none => none
  | .rotateSeg =>
    match wnext tw.w (.lift .rotateSeg) with
    | some w' => some { tw with w := w' }
    | none => none
  | .writeBack p stamp =>
    match wnext tw.w (.writeBack p stamp) with
    | some w' => some { tw with w := w' }
    | none => none
  | .landWriteBack p =>
    match wnext tw.w (.lift (.landWriteBack p)) with
    | some w' => some
      { { { { tw with w := w' } with
          frame := tw.frame.filter (fun e => decide (e.1 ≠ p)) } with
        landed := Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length) } with
        torn := tw.torn.filter (fun q => decide (q ≠ p)) }
    | none => none
  | .beginCkpt =>
    if decide (tw.pendingSnap = none ∧ tw.w.inflight = none) then
      match wnext tw.w (.lift (.appendRec ⟨.other, 0⟩)) with
      | some w' => some
        { { tw with w := w' } with
          pendingSnap := some (streamLen tw, tw.frame) }
      | none => none
    else none
  | .endCkpt bound =>
    match tw.pendingSnap with
    | some (B, d) =>
      if decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2) then
        match wnext tw.w (.endCkpt bound) with
        | some w' => some
          { { { { { { { tw with w := w' } with snapDpt := d } with
              snapBegin := B } with
            lastEnd := some (streamLen tw) } with
          lastBound := bound } with
          pendingSnap := none } with
          fpi := [] }
        | none => none
      else none
    | none => none
  | .publish m role =>
    if decide (tw.pendingSnap = none) then
      match role with
      | some (T, E) =>
        if decide (T = tw.lastBound ∧ tw.lastEnd = some E) then
          match wnext tw.w (.publish m role) with
          | some w' => some { tw with w := w' }
          | none => none
        else none
      | none =>
        match wnext tw.w (.publish m role) with
        | some w' => some { tw with w := w' }
        | none => none
    else none
  | .endPublish =>
    match wnext tw.w .endPublish with
    | some w' => some { tw with w := w' }
    | none => none
  | .crash metaRes pageRes tear =>
    if tear.all (fun p =>
        match pageState tw.w.d p with
        | some (.writing _ _) => true
        | _ => false) then
      let pageRes' :=
        tear.map (fun p => (p, PageRes.landed)) ++ pageRes
      match wnext tw.w (.crash metaRes pageRes') with
      | some w' => some
        { { { { { { tw with w := w' } with frame := [] } with
            pendingSnap := none } with
          torn := crashTorn tw w' pageRes' tear } with
        landed := crashLanded tw pageRes'
          (tw.gone.length + (durableRecs w'.d).length) } with
        fpi := tw.fpi.filter (fun p =>
          hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) }
      | none => none
    else none
  | .truncate =>
    match wnext tw.w .truncate with
    | some w' => some
      { { tw with w := w' } with
        gone := tw.gone
          ++ (durableRecs tw.w.d).take
            ((durableRecs tw.w.d).length - (durableRecs w'.d).length) }
    | none => none
  | .openRung1 =>
    match wnext tw.w .openRung1 with
    | some w' => some { tw with w := w' }
    | none => none
  | .openRung2 =>
    match wnext tw.w .openRung2 with
    | some w' => some { tw with w := w' }
    | none => none
  | .republishRung2 =>
    match wnext tw.w .republishRung2 with
    | some w' => some { tw with w := w' }
    | none => none

/-- Run a finite label sequence. -/
def runT : List TLabel → TState → Option TState
  | [], tw => some tw
  | l :: ls, tw =>
    match tnext tw l with
    | some tw' => runT ls tw'
    | none => none

/-- Reachability in the extended model. -/
def TReachable (tw : TState) : Prop :=
  ∃ ls, runT ls initialT = some tw

/-! ### The analysis-rebuilt DPT and coverage -/

/-- The seeded analysis scan (`04` §4.2): fold the
retained records, adding `(page, global LSN)` at the
first touching record for a page not already present.
`acc` starts as the checkpoint snapshot, `start` is the
checkpoint's Begin LSN, and the position counter starts
at the global offset `deleted`. -/
def scanDpt (acc : List (Nat × Nat)) (start g : Nat) :
    List LogRec → List (Nat × Nat)
  | [] => acc
  | r :: rs =>
    scanDpt (if touchesB r r.page
        && (Model.alookup acc r.page).isNone && decide (start ≤ g)
      then acc ++ [(r.page, g)] else acc) start (g + 1) rs

/-- The DPT analysis rebuilds at recovery: the last
completed checkpoint's snapshot, scanned forward from
its Begin LSN over the retained log. -/
def anaDpt (tw : TState) : List (Nat × Nat) :=
  scanDpt tw.snapDpt tw.snapBegin tw.w.deleted (durableRecs tw.w.d)

/-- The analysis-rebuilt recLSN of page `p`. -/
def anaRecLsn (tw : TState) (p : Nat) : Option Nat :=
  Model.alookup (anaDpt tw) p

/-- The first touching record for `p` at a global
position `≥ q` in the retained log (positions counted
from `g`). -/
def firstTouchFrom (p q : Nat) : List LogRec → Nat → Option (Nat × LogRec)
  | [], _ => none
  | r :: rs, g =>
    if decide (q ≤ g) && touchesB r p then some (g, r)
    else firstTouchFrom p q rs (g + 1)

/-- Coverage, in the commissioned form: redo, reaching
page `p` at its rebuilt recLSN, first meets a PageImage
(so a torn `p` is repaired wholesale before any span is
applied).  Vacuously true when analysis has no entry for
`p` — whether that case can arise for a torn page is
S6.2's question. -/
def covered (tw : TState) (p : Nat) : Bool :=
  match anaRecLsn tw p with
  | none => true
  | some q =>
    match firstTouchFrom p q (durableRecs tw.w.d) tw.w.deleted with
    | some (_, r) => decide (r.kind = .pageImage)
    | none => false

/-! ### The pinned counterexamples

Both executions are discipline-respecting (every step is
enabled in `tnext`, so the FPI guard held throughout) and
end in a crash that tears page 7's in-flight write-back.
All facts are checked by kernel computation (`decide`). -/

/-- Shape (γ): the scan creates the DPT entry at a span,
and truncation deletes the FPI.  Positions: Begin `0`,
End `1` (checkpoint `C0` completes; bound `0`); FPI for
page 7 at `2`, Update at `3`; flush, rotate; write-back
at stamp `3` lands (page 7 clean); Begin at `4` — the
snapshot is empty, page 7 is not in it; Update at `5`
(no FPI: page 7 was already modified after `C0`'s End);
End at `6` (`C1` completes, bound `4`); publish naming
`(4, 6)` lands; truncate (bound `4` unlinks the first
segment, which holds the FPI at `2`); write-back at
stamp `5`; crash tears page 7. -/
def gammaLabels : List TLabel :=
  [ .beginCkpt,
    .endCkpt 0,
    .append ⟨.pageImage, 7⟩,
    .append ⟨.update, 7⟩,
    .flushLog,
    .rotateSeg,
    .writeBack 7 3,
    .landWriteBack 7,
    .beginCkpt,
    .append ⟨.update, 7⟩,
    .endCkpt 4,
    .publish ⟨1, some 6⟩ (some (4, 6)),
    .endPublish,
    .truncate,
    .writeBack 7 5,
    .crash .landed [] [7] ]

/-- The final state of the (γ) execution. -/
def gammaFinal : TState := (runT gammaLabels initialT).getD initialT

theorem gamma_run : runT gammaLabels initialT = some gammaFinal := by
  decide

theorem gamma_reachable : TReachable gammaFinal :=
  ⟨gammaLabels, gamma_run⟩

/-- The rebuilt recLSN of page 7 is `5` — the Update at
`y`, created by the scan from `B = 4` (the snapshot was
empty). -/
theorem gamma_recLsn : anaRecLsn gammaFinal 7 = some 5 := by
  decide

/-- Page 7 is torn and not covered: redo meets the
Update at its recLSN first. -/
theorem gamma_torn_uncovered :
    7 ∈ gammaFinal.torn ∧ covered gammaFinal 7 = false := by
  decide

/-- The FPI at position `2` is gone from the retained
log: the truncation bound `4` exceeded it and its
segment was unlinked.  It survives only in the history. -/
theorem gamma_fpi_truncated :
    DurableInv.recAt gammaFinal.w 2 = none
    ∧ (hist gammaFinal)[2]? = some ⟨.pageImage, 7⟩
    ∧ gammaFinal.w.truncBound = some 4 := by
  decide

/-- Shape (α): the snapshot carries a span.  Positions:
Begin `0`, End `1` (`C0` completes); FPI at `2`, Update
at `3`; write-back lands; Update at `4` (no FPI — same
epoch, stamp already past `C0`'s End) makes the frame
recLSN `4`, a span; Begin at `5` — the snapshot seeds
`(7, 4)`; End at `6` (`C1` completes, bound `4`); FPI
at `7` (the stamp test fires again after `C1`), Update
at `8`; write-back at stamp `8`; crash tears page 7.
The rebuilt recLSN is the seeded `4`, a span; the FPI
at `7` is at/after it but comes after the span, so it
cannot repair the page. -/
def alphaLabels : List TLabel :=
  [ .beginCkpt,
    .endCkpt 0,
    .append ⟨.pageImage, 7⟩,
    .append ⟨.update, 7⟩,
    .flushLog,
    .writeBack 7 3,
    .landWriteBack 7,
    .append ⟨.update, 7⟩,
    .beginCkpt,
    .endCkpt 4,
    .append ⟨.pageImage, 7⟩,
    .append ⟨.update, 7⟩,
    .flushLog,
    .writeBack 7 8,
    .crash .landed [] [7] ]

/-- The final state of the (α) execution. -/
def alphaFinal : TState := (runT alphaLabels initialT).getD initialT

theorem alpha_run : runT alphaLabels initialT = some alphaFinal := by
  decide

theorem alpha_reachable : TReachable alphaFinal :=
  ⟨alphaLabels, alpha_run⟩

/-- The rebuilt recLSN of page 7 is the seeded `4`, and
the record there is the Update itself. -/
theorem alpha_recLsn :
    anaRecLsn alphaFinal 7 = some 4
    ∧ DurableInv.recAt alphaFinal.w 4 = some ⟨.update, 7⟩ := by
  decide

/-- Page 7 is torn and not covered, although an FPI for
it exists at position `7`, at/after its recLSN — after
the span at the recLSN, hence useless to redo. -/
theorem alpha_torn_uncovered :
    7 ∈ alphaFinal.torn ∧ covered alphaFinal 7 = false
    ∧ DurableInv.recAt alphaFinal.w 7 = some ⟨.pageImage, 7⟩ := by
  decide

/-! ### Index helpers -/

theorem index_lt_of_getElem?_some {α : Type} {l : List α} {i : Nat}
    {a : α} (h : l[i]? = some a) : i < l.length := by
  by_cases hc : i < l.length
  · exact hc
  · have hle : l.length ≤ i := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at h
    cases h

theorem getElem?_append_of_lt {α : Type} (hs : List α) (r : α)
    {g : Nat} (hg : g < hs.length) :
    (hs ++ [r])[g]? = hs[g]? := by
  rw [List.getElem?_append]
  simp [hg]

theorem getElem?_append_last {α : Type} (hs : List α) (r : α) :
    (hs ++ [r])[hs.length]? = some r := by
  rw [List.getElem?_append]
  simp

theorem getElem?_take_of_lt {α : Type} (hs : List α) {n g : Nat}
    (hg : g < n) : (hs.take n)[g]? = hs[g]? := by
  rw [List.getElem?_take]
  simp [hg]

/-! ### The invariant

`TInv` bundles F8 with the ghost ties the coverage
argument needs.  Reading of the components:

* `goneLen`: the ghost prefix is exactly the deleted
  prefix, so `hist` indices are global LSNs.
* `lastEndOk`: `lastEnd` is the last EndCheckpoint in
  the history (so `epochStart` is the current epoch).
* `snapBeginLeEnd`, `noEndAfterBegin`: the last
  completed checkpoint's Begin precedes its End, and no
  other End sits at/after that Begin — Begin/End
  positions of different checkpoints never interleave.
* `pendOk`: the in-progress snapshot was the frame at
  its Begin, with the frame's facts.
* `inflightPend`, `inflightOk`: a publish in flight
  belongs to the last completed checkpoint, whose bound
  it names.
* `lastBoundBegin`: the last completed checkpoint's
  bound does not exceed its Begin.
* `fpiOk`: the epoch memory is honest — every page in
  `fpi` has an FPI in the current epoch.
* `spanOk`: **the discipline's stream form** — every
  span in the history is preceded, in its own epoch, by
  an FPI for the same page (no EndCheckpoint between
  the FPI and the span).
* `frameOk`: frame entries point at touching records,
  dominate every bound in force, and sit at/after the
  page's last landed write-back.
* `frameBound`, `snapBound`: frame and snapshot entries
  dominate the last completed checkpoint's bound (so a
  publish landing that bound is safe for them).
* `snapOk`: snapshot entries point at touching records,
  dominate every bound in force, and are retained.
* `snapDurable`: snapshot entries are durable
  positions (below the durable frontier).
* `boundsBegin`: every bound in force is at most the
  last completed checkpoint's Begin.
* `namedOk`: the named bound's EndCheckpoint is in the
  history and retained.
* `tornOk`: torn pages exist in the page table.
* `landedOk`: landing positions are stream positions.
-/
structure TInv (tw : TState) : Prop where
  f8 : F8 tw.w
  goneLen : tw.gone.length = tw.w.deleted
  lastEndOk :
    (∀ e, tw.lastEnd = some e →
      ∃ (r : LogRec), (hist tw)[e]? = some r ∧ r.kind = .endCheckpoint)
    ∧ (∀ (i : Nat) (r : LogRec), (hist tw)[i]? = some r →
      r.kind = .endCheckpoint →
      ∃ e, tw.lastEnd = some e ∧ i ≤ e)
  snapBeginLeEnd :
    (tw.lastEnd = none → tw.snapBegin = 0)
    ∧ (∀ e, tw.lastEnd = some e → tw.snapBegin ≤ e)
  noEndAfterBegin :
    ∀ (i : Nat) (r : LogRec), (hist tw)[i]? = some r →
      r.kind = .endCheckpoint →
      tw.snapBegin ≤ i → tw.lastEnd = some i
  pendOk :
    ∀ B d, tw.pendingSnap = some (B, d) →
      (∀ e, tw.lastEnd = some e → e < B)
      ∧ tw.snapBegin ≤ B ∧ B ≤ streamLen tw
      ∧ (∀ en ∈ d, ∃ (r : LogRec), (hist tw)[en.2]? = some r
          ∧ Touches r en.1)
      ∧ (∀ en ∈ d, ∀ T ∈ bounds tw, T ≤ en.2)
      ∧ (∀ en ∈ d, tw.w.deleted ≤ en.2)
      ∧ (∀ en ∈ d, tw.lastBound ≤ en.2)
  inflightPend : tw.w.inflight ≠ none → tw.pendingSnap = none
  inflightOk :
    ∀ t T E, tw.w.inflight = some (t, some (T, E)) →
      T = tw.lastBound ∧ tw.lastEnd = some E ∧ T ≤ tw.snapBegin
  lastBoundBegin : tw.lastBound ≤ tw.snapBegin
  fpiOk :
    ∀ p ∈ tw.fpi, ∃ (g : Nat) (r : LogRec),
      (hist tw)[g]? = some r ∧ IsFpi r p
      ∧ epochStart tw ≤ g
  spanOk :
    ∀ (g : Nat) (r : LogRec), (hist tw)[g]? = some r →
      r.kind = .update →
      ∃ (g' : Nat) (r' : LogRec), (hist tw)[g']? = some r'
        ∧ IsFpi r' r.page ∧ g' < g
        ∧ (∀ (i : Nat) (ri : LogRec), (hist tw)[i]? = some ri →
          g' < i → i ≤ g → ri.kind ≠ .endCheckpoint)
  frameOk :
    ∀ e ∈ tw.frame, ∃ (r : LogRec), (hist tw)[e.2]? = some r
      ∧ Touches r e.1
      ∧ (∀ T ∈ bounds tw, T ≤ e.2)
      ∧ (Model.alookup tw.landed e.1).getD 0 ≤ e.2
  frameBound : ∀ e ∈ tw.frame, tw.lastBound ≤ e.2
  snapOk :
    ∀ e ∈ tw.snapDpt, ∃ (r : LogRec), (hist tw)[e.2]? = some r
      ∧ Touches r e.1
      ∧ (∀ T ∈ bounds tw, T ≤ e.2) ∧ tw.w.deleted ≤ e.2
  snapBound : ∀ e ∈ tw.snapDpt, tw.lastBound ≤ e.2
  snapDurable :
    ∀ e ∈ tw.snapDpt,
      e.2 < tw.w.deleted + (durableRecs tw.w.d).length
  boundsBegin : ∀ T ∈ bounds tw, T ≤ tw.snapBegin
  namedOk :
    ∀ T E, tw.w.named = some (T, E) →
      ∃ (r : LogRec), (hist tw)[E]? = some r
        ∧ r.kind = .endCheckpoint
        ∧ tw.w.deleted ≤ E
        ∧ T ≤ tw.snapBegin
        ∧ (tw.lastEnd = some E → T = tw.lastBound)
  tornOk : ∀ p ∈ tw.torn, (pageState tw.w.d p).isSome = true
  landedOk : ∀ e ∈ tw.landed,
    e.2 ≤ tw.gone.length + (durableRecs tw.w.d).length
  frameSnap :
    ∀ e ∈ tw.frame, ∀ B d, tw.pendingSnap = some (B, d) →
      e ∈ d ∨ B ≤ e.2
  endDurable :
    ∀ (i : Nat) (r : LogRec), (hist tw)[i]? = some r →
      r.kind = .endCheckpoint →
      i < tw.w.deleted + (durableRecs tw.w.d).length

theorem t_inv_initial : TInv initialT := by
  have hhist : hist initialT = [] := rfl
  have hb : bounds initialT = [] := rfl
  refine ⟨DurableInv.f8_initial, rfl, ⟨?_, ?_⟩, ⟨fun _ => rfl, ?_⟩,
    ?_, ?_, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    cases he
  · intro i r hi _
    rw [hhist] at hi
    simp at hi
  · intro e he
    cases he
  · intro i r hi _ _
    rw [hhist] at hi
    simp at hi
  · intro B d hd
    cases hd
  · intro h
    simp [initialT, DurableInv.initialW] at h
  · intro t T E hi
    simp [initialT, DurableInv.initialW] at hi
  · intro p hp
    cases hp
  · intro g r hg _
    rw [hhist] at hg
    simp at hg
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    cases he
  · intro T hT
    rw [hb] at hT
    cases hT
  · intro T E hn
    simp [initialT, DurableInv.initialW] at hn
  · intro p hp
    cases hp
  · intro e he
    cases he
  · intro e he
    cases he
  · intro i r hi _
    rw [hhist] at hi
    simp at hi

/-! ### Derived facts -/

/-- The last completed End is a stream position. -/
theorem lastEnd_lt_streamLen {tw : TState} (h : TInv tw)
    {e : Nat} (he : tw.lastEnd = some e) : e < streamLen tw := by
  obtain ⟨r, hr, _⟩ := h.lastEndOk.1 e he
  exact index_lt_of_getElem?_some hr

/-- The last completed checkpoint's Begin is a stream
position (or 0). -/
theorem snapBegin_le_streamLen {tw : TState} (h : TInv tw) :
    tw.snapBegin ≤ streamLen tw := by
  cases he : tw.lastEnd with
  | none =>
    rw [h.snapBeginLeEnd.1 he]
    exact Nat.zero_le _
  | some e =>
    have h1 := h.snapBeginLeEnd.2 e he
    have h2 := lastEnd_lt_streamLen h he
    omega

/-- The named/truncation bounds are stream positions. -/
theorem lastBound_le_streamLen {tw : TState} (h : TInv tw) :
    tw.lastBound ≤ streamLen tw := by
  have h1 := h.lastBoundBegin
  have h2 := snapBegin_le_streamLen h
  omega

/-- The deleted prefix never exceeds the stream. -/
theorem deleted_le_streamLen {tw : TState} (h : TInv tw) :
    tw.w.deleted ≤ streamLen tw := by
  have hg : tw.gone.length = tw.w.deleted := h.goneLen
  have h1 : tw.gone.length ≤ streamLen tw := by
    unfold streamLen hist
    simp [List.length_append]
  omega

/-- The durable records sit in `hist` at the global
offset. -/
theorem hist_durable {tw : TState} (h : TInv tw) (i : Nat)
    (hi : i < (durableRecs tw.w.d).length) :
    (hist tw)[tw.w.deleted + i]? = (durableRecs tw.w.d)[i]? := by
  have hg : tw.gone.length = tw.w.deleted := h.goneLen
  unfold hist
  rw [List.append_assoc, List.getElem?_append]
  have h1 : ¬ (tw.w.deleted + i < tw.gone.length) := by omega
  simp only [h1, if_false]
  have h2 : tw.w.deleted + i - tw.gone.length = i := by omega
  rw [h2, List.getElem?_append]
  simp [hi]

/-! ### Preservation: the transport lemma

Steps that change neither the history, the bounds, the
ghost state, nor the deleted count, and do not shrink
the durable log, preserve `TInv` outright (with F8 and
the torn-page existence re-established by the caller). -/
theorem t_inv_transport {tw tw' : TState} (h : TInv tw)
    (hf8 : F8 tw'.w)
    (hhist : hist tw' = hist tw)
    (hbounds : bounds tw' = bounds tw)
    (hdel : tw'.w.deleted = tw.w.deleted)
    (hgone : tw'.gone = tw.gone)
    (hinfl : tw'.w.inflight = tw.w.inflight)
    (hnamed : tw'.w.named = tw.w.named)
    (hframe : tw'.frame = tw.frame)
    (hlanded : tw'.landed = tw.landed)
    (hfpi : tw'.fpi = tw.fpi)
    (hpend : tw'.pendingSnap = tw.pendingSnap)
    (hsnap : tw'.snapDpt = tw.snapDpt)
    (hsnapB : tw'.snapBegin = tw.snapBegin)
    (hlastEnd : tw'.lastEnd = tw.lastEnd)
    (hlastBound : tw'.lastBound = tw.lastBound)
    (hdur : (durableRecs tw.w.d).length
      ≤ (durableRecs tw'.w.d).length)
    (htorn : ∀ p ∈ tw'.torn, (pageState tw'.w.d p).isSome = true)
    : TInv tw' := by
  have hstr : streamLen tw' = streamLen tw := by
    unfold streamLen
    rw [hhist]
  refine ⟨hf8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, htorn, ?_, ?_, ?_⟩
  · rw [hgone, hdel]
    exact h.goneLen
  · constructor
    · intro e he
      rw [hlastEnd] at he
      obtain ⟨r, hr, hk⟩ := h.lastEndOk.1 e he
      exact ⟨r, by rw [hhist]; exact hr, hk⟩
    · intro i r hi hk
      rw [hhist] at hi
      obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r hi hk
      exact ⟨e, by rw [hlastEnd]; exact he, hle⟩
  · constructor
    · intro he
      rw [hlastEnd] at he
      rw [hsnapB]
      exact h.snapBeginLeEnd.1 he
    · intro e he
      rw [hlastEnd] at he
      rw [hsnapB]
      exact h.snapBeginLeEnd.2 e he
  · intro i r hi hk hb
    rw [hhist] at hi
    rw [hsnapB] at hb
    rw [hlastEnd]
    exact h.noEndAfterBegin i r hi hk hb
  · intro B d hd
    rw [hpend] at hd
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.pendOk B d hd
    refine ⟨fun e he => h1 e (by rwa [hlastEnd] at he),
      by rw [hsnapB]; exact h2, by rw [hstr]; exact h3,
      ?_, ?_, ?_, ?_⟩
    · intro en hen
      obtain ⟨r, hr, ht⟩ := h4 en hen
      exact ⟨r, by rw [hhist]; exact hr, ht⟩
    · intro en hen T hT
      rw [hbounds] at hT
      exact h5 en hen T hT
    · intro en hen
      rw [hdel]
      exact h6 en hen
    · intro en hen
      rw [hlastBound]
      exact h7 en hen
  · intro hi
    rw [hinfl] at hi
    rw [hpend]
    exact h.inflightPend hi
  · intro t T E hi
    rw [hinfl] at hi
    obtain ⟨h1, h2, h3⟩ := h.inflightOk t T E hi
    exact ⟨by rw [hlastBound]; exact h1,
      by rw [hlastEnd]; exact h2, by rw [hsnapB]; exact h3⟩
  · rw [hlastBound, hsnapB]
    exact h.lastBoundBegin
  · intro p hp
    rw [hfpi] at hp
    obtain ⟨g, r, hr, hf, hg⟩ := h.fpiOk p hp
    have hep : epochStart tw' = epochStart tw := by
      unfold epochStart
      rw [hlastEnd]
    exact ⟨g, r, by rw [hhist]; exact hr, hf, by rw [hep]; exact hg⟩
  · intro g r hg hk
    rw [hhist] at hg
    obtain ⟨g', r', hr', hf', hlt, hne⟩ := h.spanOk g r hg hk
    refine ⟨g', r', by rw [hhist]; exact hr', hf', hlt, ?_⟩
    intro i ri hi h1 h2
    rw [hhist] at hi
    exact hne i ri hi h1 h2
  · intro e he
    rw [hframe] at he
    obtain ⟨r, hr, ht, hb, hl⟩ := h.frameOk e he
    refine ⟨r, by rw [hhist]; exact hr, ht, ?_, ?_⟩
    · intro T hT
      rw [hbounds] at hT
      exact hb T hT
    · rw [hlanded]
      exact hl
  · intro e he
    rw [hframe] at he
    rw [hlastBound]
    exact h.frameBound e he
  · intro e he
    rw [hsnap] at he
    obtain ⟨r, hr, ht, hb, hdel'⟩ := h.snapOk e he
    refine ⟨r, by rw [hhist]; exact hr, ht, ?_, by rw [hdel]; exact hdel'⟩
    intro T hT
    rw [hbounds] at hT
    exact hb T hT
  · intro e he
    rw [hsnap] at he
    rw [hlastBound]
    exact h.snapBound e he
  · intro e he
    rw [hsnap] at he
    have h1 := h.snapDurable e he
    rw [hdel]
    omega
  · intro T hT
    rw [hbounds] at hT
    rw [hsnapB]
    exact h.boundsBegin T hT
  · intro T E hn
    rw [hnamed] at hn
    obtain ⟨r, hr, hk, hdel', hsb, hcond⟩ := h.namedOk T E hn
    exact ⟨r, by rw [hhist]; exact hr, hk, by rw [hdel]; exact hdel',
      by rw [hsnapB]; exact hsb,
      by intro hl; rw [hlastEnd] at hl; rw [hlastBound]; exact hcond hl⟩
  · intro e he
    rw [hlanded] at he
    have h2 := h.landedOk e he
    rw [hgone]
    omega
  · intro e he B d hd
    rw [hframe] at he
    rw [hpend] at hd
    exact h.frameSnap e he B d hd
  · intro i r hi hk
    rw [hhist] at hi
    have h2 := h.endDurable i r hi hk
    rw [hdel]
    omega

/-! ### Preservation: the pass-through steps -/

theorem t_inv_step_flushLog {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .flushLog = some tw') : TInv tw' := by
  cases hw : wnext tw.w (.lift .flushLog) with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw .flushLog = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hw2 : ∃ d', Durable.dnext tw.w.d .flushLog = some d'
        ∧ w' = { tw.w with d := d' } := by
      have h2 := hw
      simp only [wnext, DurableInv.liftable] at h2
      cases hd : Durable.dnext tw.w.d .flushLog with
      | none => rw [hd] at h2; cases h2
      | some d' =>
        rw [hd] at h2
        exact ⟨d', rfl, (Option.some.inj h2).symm⟩
    obtain ⟨d', hd, rfl⟩ := hw2
    have hf8 : F8 ({ tw with w := { tw.w with d := d' } }).w :=
      DurableInv.f8_step h.f8 hw
    cases hp : tw.w.d.pending with
    | nil =>
      have hd' : d' = tw.w.d := by
        have h2 : Durable.dnext tw.w.d .flushLog
            = some tw.w.d := by
          simp [Durable.dnext, hp]
        rw [h2] at hd
        exact (Option.some.inj hd).symm
      subst hd'
      refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl ?_ ?_
      · simp [hist]
      · exact Nat.le_refl _
      · intro p hp
        exact h.tornOk p hp
    | cons r rs =>
      have hd' : d' = { tw.w.d with
          segs := appendToLast tw.w.d.segs tw.w.d.pending,
          pending := [] } := by
        have h2 : Durable.dnext tw.w.d .flushLog = some
            { tw.w.d with
              segs := appendToLast tw.w.d.segs tw.w.d.pending,
              pending := [] } := by
          simp [Durable.dnext, hp]
        rw [h2] at hd
        exact (Option.some.inj hd).symm
      subst hd'
      refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl ?_ ?_
      · simp [hist, durableRecs, DurableInv.appendToLast_flatten,
          List.append_assoc]
      · show (durableRecs tw.w.d).length
          ≤ (durableRecs
            { tw.w.d with
              segs := appendToLast tw.w.d.segs tw.w.d.pending,
              pending := [] }).length
        have h3 : (durableRecs
            { tw.w.d with
              segs := appendToLast tw.w.d.segs tw.w.d.pending,
              pending := [] }).length
          = (durableRecs tw.w.d).length + tw.w.d.pending.length := by
          simp [durableRecs, DurableInv.appendToLast_flatten,
            List.length_append]
        omega
      · intro p hp
        exact h.tornOk p hp

theorem t_inv_step_rotateSeg {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .rotateSeg = some tw') : TInv tw' := by
  cases hw : wnext tw.w (.lift .rotateSeg) with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw .rotateSeg = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hw2 : ∃ d', Durable.dnext tw.w.d .rotateSeg = some d'
        ∧ w' = { tw.w with d := d' } := by
      have h2 := hw
      simp only [wnext, DurableInv.liftable] at h2
      cases hd : Durable.dnext tw.w.d .rotateSeg with
      | none => rw [hd] at h2; cases h2
      | some d' =>
        rw [hd] at h2
        exact ⟨d', rfl, (Option.some.inj h2).symm⟩
    obtain ⟨d', hd, rfl⟩ := hw2
    have hf8 : F8 ({ tw with w := { tw.w with d := d' } }).w :=
      DurableInv.f8_step h.f8 hw
    have hp : tw.w.d.pending = [] := by
      cases hp2 : tw.w.d.pending with
      | nil => rfl
      | cons r rs =>
        have h2 : Durable.dnext tw.w.d .rotateSeg = none := by
          simp [Durable.dnext, hp2]
        rw [h2] at hd
        cases hd
    have hd' : d' = { tw.w.d with segs := tw.w.d.segs ++ [[]] } := by
      have h2 : Durable.dnext tw.w.d .rotateSeg
          = some { tw.w.d with segs := tw.w.d.segs ++ [[]] } := by
        simp [Durable.dnext, hp]
      rw [h2] at hd
      exact (Option.some.inj hd).symm
    subst hd'
    refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp [hist, durableRecs]
    · show (durableRecs tw.w.d).length
        ≤ (durableRecs
          { tw.w.d with segs := tw.w.d.segs ++ [[]] }).length
      have h3 : (durableRecs
          { tw.w.d with segs := tw.w.d.segs ++ [[]] }).length
        = (durableRecs tw.w.d).length := by
        simp [durableRecs]
      omega
    · intro p hp
      exact h.tornOk p hp

theorem t_inv_step_writeBack {tw tw' : TState} (h : TInv tw)
    (p stamp : Nat)
    (hs : tnext tw (.writeBack p stamp) = some tw') : TInv tw' := by
  cases hw : wnext tw.w (.writeBack p stamp) with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw (.writeBack p stamp)
          = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hf8 : F8 ({ tw with w := w' }).w :=
      DurableInv.f8_step h.f8 hw
    have hpages : ∃ ps, w' = { tw.w with
          d := { tw.w.d with pages := ps } }
        ∧ (∀ q ≠ p, Model.alookup ps q
            = Model.alookup tw.w.d.pages q)
        ∧ (Model.alookup ps p).isSome = true := by
      have h2 := hw
      simp only [wnext] at h2
      by_cases hle : stamp ≤ globalFlushed tw.w
      · have hgt : ¬ (stamp > globalFlushed tw.w) := by omega
        simp only [hgt, ite_false] at h2
        cases hps : pageState tw.w.d p with
        | none =>
          rw [hps] at h2
          refine ⟨Model.aset tw.w.d.pages p (.writing none stamp),
            (Option.some.inj h2).symm, ?_, ?_⟩
          · intro q hq
            exact Model.alookup_aset_of_ne _ _ hq
          · rw [Model.alookup_aset_self]
            rfl
        | some pd =>
          cases pd with
          | writing o n =>
            rw [hps] at h2
            cases h2
          | stable old =>
            rw [hps] at h2
            by_cases hold : old ≤ stamp
            · simp only [hold, ite_true] at h2
              refine ⟨Model.aset tw.w.d.pages p
                  (.writing (some old) stamp),
                (Option.some.inj h2).symm, ?_, ?_⟩
              · intro q hq
                exact Model.alookup_aset_of_ne _ _ hq
              · rw [Model.alookup_aset_self]
                rfl
            · simp only [hold, ite_false] at h2
              cases h2
      · have hgt : stamp > globalFlushed tw.w := by omega
        simp only [hgt, ite_true] at h2
        cases h2
    obtain ⟨ps, rfl, hpsne, hpsp⟩ := hpages
    refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp [hist, durableRecs]
    · exact Nat.le_refl _
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        show (Model.alookup ps q).isSome = true
        exact hpsp
      · show (Model.alookup ps q).isSome = true
        rw [hpsne q hqp]
        exact h.tornOk q hq

theorem t_inv_step_openRung1 {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .openRung1 = some tw') : TInv tw' := by
  cases hw : wnext tw.w .openRung1 with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw .openRung1 = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hf8 : F8 ({ tw with w := w' }).w :=
      DurableInv.f8_step h.f8 hw
    have hw' : ∃ c, w' = { tw.w with loadedFrom := some c } := by
      have h2 := hw
      simp only [wnext] at h2
      cases hsc : selCopy tw.w.d with
      | none => rw [hsc] at h2; cases h2
      | some c =>
        rw [hsc] at h2
        exact ⟨c, (Option.some.inj h2).symm⟩
    obtain ⟨c, rfl⟩ := hw'
    refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp [hist]
    · exact Nat.le_refl _
    · intro p hp
      exact h.tornOk p hp

theorem t_inv_step_openRung2 {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .openRung2 = some tw') : TInv tw' := by
  cases hw : wnext tw.w .openRung2 with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw .openRung2 = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hf8 : F8 ({ tw with w := w' }).w :=
      DurableInv.f8_step h.f8 hw
    have hd : w' = tw.w := by
      have h2 := hw
      simp only [wnext] at h2
      by_cases hc : (intactMeta tw.w.d.metaA).isNone
          && (intactMeta tw.w.d.metaB).isNone
          && !tw.w.d.segs.isEmpty && !isPublishing tw.w.d.metaA
          && !isPublishing tw.w.d.metaB
      · simp only [hc, if_true] at h2
        exact (Option.some.inj h2).symm
      · simp only [hc, if_false] at h2
        cases h2
    subst hd
    exact h

theorem t_inv_step_republishRung2 {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .republishRung2 = some tw') : TInv tw' := by
  cases hw : wnext tw.w .republishRung2 with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have htw : tw' = { tw with w := w' } := by
      have hs2 : tnext tw .republishRung2
          = some { tw with w := w' } := by
        simp [tnext, hw]
      rw [hs] at hs2
      exact Option.some.inj hs2
    subst htw
    have hf8 : F8 ({ tw with w := w' }).w :=
      DurableInv.f8_step h.f8 hw
    have hd : ∃ m : Meta, w' = { { tw.w with
          d := { { tw.w.d with metaA := .intact m } with
            metaB := .intact m } } with
        loadedFrom := some 0 } := by
      have h2 := hw
      simp only [wnext] at h2
      by_cases hc : (intactMeta tw.w.d.metaA).isNone
          && (intactMeta tw.w.d.metaB).isNone
          && !isPublishing tw.w.d.metaA
          && !isPublishing tw.w.d.metaB
      · simp only [hc, if_true] at h2
        exact ⟨⟨1, P2.lastEndIdx (P2.validPrefix tw.w.d)⟩,
          (Option.some.inj h2).symm⟩
      · simp only [hc, if_false] at h2
        cases h2
    obtain ⟨m, rfl⟩ := hd
    refine t_inv_transport h hf8 ?_ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp [hist, durableRecs]
    · exact Nat.le_refl _
    · intro p hp
      exact h.tornOk p hp

/-! ### Preservation: `landWriteBack` -/

/-- Membership in an `aset`: the updated entry, or an
older entry under a different key. -/
theorem mem_aset {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} {v : β} {e : α × β}
    (he : e ∈ Model.aset l k v) :
    e = (k, v) ∨ e ∈ l := by
  induction l with
  | nil =>
    simp [Model.aset] at he
    exact Or.inl he
  | cons a t ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases hak : a1 = k
    · have h1 : Model.aset ((a1, a2) :: t) k v = (a1, v) :: t := by
        simp [Model.aset, hak]
      rw [h1] at he
      cases he with
      | head => exact Or.inl (by rw [hak])
      | tail _ hmem => exact Or.inr (List.mem_cons_of_mem _ hmem)
    · have h1 : Model.aset ((a1, a2) :: t) k v
          = (a1, a2) :: Model.aset t k v := by
        simp [Model.aset, hak]
      rw [h1] at he
      cases he with
      | head => exact Or.inr (by simp)
      | tail _ hmem =>
        cases ih hmem with
        | inl h2 => exact Or.inl h2
        | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)

theorem t_inv_step_landWriteBack {tw tw' : TState} (h : TInv tw)
    (p : Nat)
    (hs : tnext tw (.landWriteBack p) = some tw') : TInv tw' := by
  cases hw : wnext tw.w (.lift (.landWriteBack p)) with
  | none => simp [tnext, hw] at hs
  | some w' =>
    have hstep : tnext tw (.landWriteBack p)
        = match wnext tw.w (.lift (.landWriteBack p)) with
          | some w'' => some { { { { tw with w := w'' } with
              frame := tw.frame.filter (fun e => decide (e.1 ≠ p)) }
              with
            landed := Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length) } with
            torn := tw.torn.filter (fun q => decide (q ≠ p)) }
          | none => none := rfl
    have htw : tw' = { { { { tw with w := w' } with
          frame := tw.frame.filter (fun e => decide (e.1 ≠ p)) } with
        landed := Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length) } with
        torn := tw.torn.filter (fun q => decide (q ≠ p)) } := by
      rw [hstep, hw] at hs
      exact (Option.some.inj hs).symm
    subst htw
    have hf8 : F8 ({ { { { tw with w := w' } with
          frame := tw.frame.filter (fun e => decide (e.1 ≠ p)) } with
        landed := Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length) } with
        torn := tw.torn.filter (fun q => decide (q ≠ p)) }).w :=
      DurableInv.f8_step h.f8 hw
    have hwr : ∃ (o : Option Nat) (n : Nat),
        pageState tw.w.d p = some (.writing o n)
        ∧ w' = { tw.w with
            d := { tw.w.d with
              pages := Model.aset tw.w.d.pages p (.stable n) } } := by
      have h2 := hw
      simp only [wnext, DurableInv.liftable] at h2
      cases hps : pageState tw.w.d p with
      | none =>
        have h3 : Durable.dnext tw.w.d (.landWriteBack p)
            = none := by
          simp [Durable.dnext, hps]
        rw [h3] at h2
        cases h2
      | some pd =>
        cases pd with
        | stable s =>
          have h3 : Durable.dnext tw.w.d (.landWriteBack p)
              = none := by
            simp [Durable.dnext, hps]
          rw [h3] at h2
          cases h2
        | writing o n =>
          have h3 : Durable.dnext tw.w.d (.landWriteBack p)
              = some { tw.w.d with
                pages := Model.aset tw.w.d.pages p (.stable n) } := by
            simp [Durable.dnext, hps]
          rw [h3] at h2
          exact ⟨o, n, rfl, (Option.some.inj h2).symm⟩
    obtain ⟨o, n, hps, rfl⟩ := hwr
    refine ⟨hf8, h.goneLen, h.lastEndOk, h.snapBeginLeEnd,
      h.noEndAfterBegin, h.pendOk, h.inflightPend, h.inflightOk,
      h.lastBoundBegin, h.fpiOk, h.spanOk, ?_, ?_,
      h.snapOk, h.snapBound, h.snapDurable, h.boundsBegin,
      h.namedOk, ?_, ?_, ?_, ?_⟩
    · intro e he
      have he2 : e ∈ tw.frame ∧ e.1 ≠ p := by
        have hmem := List.mem_filter.mp he
        exact ⟨hmem.1, by
          have h2 := hmem.2
          simp only [decide_eq_true_eq] at h2
          exact h2⟩
      obtain ⟨r, hr, ht, hb, hl⟩ := h.frameOk e he2.1
      refine ⟨r, hr, ht, hb, ?_⟩
      have hne : e.1 ≠ p := he2.2
      have hlk : Model.alookup
          (Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length)) e.1
          = Model.alookup tw.landed e.1 :=
        Model.alookup_aset_of_ne _ _ hne
      show (Model.alookup
          (Model.aset tw.landed p (tw.gone.length + (durableRecs tw.w.d).length)) e.1).getD 0
        ≤ e.2
      rw [hlk]
      exact hl
    · intro e he
      exact h.frameBound e (List.mem_filter.mp he).1
    · intro q hq
      have hq2 : q ∈ tw.torn ∧ q ≠ p := by
        have hmem := List.mem_filter.mp hq
        exact ⟨hmem.1, by
          have h2 := hmem.2
          simp only [decide_eq_true_eq] at h2
          exact h2⟩
      have h4 := h.tornOk q hq2.1
      show (pageState { tw.w.d with
          pages := Model.aset tw.w.d.pages p (.stable n) } q).isSome
        = true
      have h5 : pageState { tw.w.d with
            pages := Model.aset tw.w.d.pages p (.stable n) } q
          = pageState tw.w.d q := by
        show Model.alookup
            (Model.aset tw.w.d.pages p (.stable n)) q
          = Model.alookup tw.w.d.pages q
        exact Model.alookup_aset_of_ne _ _ hq2.2
      rw [h5]
      exact h4
    · intro e he
      cases mem_aset he with
      | inl h1 =>
        rw [h1]
        exact Nat.le_refl _
      | inr h2 =>
        exact h.landedOk e h2
    · intro e he B d hpd
      exact h.frameSnap e (List.mem_filter.mp he).1 B d hpd
    · intro i r hi hk
      exact h.endDurable i r hi hk

/-- `epochStart` depends only on `lastEnd`. -/
theorem epochStart_eq_of_lastEnd {a b : TState}
    (h : a.lastEnd = b.lastEnd) : epochStart a = epochStart b := by
  unfold epochStart
  rw [h]

/-- `bounds` depends only on the WState's `truncBound`
and `named`. -/
theorem bounds_eq_of {a b : TState}
    (h1 : a.w.truncBound = b.w.truncBound)
    (h2 : a.w.named = b.w.named) : bounds a = bounds b := by
  unfold bounds
  rw [h1, h2]

/-- The epoch start never exceeds the stream length. -/
theorem epochStart_le_streamLen {tw : TState} (h : TInv tw) :
    epochStart tw ≤ streamLen tw := by
  cases hle : tw.lastEnd with
  | none =>
    have : epochStart tw = 0 := by
      unfold epochStart
      rw [hle]
    omega
  | some e =>
    have : epochStart tw = e + 1 := by
      unfold epochStart
      rw [hle]
    obtain ⟨r, hr, -⟩ := h.lastEndOk.1 e hle
    have hlt := index_lt_of_getElem?_some hr
    rw [show epochStart tw = e + 1 from by
      unfold epochStart
      rw [hle]]
    unfold streamLen
    omega

/-- Appending a record preserves the invariant: the
history grows by exactly the appended record, the FPI
memory grows exactly per the discipline, and the frame
gains at most the new record's own entry. -/
theorem t_inv_step_append {tw tw' : TState} (h : TInv tw)
    (r : LogRec)
    (hs : tnext tw (.append r) = some tw') : TInv tw' := by
  have hstep : tnext tw (.append r)
      = if decide (r.kind = .endCheckpoint) then none
        else if decide (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi))
          then none
        else match wnext tw.w (.lift (.appendRec r)) with
          | some w'' => some { { { tw with w := w'' } with
              frame := if touchesB r r.page
                  && (Model.alookup tw.frame r.page).isNone
                then Model.aset tw.frame r.page (streamLen tw)
                else tw.frame } with
              fpi := if decide (r.kind = .pageImage
                  ∧ ¬ (r.page ∈ tw.fpi))
                then r.page :: tw.fpi else tw.fpi }
          | none => none := rfl
  have hne : r.kind ≠ .endCheckpoint := by
    intro hkd
    have hd : decide (r.kind = .endCheckpoint) = true := by
      simp [hkd]
    rw [hstep, if_pos hd] at hs
    cases hs
  have hspan : ¬ (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi)) := by
    intro hkd
    have hd1 : decide (r.kind = .endCheckpoint) = false := by
      simp [hne]
    have hd2 : decide (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi))
        = true := by
      simp [hkd]
    rw [hstep, if_neg (by simp [hd1]), if_pos hd2] at hs
    cases hs
  have hc1 : ¬ (decide (r.kind = .endCheckpoint) = true) := by
    simp [hne]
  have hc2 : ¬ (decide (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi))
      = true) := by
    have hd : decide (r.kind = .update ∧ ¬ (r.page ∈ tw.fpi))
        = false := by
      simp [hspan]
    simp [hd]
  rw [hstep, if_neg hc1, if_neg hc2] at hs
  cases hw : wnext tw.w (.lift (.appendRec r)) with
  | none =>
    rw [hw] at hs
    cases hs
  | some w' =>
    rw [hw] at hs
    have htw : tw' = { { { tw with w := w' } with
        frame := if touchesB r r.page
            && (Model.alookup tw.frame r.page).isNone
          then Model.aset tw.frame r.page (streamLen tw)
          else tw.frame } with
        fpi := if decide (r.kind = .pageImage
            ∧ ¬ (r.page ∈ tw.fpi))
          then r.page :: tw.fpi else tw.fpi } :=
      (Option.some.inj hs).symm
    have hw' : w' = { tw.w with
        d := { tw.w.d with pending := tw.w.d.pending ++ [r] } } := by
      have h2 := hw
      simp only [DurableInv.wnext, Durable.dnext] at h2
      exact (Option.some.inj h2).symm
    have hpend : w'.d.pending = tw.w.d.pending ++ [r] := by rw [hw']
    have hsegs : w'.d.segs = tw.w.d.segs := by rw [hw']
    have hp2 : w'.d.pages = tw.w.d.pages := by rw [hw']
    have hpages : ∀ q, pageState w'.d q = pageState tw.w.d q := by
      intro q
      show Model.alookup w'.d.pages q
          = Model.alookup tw.w.d.pages q
      rw [hp2]
    have hdel : w'.deleted = tw.w.deleted := by rw [hw']
    have hinf : w'.inflight = tw.w.inflight := by rw [hw']
    have hnam : w'.named = tw.w.named := by rw [hw']
    have htb : w'.truncBound = tw.w.truncBound := by rw [hw']
    -- projection equations for tw'
    have hSw : tw'.w = w' := by rw [htw]
    have hgS : tw'.gone = tw.gone := by rw [htw]
    have htornS : tw'.torn = tw.torn := by rw [htw]
    have hlandedS : tw'.landed = tw.landed := by rw [htw]
    have hpendSnapS : tw'.pendingSnap = tw.pendingSnap := by rw [htw]
    have hsnapS : tw'.snapDpt = tw.snapDpt := by rw [htw]
    have hsnapBeginS : tw'.snapBegin = tw.snapBegin := by rw [htw]
    have hlastEndS : tw'.lastEnd = tw.lastEnd := by rw [htw]
    have hlastBoundS : tw'.lastBound = tw.lastBound := by rw [htw]
    have hframeS : tw'.frame
        = if touchesB r r.page
            && (Model.alookup tw.frame r.page).isNone
          then Model.aset tw.frame r.page (streamLen tw)
          else tw.frame := by rw [htw]
    have hfpiS : tw'.fpi
        = if decide (r.kind = .pageImage ∧ ¬ (r.page ∈ tw.fpi))
          then r.page :: tw.fpi else tw.fpi := by rw [htw]
    have hdlen : durableRecs w'.d = durableRecs tw.w.d := by
      unfold Durable.durableRecs
      rw [hsegs]
    have hhist : hist tw' = hist tw ++ [r] := by
      rw [htw]
      show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
          = hist tw ++ [r]
      rw [hdlen, hpend]
      simp only [hist, Durable.durableRecs, List.append_assoc]
    have hlen : streamLen tw' = streamLen tw + 1 := by
      unfold streamLen
      rw [hhist]
      simp
    have hb : bounds tw' = bounds tw := by
      apply bounds_eq_of
      · rw [hSw]; exact htb
      · rw [hSw]; exact hnam
    have hepoch : epochStart tw' = epochStart tw :=
      epochStart_eq_of_lastEnd hlastEndS
    have hdelS : tw'.w.deleted = tw.w.deleted := by rw [hSw]; exact hdel
    have hpre : ∀ (g : Nat) (r' : LogRec), g < streamLen tw →
        (hist tw')[g]? = some r' → (hist tw)[g]? = some r' := by
      intro g r' hg hgr
      rw [hhist] at hgr
      rwa [getElem?_append_of_lt _ _ hg] at hgr
    have hlast : (hist tw')[streamLen tw]? = some r := by
      rw [hhist]
      exact getElem?_append_last _ _
    refine ⟨(by rw [hSw]; exact DurableInv.f8_step h.f8 hw), ?_,
      ⟨?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- goneLen
      rw [hgS, hdelS]
      exact h.goneLen
    · -- lastEndOk.1
      intro e he
      have he' : tw.lastEnd = some e := by rw [← hlastEndS]; exact he
      obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e he'
      have hlt : e < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, hk₀⟩
      rw [hhist, getElem?_append_of_lt _ _ hlt]
      exact hr₀
    · -- lastEndOk.2
      intro i r₀ hi hk
      by_cases hlt : i < streamLen tw
      · obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r₀ (hpre i r₀ hlt hi) hk
        exact ⟨e, by rw [hlastEndS]; exact he, hle⟩
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne
    · -- snapBeginLeEnd
      constructor
      · intro hn
        have hn' : tw.lastEnd = none := by
          rw [← hlastEndS]
          exact hn
        rw [hsnapBeginS]
        exact h.snapBeginLeEnd.1 hn'
      · intro e he
        have he' : tw.lastEnd = some e := by
          rw [← hlastEndS]; exact he
        rw [hsnapBeginS]
        exact h.snapBeginLeEnd.2 e he'
    · -- noEndAfterBegin
      intro i r₀ hi hk hge
      by_cases hlt : i < streamLen tw
      · have h2 := h.noEndAfterBegin i r₀ (hpre i r₀ hlt hi) hk
          (by rw [← hsnapBeginS]; exact hge)
        rw [hlastEndS]
        exact h2
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne
    · -- pendOk
      intro B d hpd
      have hpd' : tw.pendingSnap = some (B, d) := by
        rw [← hpendSnapS]; exact hpd
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.pendOk B d hpd'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        have he' : tw.lastEnd = some e := by
          rw [← hlastEndS]; exact he
        exact h1 e he'
      · rw [hsnapBeginS]; exact h2
      · rw [hlen]
        omega
      · intro en hen
        obtain ⟨r₀, hr₀, ht₀⟩ := h4 en hen
        have hlt : en.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, ht₀⟩
        rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · intro en hen T hT
        rw [hb] at hT
        exact h5 en hen T hT
      · intro en hen
        rw [hdelS]
        exact h6 en hen
      · intro en hen
        rw [hlastBoundS]
        exact h7 en hen
    · -- inflightPend
      intro hi
      rw [hSw, hinf] at hi
      rw [hpendSnapS]
      exact h.inflightPend hi
    · -- inflightOk
      intro t T E hi
      rw [hSw, hinf] at hi
      obtain ⟨h1, h2, h3⟩ := h.inflightOk t T E hi
      refine ⟨?_, ?_, ?_⟩
      · rw [hlastBoundS]; exact h1
      · rw [hlastEndS]; exact h2
      · rw [hsnapBeginS]; exact h3
    · -- lastBoundBegin
      rw [hlastBoundS, hsnapBeginS]
      exact h.lastBoundBegin
    · -- fpiOk
      intro p hp
      rw [hfpiS] at hp
      by_cases hpi : decide (r.kind = .pageImage
          ∧ ¬ (r.page ∈ tw.fpi)) = true
      · rw [if_pos hpi] at hp
        have hpi' : r.kind = .pageImage ∧ ¬ (r.page ∈ tw.fpi) :=
          of_decide_eq_true hpi
        cases hp with
        | head =>
          refine ⟨streamLen tw, r, hlast, ⟨hpi'.1, rfl⟩, ?_⟩
          rw [hepoch]
          exact epochStart_le_streamLen h
        | tail _ hp2 =>
          obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp2
          have hlt : g < streamLen tw :=
            index_lt_of_getElem?_some hr₀
          refine ⟨g, r₀, ?_, hf₀, ?_⟩
          · rw [hhist, getElem?_append_of_lt _ _ hlt]
            exact hr₀
          · rw [hepoch]; exact hg₀
      · rw [if_neg hpi] at hp
        obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp
        have hlt : g < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨g, r₀, ?_, hf₀, ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt]
          exact hr₀
        · rw [hepoch]; exact hg₀
    · -- spanOk
      intro g r₀ hg hk
      by_cases hlt : g < streamLen tw
      · obtain ⟨g', r', hr', hf', hlt', hne'⟩ :=
          h.spanOk g r₀ (hpre g r₀ hlt hg) hk
        have hlt2 : g' < streamLen tw := by
          have := index_lt_of_getElem?_some hr'
          omega
        refine ⟨g', r', ?_, hf', hlt', ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt2]
          exact hr'
        · intro i ri hi hi1 hi2
          have hlti : i < streamLen tw := by omega
          exact hne' i ri (hpre i ri hlti hi) hi1 (by omega)
      · have hg2 : g = streamLen tw := by
          have hlt2 : g < streamLen tw' :=
            index_lt_of_getElem?_some hg
          rw [hlen] at hlt2
          omega
        subst hg2
        rw [hlast] at hg
        cases hg
        have hmem : r.page ∈ tw.fpi := by
          by_cases hm : r.page ∈ tw.fpi
          · exact hm
          · exact absurd ⟨hk, hm⟩ hspan
        obtain ⟨g', r', hr', hf', hg'⟩ := h.fpiOk r.page hmem
        have hlt' : g' < streamLen tw :=
          index_lt_of_getElem?_some hr'
        refine ⟨g', r', ?_, hf', hlt', ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt']
          exact hr'
        · intro i ri hi hi1 hi2
          by_cases hlti : i < streamLen tw
          · have hri := hpre i ri hlti hi
            intro hkc
            obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i ri hri hkc
            have hle2 : e < streamLen tw := by
              have hrec := h.lastEndOk.1 e he
              obtain ⟨r₂, hr₂, -⟩ := hrec
              exact index_lt_of_getElem?_some hr₂
            have hge : epochStart tw ≤ g' := hg'
            have h1e : epochStart tw = e + 1 := by
              unfold epochStart
              rw [he]
            omega
          · have hi3 : i = streamLen tw := by omega
            subst hi3
            rw [hlast] at hi
            cases hi
            intro hkc
            exact absurd hkc (by simp [hk])
    · -- frameOk
      rw [hframeS]
      by_cases htc : (touchesB r r.page
          && (Model.alookup tw.frame r.page).isNone) = true
      · rw [if_pos htc]
        obtain ⟨htb, hnone⟩ := by
          have h2 := htc
          simp only [Bool.and_eq_true] at h2
          exact h2
        intro e he
        cases mem_aset he with
        | inl h1 =>
          have htb' : Touches r r.page := touchesB_true.mp htb
          refine ⟨r, ?_, ?_, ?_, ?_⟩
          · rw [h1]
            exact hlast
          · rw [h1]
            exact htb'
          · intro T hT
            rw [hb] at hT
            have h1b := h.boundsBegin T hT
            have h2 := snapBegin_le_streamLen h
            rw [h1]
            show T ≤ streamLen tw
            omega
          · have hle : (Model.alookup tw.landed r.page).getD 0
                ≤ streamLen tw := by
              cases hlk : Model.alookup tw.landed r.page with
              | none => simp [hlk]
              | some v =>
                have hmem := Model.mem_of_alookup hlk
                have hle2 := h.landedOk _ hmem
                have hle3 : v ≤ tw.gone.length
                    + (durableRecs tw.w.d).length := hle2
                simp only [hlk, Option.getD_some]
                have hcut : tw.gone.length
                    + (durableRecs tw.w.d).length ≤ streamLen tw := by
                  simp only [streamLen, hist, List.length_append]
                  omega
                omega
            rw [hlandedS, h1]
            exact hle
        | inr h2 =>
          obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e h2
          have hlt : e.2 < streamLen tw :=
            index_lt_of_getElem?_some hr₀
          refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
          · rw [hhist, getElem?_append_of_lt _ _ hlt]
            exact hr₀
          · intro T hT
            rw [hb] at hT
            exact hb₀ T hT
          · rwa [hlandedS]
      · rw [if_neg htc]
        intro e he
        obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e he
        have hlt : e.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt]
          exact hr₀
        · intro T hT
          rw [hb] at hT
          exact hb₀ T hT
        · rwa [hlandedS]
    · -- frameBound
      rw [hframeS, hlastBoundS]
      by_cases htc : (touchesB r r.page
          && (Model.alookup tw.frame r.page).isNone) = true
      · rw [if_pos htc]
        intro e he
        cases mem_aset he with
        | inl h1 =>
          rw [h1]
          have h1b := h.lastBoundBegin
          have h2 := snapBegin_le_streamLen h
          show tw.lastBound ≤ streamLen tw
          omega
        | inr h2 => exact h.frameBound e h2
      · rw [if_neg htc]
        intro e he
        exact h.frameBound e he
    · -- snapOk
      intro e he
      rw [hsnapS] at he
      obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk e he
      have hlt : e.2 < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · intro T hT
        rw [hb] at hT
        exact hb₀ T hT
      · rw [hdelS]; exact hd₀
    · -- snapBound
      intro e he
      rw [hsnapS] at he
      rw [hlastBoundS]
      exact h.snapBound e he
    · -- snapDurable
      intro e he
      rw [hsnapS] at he
      have h2 := h.snapDurable e he
      have hdlen : (durableRecs w'.d).length
          = (durableRecs tw.w.d).length := by
        unfold Durable.durableRecs
        rw [hsegs]
      have h3 : tw'.w.deleted + (durableRecs tw'.w.d).length
          = tw.w.deleted + (durableRecs tw.w.d).length := by
        rw [hSw, hdel, hdlen]
      rw [h3]
      exact h2
    · -- boundsBegin
      intro T hT
      rw [hb] at hT
      rw [hsnapBeginS]
      exact h.boundsBegin T hT
    · -- namedOk
      intro T E hn
      have hn' : tw.w.named = some (T, E) := by
        rw [← hnam, ← hSw]; exact hn
      obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ := h.namedOk T E hn'
      have hlt : E < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, hk₀, ?_, ?_, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · rw [hdelS]; exact hd₀
      · rw [hsnapBeginS]; exact hsb₀
      · intro hl
        rw [hlastEndS] at hl
        rw [hlastBoundS]
        exact hcond₀ hl
    · -- tornOk
      intro p hp
      rw [htornS] at hp
      have h2 := h.tornOk p hp
      rw [hSw, hpages p]
      exact h2
    · -- landedOk
      intro e he
      rw [hlandedS] at he
      have h2 := h.landedOk e he
      rw [hgS, hSw, hdlen]
      exact h2
    · -- frameSnap
      intro e he B d hpd
      have hpd' : tw.pendingSnap = some (B, d) := by
        rw [← hpendSnapS]; exact hpd
      rw [hframeS] at he
      by_cases htc : (touchesB r r.page
          && (Model.alookup tw.frame r.page).isNone) = true
      · rw [if_pos htc] at he
        cases mem_aset he with
        | inl h1 =>
          right
          have hB := (h.pendOk B d hpd').2.2.1
          rw [h1]
          exact hB
        | inr h2 =>
          exact h.frameSnap e h2 B d hpd'
      · rw [if_neg htc] at he
        exact h.frameSnap e he B d hpd'
    · -- endDurable
      intro i r₀ hi hk
      by_cases hlt : i < streamLen tw
      · have h2 := h.endDurable i r₀ (hpre i r₀ hlt hi) hk
        rw [hSw, hdel, hdlen]
        exact h2
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne

/-- The stream length decomposes into the truncated
prefix, the durable records, and the pending records. -/
theorem streamLen_eq (tw : TState) :
    streamLen tw = tw.gone.length + (durableRecs tw.w.d).length
      + tw.w.d.pending.length := by
  unfold streamLen hist
  simp only [List.length_append, Nat.add_assoc]

/-- A frame entry's position is at or above the deleted
count: the entry is at/above every in-force bound
(frameOk), and the deleted count is at/below the
truncation bound in force (F8's `boundOk`). -/
theorem deleted_le_of_frame {tw : TState} (h : TInv tw)
    {e : Nat × Nat} (he : e ∈ tw.frame) : tw.w.deleted ≤ e.2 := by
  obtain ⟨r, hr, ht, hb, hl⟩ := h.frameOk e he
  cases htb : tw.w.truncBound with
  | none =>
    have h2 := h.f8.boundOk.1 htb
    omega
  | some b =>
    have hle : tw.w.deleted ≤ b := h.f8.boundOk.2 b htb
    have hb2 := hb b (by
      show b ∈ bounds tw
      unfold bounds
      rw [htb]
      simp)
    omega

/-- Specification of the FPI scan: a positive result
witnesses an FPI at a position at or after the start. -/
theorem fpiScan_true {hs : List LogRec} {start p i : Nat}
    (h : fpiScan hs start p i = true) :
    ∃ (j : Nat) (r : LogRec), hs[j]? = some r ∧ IsFpi r p
      ∧ start ≤ i + j := by
  induction hs generalizing i with
  | nil => simp [fpiScan] at h
  | cons r rs ih =>
    simp only [fpiScan, Bool.or_eq_true] at h
    cases h with
    | inl h1 =>
      rw [Bool.and_eq_true] at h1
      have h3 : start ≤ i := of_decide_eq_true h1.1
      exact ⟨0, r, by simp, isFpiB_true.mp h1.2, by omega⟩
    | inr h1 =>
      obtain ⟨j, r', hr', hf', hle⟩ := ih h1
      refine ⟨j + 1, r', ?_, hf', by omega⟩
      rwa [List.getElem?_cons_succ]

/-- Specification of `hasFpiFrom`. -/
theorem hasFpiFrom_true {hs : List LogRec} {start p : Nat}
    (h : hasFpiFrom hs start p = true) :
    ∃ (g : Nat) (r : LogRec), hs[g]? = some r ∧ IsFpi r p
      ∧ start ≤ g := by
  obtain ⟨j, r, hr, hf, hle⟩ := fpiScan_true h
  exact ⟨j, r, hr, hf, by simpa using hle⟩


/-- Beginning a checkpoint preserves the invariant:
the history grows by the Begin record (an `other`
record in the abstract vocabulary), and the pending
snapshot is the current frame. -/
theorem t_inv_step_beginCkpt {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .beginCkpt = some tw') : TInv tw' := by
  have hstep : tnext tw .beginCkpt
      = if decide (tw.pendingSnap = none ∧ tw.w.inflight = none)
        then match wnext tw.w (.lift (.appendRec ⟨.other, 0⟩)) with
          | some w'' => some { { tw with w := w'' } with
              pendingSnap := some (streamLen tw, tw.frame) }
          | none => none
        else none := rfl
  have hd : decide (tw.pendingSnap = none
      ∧ tw.w.inflight = none) = true := by
    cases hd : decide (tw.pendingSnap = none
        ∧ tw.w.inflight = none) with
    | true => rfl
    | false =>
      rw [hstep, if_neg (by simp [hd])] at hs
      cases hs
  obtain ⟨hps, hinfl⟩ : tw.pendingSnap = none
      ∧ tw.w.inflight = none := of_decide_eq_true hd
  rw [hstep, if_pos hd] at hs
  cases hw : wnext tw.w (.lift (.appendRec ⟨.other, 0⟩)) with
  | none =>
    rw [hw] at hs
    cases hs
  | some w' =>
    rw [hw] at hs
    have htw : tw' = { { tw with w := w' } with
        pendingSnap := some (streamLen tw, tw.frame) } :=
      (Option.some.inj hs).symm
    have hw' : w' = { tw.w with
        d := { tw.w.d with
          pending := tw.w.d.pending ++ [⟨.other, 0⟩] } } := by
      have h2 := hw
      simp only [DurableInv.wnext, Durable.dnext] at h2
      exact (Option.some.inj h2).symm
    have hpend : w'.d.pending
        = tw.w.d.pending ++ [⟨.other, 0⟩] := by rw [hw']
    have hsegs : w'.d.segs = tw.w.d.segs := by rw [hw']
    have hp2 : w'.d.pages = tw.w.d.pages := by rw [hw']
    have hpages : ∀ q, pageState w'.d q = pageState tw.w.d q := by
      intro q
      show Model.alookup w'.d.pages q
          = Model.alookup tw.w.d.pages q
      rw [hp2]
    have hdel : w'.deleted = tw.w.deleted := by rw [hw']
    have hinf : w'.inflight = tw.w.inflight := by rw [hw']
    have hnam : w'.named = tw.w.named := by rw [hw']
    have htb : w'.truncBound = tw.w.truncBound := by rw [hw']
    have hSw : tw'.w = w' := by rw [htw]
    have hgS : tw'.gone = tw.gone := by rw [htw]
    have htornS : tw'.torn = tw.torn := by rw [htw]
    have hlandedS : tw'.landed = tw.landed := by rw [htw]
    have hframeS : tw'.frame = tw.frame := by rw [htw]
    have hfpiS : tw'.fpi = tw.fpi := by rw [htw]
    have hsnapS : tw'.snapDpt = tw.snapDpt := by rw [htw]
    have hsnapBeginS : tw'.snapBegin = tw.snapBegin := by rw [htw]
    have hlastEndS : tw'.lastEnd = tw.lastEnd := by rw [htw]
    have hlastBoundS : tw'.lastBound = tw.lastBound := by rw [htw]
    have hpendSnapS : tw'.pendingSnap
        = some (streamLen tw, tw.frame) := by rw [htw]
    have hdlen : durableRecs w'.d = durableRecs tw.w.d := by
      unfold Durable.durableRecs
      rw [hsegs]
    have hhist : hist tw' = hist tw ++ [⟨.other, 0⟩] := by
      rw [htw]
      show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
          = hist tw ++ [⟨.other, 0⟩]
      rw [hdlen, hpend]
      simp only [hist, Durable.durableRecs, List.append_assoc]
    have hlen : streamLen tw' = streamLen tw + 1 := by
      unfold streamLen
      rw [hhist]
      simp
    have hb : bounds tw' = bounds tw := by
      apply bounds_eq_of
      · rw [hSw]; exact htb
      · rw [hSw]; exact hnam
    have hepoch : epochStart tw' = epochStart tw :=
      epochStart_eq_of_lastEnd hlastEndS
    have hdelS : tw'.w.deleted = tw.w.deleted := by
      rw [hSw]; exact hdel
    have hpre : ∀ (g : Nat) (r' : LogRec), g < streamLen tw →
        (hist tw')[g]? = some r' → (hist tw)[g]? = some r' := by
      intro g r' hg hgr
      rw [hhist] at hgr
      rwa [getElem?_append_of_lt _ _ hg] at hgr
    have hlast : (hist tw')[streamLen tw]? = some ⟨.other, 0⟩ := by
      rw [hhist]
      exact getElem?_append_last _ _
    have hne0 : (⟨.other, 0⟩ : LogRec).kind ≠ .endCheckpoint := by
      decide
    have hnu0 : (⟨.other, 0⟩ : LogRec).kind ≠ .update := by
      decide
    refine ⟨(by rw [hSw]; exact DurableInv.f8_step h.f8 hw), ?_,
      ⟨?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgS, hdelS]
      exact h.goneLen
    · intro e he
      have he' : tw.lastEnd = some e := by
        rw [← hlastEndS]; exact he
      obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e he'
      have hlt : e < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, hk₀⟩
      rw [hhist, getElem?_append_of_lt _ _ hlt]
      exact hr₀
    · intro i r₀ hi hk
      by_cases hlt : i < streamLen tw
      · obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r₀ (hpre i r₀ hlt hi) hk
        exact ⟨e, by rw [hlastEndS]; exact he, hle⟩
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne0
    · constructor
      · intro hn
        have hn' : tw.lastEnd = none := by
          rw [← hlastEndS]; exact hn
        rw [hsnapBeginS]
        exact h.snapBeginLeEnd.1 hn'
      · intro e he
        have he' : tw.lastEnd = some e := by
          rw [← hlastEndS]; exact he
        rw [hsnapBeginS]
        exact h.snapBeginLeEnd.2 e he'
    · intro i r₀ hi hk hge
      by_cases hlt : i < streamLen tw
      · have h2 := h.noEndAfterBegin i r₀ (hpre i r₀ hlt hi) hk
          (by rw [← hsnapBeginS]; exact hge)
        rw [hlastEndS]
        exact h2
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne0
    · -- pendOk: the new snapshot is the frame
      intro B d hpd
      rw [hpendSnapS] at hpd
      have hBd : B = streamLen tw ∧ d = tw.frame := by
        have h2 := Option.some.inj hpd
        exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
      obtain ⟨rfl, rfl⟩ := hBd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        have he' : tw.lastEnd = some e := by
          rw [← hlastEndS]; exact he
        obtain ⟨r₀, hr₀, -⟩ := h.lastEndOk.1 e he'
        exact index_lt_of_getElem?_some hr₀
      · rw [hsnapBeginS]
        exact snapBegin_le_streamLen h
      · rw [hlen]
        omega
      · intro en hen
        obtain ⟨r₀, hr₀, ht₀, -, -⟩ := h.frameOk en hen
        have hlt : en.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, ht₀⟩
        rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · intro en hen T hT
        rw [hb] at hT
        obtain ⟨r₀, hr₀, ht₀, hb₀, -⟩ := h.frameOk en hen
        exact hb₀ T hT
      · intro en hen
        rw [hdelS]
        exact deleted_le_of_frame h hen
      · intro en hen
        rw [hlastBoundS]
        exact h.frameBound en hen
    · -- inflightPend
      intro hi
      rw [hSw, hinf] at hi
      exact absurd hinfl hi
    · intro t T E hi
      rw [hSw, hinf] at hi
      obtain ⟨h1, h2, h3⟩ := h.inflightOk t T E hi
      refine ⟨?_, ?_, ?_⟩
      · rw [hlastBoundS]; exact h1
      · rw [hlastEndS]; exact h2
      · rw [hsnapBeginS]; exact h3
    · rw [hlastBoundS, hsnapBeginS]
      exact h.lastBoundBegin
    · intro p hp
      rw [hfpiS] at hp
      obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp
      have hlt : g < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨g, r₀, ?_, hf₀, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · rw [hepoch]; exact hg₀
    · intro g r₀ hg hk
      by_cases hlt : g < streamLen tw
      · obtain ⟨g', r', hr', hf', hlt', hne'⟩ :=
          h.spanOk g r₀ (hpre g r₀ hlt hg) hk
        have hlt2 : g' < streamLen tw := by
          have := index_lt_of_getElem?_some hr'
          omega
        refine ⟨g', r', ?_, hf', hlt', ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt2]
          exact hr'
        · intro i ri hi hi1 hi2
          have hlti : i < streamLen tw := by omega
          exact hne' i ri (hpre i ri hlti hi) hi1 (by omega)
      · have hg2 : g = streamLen tw := by
          have hlt2 : g < streamLen tw' :=
            index_lt_of_getElem?_some hg
          rw [hlen] at hlt2
          omega
        subst hg2
        rw [hlast] at hg
        cases hg
        exact absurd hk hnu0
    · intro e he
      rw [hframeS] at he
      obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e he
      have hlt : e.2 < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · intro T hT
        rw [hb] at hT
        exact hb₀ T hT
      · rwa [hlandedS]
    · intro e he
      rw [hframeS] at he
      rw [hlastBoundS]
      exact h.frameBound e he
    · intro e he
      rw [hsnapS] at he
      obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk e he
      have hlt : e.2 < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · intro T hT
        rw [hb] at hT
        exact hb₀ T hT
      · rw [hdelS]; exact hd₀
    · intro e he
      rw [hsnapS] at he
      rw [hlastBoundS]
      exact h.snapBound e he
    · intro e he
      rw [hsnapS] at he
      have h2 := h.snapDurable e he
      rw [hdelS, hSw, hdlen]
      exact h2
    · intro T hT
      rw [hb] at hT
      rw [hsnapBeginS]
      exact h.boundsBegin T hT
    · intro T E hn
      have hn' : tw.w.named = some (T, E) := by
        rw [← hnam, ← hSw]; exact hn
      obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ := h.namedOk T E hn'
      have hlt : E < streamLen tw :=
        index_lt_of_getElem?_some hr₀
      refine ⟨r₀, ?_, hk₀, ?_, ?_, ?_⟩
      · rw [hhist, getElem?_append_of_lt _ _ hlt]
        exact hr₀
      · rw [hdelS]; exact hd₀
      · rw [hsnapBeginS]; exact hsb₀
      · intro hl
        rw [hlastEndS] at hl
        rw [hlastBoundS]
        exact hcond₀ hl
    · intro p hp
      rw [htornS] at hp
      have h2 := h.tornOk p hp
      rw [hSw, hpages p]
      exact h2
    · intro e he
      rw [hlandedS] at he
      have h2 := h.landedOk e he
      rw [hgS, hSw, hdlen]
      exact h2
    · intro e he B d hpd
      rw [hpendSnapS] at hpd
      have hBd : B = streamLen tw ∧ d = tw.frame := by
        have h2 := Option.some.inj hpd
        exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
      rw [hframeS] at he
      exact Or.inl (hBd.2 ▸ he)
    · intro i r₀ hi hk
      by_cases hlt : i < streamLen tw
      · have h2 := h.endDurable i r₀ (hpre i r₀ hlt hi) hk
        rw [hdelS, hSw, hdlen]
        exact h2
      · have hi2 : i = streamLen tw := by
          have hlt2 : i < streamLen tw' :=
            index_lt_of_getElem?_some hi
          rw [hlen] at hlt2
          omega
        subst hi2
        rw [hlast] at hi
        cases hi
        exact absurd hk hne0


/-- Completing a checkpoint preserves the invariant:
the End record is appended and flushed, the snapshot
becomes the analysis seed, the epoch memory resets,
and the new bound is at/below every snapshot entry
(the guard) and every carried frame entry (frameSnap
plus the guard). -/
theorem t_inv_step_endCkpt {tw tw' : TState} (h : TInv tw)
    (bound : Nat)
    (hs : tnext tw (.endCkpt bound) = some tw') : TInv tw' := by
  have hstep : tnext tw (.endCkpt bound)
      = match tw.pendingSnap with
        | some (B, d) =>
          if decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2) then
            match wnext tw.w (.endCkpt bound) with
            | some w'' => some
              { { { { { { { tw with w := w'' } with
                  snapDpt := d } with
                snapBegin := B } with
                lastEnd := some (streamLen tw) } with
                lastBound := bound } with
                pendingSnap := none } with
                fpi := [] }
            | none => none
          else none
        | none => none := rfl
  cases hpd : tw.pendingSnap with
  | none =>
    rw [hstep, hpd] at hs
    cases hs
  | some Bd =>
    obtain ⟨B, d⟩ := Bd
    have hstep2 : tnext tw (.endCkpt bound)
        = if decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2) then
            match wnext tw.w (.endCkpt bound) with
            | some w'' => some
              { { { { { { { tw with w := w'' } with
                  snapDpt := d } with
                snapBegin := B } with
                lastEnd := some (streamLen tw) } with
                lastBound := bound } with
                pendingSnap := none } with
                fpi := [] }
            | none => none
          else none := by
      simp only [hstep, hpd]
    rw [hstep2] at hs
    have hguard : bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2 := by
      by_cases hg : bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2
      · exact hg
      · exfalso
        have hd : decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2)
            = false := by
          cases hd : decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2) with
          | false => rfl
          | true => exact absurd (of_decide_eq_true hd) hg
        rw [if_neg (by simp [hd])] at hs
        cases hs
    have hd : decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2)
        = true := by
      cases hd : decide (bound ≤ B ∧ ∀ e ∈ d, bound ≤ e.2) with
      | true => rfl
      | false => exact absurd hguard (of_decide_eq_false hd)
    rw [if_pos hd] at hs
    have hinfl : tw.w.inflight = none := by
      by_cases hi : tw.w.inflight = none
      · exact hi
      · exfalso
        have hnone : wnext tw.w (.endCkpt bound) = none := by
          simp only [DurableInv.wnext, hi, ne_eq,
            not_false_eq_true, ite_true]
        cases hw : wnext tw.w (.endCkpt bound) with
        | none =>
          rw [hw] at hs
          cases hs
        | some w' =>
          rw [hnone] at hw
          cases hw
    cases hw : wnext tw.w (.endCkpt bound) with
    | none =>
      rw [hw] at hs
      cases hs
    | some w' =>
      rw [hw] at hs
      have htw : tw' = { { { { { { { tw with w := w' } with
          snapDpt := d } with
        snapBegin := B } with
        lastEnd := some (streamLen tw) } with
        lastBound := bound } with
        pendingSnap := none } with
        fpi := [] } := (Option.some.inj hs).symm
      have hw' : w' = { tw.w with d := { tw.w.d with
          segs := appendToLast tw.w.d.segs
            (tw.w.d.pending ++ [⟨.endCheckpoint, 0⟩]),
          pending := [] } } := by
        have h1 : Durable.dnext tw.w.d
              (.appendRec ⟨.endCheckpoint, 0⟩)
            = some { tw.w.d with
              pending := tw.w.d.pending
                ++ [⟨.endCheckpoint, 0⟩] } := rfl
        have h2 : Durable.dnext { tw.w.d with
              pending := tw.w.d.pending
                ++ [⟨.endCheckpoint, 0⟩] } .flushLog
            = some { tw.w.d with
              segs := appendToLast tw.w.d.segs
                (tw.w.d.pending ++ [⟨.endCheckpoint, 0⟩]),
              pending := [] } := by
          simp [Durable.dnext]
        have h3 : wnext tw.w (.endCkpt bound)
            = some { tw.w with d := { tw.w.d with
              segs := appendToLast tw.w.d.segs
                (tw.w.d.pending ++ [⟨.endCheckpoint, 0⟩]),
              pending := [] } } := by
          simp only [DurableInv.wnext, hinfl, h1, h2, ite_true,
            ne_eq, eq_self_iff_true, not_true_eq_false, ite_false]
        rw [h3] at hw
        exact (Option.some.inj hw).symm
      have hpend' : w'.d.pending = [] := by rw [hw']
      have hsegs' : w'.d.segs = appendToLast tw.w.d.segs
          (tw.w.d.pending ++ [⟨.endCheckpoint, 0⟩]) := by rw [hw']
      have hp2 : w'.d.pages = tw.w.d.pages := by rw [hw']
      have hpages : ∀ q, pageState w'.d q
          = pageState tw.w.d q := by
        intro q
        show Model.alookup w'.d.pages q
            = Model.alookup tw.w.d.pages q
        rw [hp2]
      have hdel : w'.deleted = tw.w.deleted := by rw [hw']
      have hinf : w'.inflight = tw.w.inflight := by rw [hw']
      have hnam : w'.named = tw.w.named := by rw [hw']
      have htb : w'.truncBound = tw.w.truncBound := by rw [hw']
      have hSw : tw'.w = w' := by rw [htw]
      have hgS : tw'.gone = tw.gone := by rw [htw]
      have htornS : tw'.torn = tw.torn := by rw [htw]
      have hlandedS : tw'.landed = tw.landed := by rw [htw]
      have hframeS : tw'.frame = tw.frame := by rw [htw]
      have hfpiS : tw'.fpi = [] := by rw [htw]
      have hsnapS : tw'.snapDpt = d := by rw [htw]
      have hsnapBeginS : tw'.snapBegin = B := by rw [htw]
      have hlastEndS : tw'.lastEnd = some (streamLen tw) := by
        rw [htw]
      have hlastBoundS : tw'.lastBound = bound := by rw [htw]
      have hpendSnapS : tw'.pendingSnap = none := by rw [htw]
      have hdelS : tw'.w.deleted = tw.w.deleted := by
        rw [hSw]; exact hdel
      have hb : bounds tw' = bounds tw := by
        apply bounds_eq_of
        · rw [hSw]; exact htb
        · rw [hSw]; exact hnam
      have hhist : hist tw' = hist tw ++ [⟨.endCheckpoint, 0⟩] := by
        rw [htw]
        show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
            = hist tw ++ [⟨.endCheckpoint, 0⟩]
        rw [hpend', List.append_nil]
        have hd2 : durableRecs w'.d
            = durableRecs tw.w.d
              ++ (tw.w.d.pending ++ [⟨.endCheckpoint, 0⟩]) := by
          unfold Durable.durableRecs
          rw [hsegs', DurableInv.appendToLast_flatten]
        rw [hd2]
        simp only [hist, Durable.durableRecs, List.append_assoc]
      have hlen : streamLen tw' = streamLen tw + 1 := by
        unfold streamLen
        rw [hhist]
        simp
      have hlast : (hist tw')[streamLen tw]?
          = some ⟨.endCheckpoint, 0⟩ := by
        rw [hhist]
        exact getElem?_append_last _ _
      have hpre : ∀ (g : Nat) (r' : LogRec), g < streamLen tw →
          (hist tw')[g]? = some r' → (hist tw)[g]? = some r' := by
        intro g r' hg hgr
        rw [hhist] at hgr
        rwa [getElem?_append_of_lt _ _ hg] at hgr
      have hcut : tw'.w.deleted + (durableRecs tw'.w.d).length
          = streamLen tw + 1 := by
        have h1 := streamLen_eq tw'
        have h2 : tw'.w.d.pending = [] := by
          rw [hSw]; exact hpend'
        have h2' : tw'.w.d.pending.length = 0 := by
          rw [h2]; rfl
        have h3 : tw'.gone.length = tw'.w.deleted := by
          rw [hgS, hdelS]; exact h.goneLen
        omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.pendOk B d hpd
      refine ⟨(by rw [hSw]; exact DurableInv.f8_step h.f8 hw), ?_,
        ⟨?_, ?_⟩, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgS, hdelS]
        exact h.goneLen
      · intro e he
        rw [hlastEndS] at he
        have hE : e = streamLen tw := (Option.some.inj he).symm
        subst hE
        exact ⟨⟨.endCheckpoint, 0⟩, hlast, rfl⟩
      · intro i r₀ hi hk
        refine ⟨streamLen tw, hlastEndS, ?_⟩
        have hlt : i < streamLen tw' :=
          index_lt_of_getElem?_some hi
        rw [hlen] at hlt
        omega
      · constructor
        · intro hn
          rw [hlastEndS] at hn
          cases hn
        · intro e he
          rw [hlastEndS] at he
          have hE : e = streamLen tw := (Option.some.inj he).symm
          subst hE
          rw [hsnapBeginS]
          exact c3
      · intro i r₀ hi hk hge
        rw [hsnapBeginS] at hge
        by_cases hlt : i < streamLen tw
        · exfalso
          obtain ⟨e, he, hle⟩ :=
            h.lastEndOk.2 i r₀ (hpre i r₀ hlt hi) hk
          have h2 := c1 e he
          omega
        · have hi2 : i = streamLen tw := by
            have hlt2 : i < streamLen tw' :=
              index_lt_of_getElem?_some hi
            rw [hlen] at hlt2
            omega
          rw [hlastEndS, ← hi2]
      · intro B' d' hpd'
        rw [hpendSnapS] at hpd'
        cases hpd'
      · intro _
        exact hpendSnapS
      · intro t T E hi
        rw [hSw, hinf, hinfl] at hi
        cases hi
      · rw [hlastBoundS, hsnapBeginS]
        exact hguard.1
      · intro p hp
        rw [hfpiS] at hp
        cases hp
      · intro g r₀ hg hk
        by_cases hlt : g < streamLen tw
        · obtain ⟨g', r', hr', hf', hlt', hne'⟩ :=
            h.spanOk g r₀ (hpre g r₀ hlt hg) hk
          have hlt2 : g' < streamLen tw := by
            have := index_lt_of_getElem?_some hr'
            omega
          refine ⟨g', r', ?_, hf', hlt', ?_⟩
          · rw [hhist, getElem?_append_of_lt _ _ hlt2]
            exact hr'
          · intro i ri hi hi1 hi2
            have hlti : i < streamLen tw := by omega
            exact hne' i ri (hpre i ri hlti hi) hi1 (by omega)
        · have hg2 : g = streamLen tw := by
            have hlt2 : g < streamLen tw' :=
              index_lt_of_getElem?_some hg
            rw [hlen] at hlt2
            omega
          subst hg2
          rw [hlast] at hg
          cases hg
          exact absurd hk (by decide)
      · intro e he
        rw [hframeS] at he
        obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e he
        have hlt : e.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt]
          exact hr₀
        · intro T hT
          rw [hb] at hT
          exact hb₀ T hT
        · rwa [hlandedS]
      · intro e he
        rw [hframeS] at he
        rw [hlastBoundS]
        cases h.frameSnap e he B d hpd with
        | inl h1 => exact hguard.2 e h1
        | inr h2 => omega
      · intro e he
        rw [hsnapS] at he
        obtain ⟨r₀, hr₀, ht₀⟩ := c4 e he
        have hlt : e.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, ht₀, ?_, ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt]
          exact hr₀
        · intro T hT
          rw [hb] at hT
          exact c5 e he T hT
        · rw [hdelS]; exact c6 e he
      · intro e he
        rw [hsnapS] at he
        rw [hlastBoundS]
        exact hguard.2 e he
      · intro e he
        rw [hsnapS] at he
        obtain ⟨r₀, hr₀, -⟩ := c4 e he
        have hlt : e.2 < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        omega
      · intro T hT
        rw [hb] at hT
        rw [hsnapBeginS]
        have h2 := h.boundsBegin T hT
        omega
      · intro T E hn
        have hn' : tw.w.named = some (T, E) := by
          rw [← hnam, ← hSw]; exact hn
        obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
          h.namedOk T E hn'
        have hlt : E < streamLen tw :=
          index_lt_of_getElem?_some hr₀
        refine ⟨r₀, ?_, hk₀, ?_, ?_, ?_⟩
        · rw [hhist, getElem?_append_of_lt _ _ hlt]
          exact hr₀
        · rw [hdelS]; exact hd₀
        · rw [hsnapBeginS]
          omega
        · intro hl
          rw [hlastEndS] at hl
          have hE : E = streamLen tw := (Option.some.inj hl).symm
          exfalso
          omega
      · intro p hp
        rw [htornS] at hp
        have h2 := h.tornOk p hp
        rw [hSw, hpages p]
        exact h2
      · intro e he
        rw [hlandedS] at he
        have h2 := h.landedOk e he
        have h3 := streamLen_eq tw
        have h4 : tw'.gone.length + (durableRecs tw'.w.d).length
            = streamLen tw + 1 := by
          have h5 : tw'.gone.length = tw'.w.deleted := by
            rw [hgS, hdelS]; exact h.goneLen
          rw [h5]
          exact hcut
        rw [h4]
        omega
      · intro e he B' d' hpd'
        rw [hpendSnapS] at hpd'
        cases hpd'
      · intro i r₀ hi hk
        rw [hcut]
        by_cases hlt : i < streamLen tw
        · have h2 := h.endDurable i r₀ (hpre i r₀ hlt hi) hk
          have h3 := streamLen_eq tw
          have hgl : tw.gone.length = tw.w.deleted := h.goneLen
          omega
        · have hi2 : i = streamLen tw := by
            have hlt2 : i < streamLen tw' :=
              index_lt_of_getElem?_some hi
            rw [hlen] at hlt2
            omega
          omega


/-- The common tail of a publish step: given the
WState successor's shape and the in-flight facts, the
invariant transfers (the history is unchanged; only
the meta copies and the in-flight slot move). -/
theorem publish_tail {tw : TState} (h : TInv tw)
    {m : Meta} {role : Option (Nat × Nat)} {d' : DurableState}
    {w' : WState}
    (hw : wnext tw.w (.publish m role) = some w')
    (hw' : w' = { { tw.w with d := d' } with
      inflight := some (publishTarget tw.w.d, role) })
    (hd2 : Durable.dnext tw.w.d (.publishMeta m) = some d')
    (hps : tw.pendingSnap = none)
    (hinflOk' : ∀ t T E, w'.inflight = some (t, some (T, E)) →
      T = tw.lastBound ∧ tw.lastEnd = some E ∧ T ≤ tw.snapBegin) :
    TInv { tw with w := w' } := by
  have hfac := DurableInv.dnext_publishMeta_state_eq _ _ _ hd2
  have hsegs : w'.d.segs = tw.w.d.segs := by
    rw [hw']
    show d'.segs = tw.w.d.segs
    exact hfac.1
  have hpend : w'.d.pending = tw.w.d.pending := by
    rw [hw']
    show d'.pending = tw.w.d.pending
    exact hfac.2.1
  have hpages : ∀ q, pageState w'.d q
      = pageState tw.w.d q := by
    intro q
    have hp : w'.d.pages = tw.w.d.pages := by
      rw [hw']
      show d'.pages = tw.w.d.pages
      exact hfac.2.2
    show Model.alookup w'.d.pages q
        = Model.alookup tw.w.d.pages q
    rw [hp]
  have hdel : w'.deleted = tw.w.deleted := by rw [hw']
  have hnam : w'.named = tw.w.named := by rw [hw']
  have htb : w'.truncBound = tw.w.truncBound := by rw [hw']
  have hdlen : durableRecs w'.d = durableRecs tw.w.d := by
    unfold Durable.durableRecs
    rw [hsegs]
  have hhist : hist { tw with w := w' } = hist tw := by
    show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
        = hist tw
    simp only [hdlen, hpend, hist]
  have hb : bounds { tw with w := w' } = bounds tw :=
    bounds_eq_of htb hnam
  have hstr : streamLen { tw with w := w' } = streamLen tw := by
    unfold streamLen
    rw [hhist]
  have hepoch : epochStart { tw with w := w' } = epochStart tw :=
    epochStart_eq_of_lastEnd rfl
  refine ⟨DurableInv.f8_step h.f8 hw, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show tw.gone.length = w'.deleted
    rw [hdel]
    exact h.goneLen
  · intro e he
    obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e he
    exact ⟨r₀, by rw [hhist]; exact hr₀, hk₀⟩
  · intro i r₀ hi hk
    rw [hhist] at hi
    obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r₀ hi hk
    exact ⟨e, he, hle⟩
  · exact h.snapBeginLeEnd
  · intro i r₀ hi hk hge
    rw [hhist] at hi
    exact h.noEndAfterBegin i r₀ hi hk hge
  · intro B d hpd
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.pendOk B d hpd
    refine ⟨c1, c2, ?_, ?_, ?_, ?_, c7⟩
    · rw [hstr]; exact c3
    · intro en hen
      obtain ⟨r₀, hr₀, ht₀⟩ := c4 en hen
      exact ⟨r₀, by rw [hhist]; exact hr₀, ht₀⟩
    · intro en hen T hT
      rw [hb] at hT
      exact c5 en hen T hT
    · intro en hen
      show w'.deleted ≤ en.2
      rw [hdel]; exact c6 en hen
  · intro _
    exact hps
  · exact hinflOk'
  · exact h.lastBoundBegin
  · intro p hp
    obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp
    exact ⟨g, r₀, by rw [hhist]; exact hr₀, hf₀,
      by rw [hepoch]; exact hg₀⟩
  · intro g r₀ hg hk
    rw [hhist] at hg
    obtain ⟨g', r', hr', hf', hlt', hne'⟩ := h.spanOk g r₀ hg hk
    refine ⟨g', r', by rw [hhist]; exact hr', hf', hlt', ?_⟩
    intro i ri hi hi1 hi2
    rw [hhist] at hi
    exact hne' i ri hi hi1 hi2
  · intro e he
    obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e he
    refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, hl₀⟩
    intro T hT
    rw [hb] at hT
    exact hb₀ T hT
  · intro e he
    exact h.frameBound e he
  · intro e he
    obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk e he
    refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, ?_⟩
    · intro T hT
      rw [hb] at hT
      exact hb₀ T hT
    · show w'.deleted ≤ e.2
      rw [hdel]; exact hd₀
  · intro e he
    exact h.snapBound e he
  · intro e he
    have h2 := h.snapDurable e he
    show e.2 < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2
  · intro T hT
    rw [hb] at hT
    exact h.boundsBegin T hT
  · intro T E hn
    have hn' : tw.w.named = some (T, E) := by
      rw [← hnam]
      exact hn
    obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ := h.namedOk T E hn'
    exact ⟨r₀, by rw [hhist]; exact hr₀, hk₀,
      by show w'.deleted ≤ E; rw [hdel]; exact hd₀, hsb₀, hcond₀⟩
  · intro p hp
    have h2 := h.tornOk p hp
    show (pageState w'.d p).isSome = true
    rw [hpages p]
    exact h2
  · intro e he
    have h2 := h.landedOk e he
    show e.2 ≤ tw.gone.length + (durableRecs w'.d).length
    rw [hdlen]
    exact h2
  · intro e he B d hpd
    exact h.frameSnap e he B d hpd
  · intro i r₀ hi hk
    rw [hhist] at hi
    have h2 := h.endDurable i r₀ hi hk
    show i < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2

/-- Starting a publish preserves the invariant: the
pending snapshot must be clear (the sequential
protocol), and a licensing publish names the last
completed checkpoint (the guard), which is exactly
what the new in-flight facts record. -/
theorem t_inv_step_publish {tw tw' : TState} (h : TInv tw)
    (m : Meta) (role : Option (Nat × Nat))
    (hs : tnext tw (.publish m role) = some tw') : TInv tw' := by
  have hps : tw.pendingSnap = none := by
    by_cases hp : tw.pendingSnap = none
    · exact hp
    · exfalso
      have hnone : tnext tw (.publish m role) = none := by
        have hd : decide (tw.pendingSnap = none) = false := by
          cases hd : decide (tw.pendingSnap = none) with
          | false => rfl
          | true => exact absurd (of_decide_eq_true hd) hp
        simp [tnext, hd]
      rw [hnone] at hs
      cases hs
  have hdT : decide (tw.pendingSnap = none) = true := by
    cases hd : decide (tw.pendingSnap = none) with
    | true => rfl
    | false => exact absurd hps (of_decide_eq_false hd)
  cases role with
  | none =>
    have hstep : tnext tw (.publish m none)
        = if decide (tw.pendingSnap = none) then
            match wnext tw.w (.publish m none) with
            | some w'' => some { tw with w := w'' }
            | none => none
          else none := rfl
    rw [hstep, if_pos hdT] at hs
    cases hw : wnext tw.w (.publish m none) with
    | none =>
      rw [hw] at hs
      cases hs
    | some w' =>
      rw [hw] at hs
      have htw : tw' = { tw with w := w' } :=
        (Option.some.inj hs).symm
      cases hd2 : Durable.dnext tw.w.d (.publishMeta m) with
      | none =>
        exfalso
        have hnone : wnext tw.w (.publish m none) = none := by
          simp [DurableInv.wnext, hd2]
        rw [hnone] at hw
        cases hw
      | some d' =>
        have hw' : w' = { { tw.w with d := d' } with
            inflight := some (publishTarget tw.w.d, none) } := by
          have h2 := hw
          simp only [DurableInv.wnext, hd2] at h2
          exact (Option.some.inj h2).symm
        have hinflOk' : ∀ t T E,
            w'.inflight = some (t, some (T, E)) →
            T = tw.lastBound ∧ tw.lastEnd = some E
              ∧ T ≤ tw.snapBegin := by
          intro t T E hi
          have hinf2 : w'.inflight
              = some (publishTarget tw.w.d, none) := by
            rw [hw']
          rw [hinf2] at hi
          have h2 := Option.some.inj hi
          have h3 := Prod.mk.inj h2
          cases h3.2
        have hres := publish_tail h hw hw' hd2 hps hinflOk'
        rwa [← htw] at hres
  | some TE =>
    obtain ⟨T, E⟩ := TE
    have hguardT : T = tw.lastBound ∧ tw.lastEnd = some E := by
      by_cases hg : T = tw.lastBound ∧ tw.lastEnd = some E
      · exact hg
      · exfalso
        have hnone : tnext tw (.publish m (some (T, E)))
            = none := by
          have hd2 : decide (T = tw.lastBound
              ∧ tw.lastEnd = some E) = false := by
            cases hd2 : decide (T = tw.lastBound
                ∧ tw.lastEnd = some E) with
            | false => rfl
            | true => exact absurd (of_decide_eq_true hd2) hg
          simp [tnext, hdT, hd2]
        rw [hnone] at hs
        cases hs
    have hstep : tnext tw (.publish m (some (T, E)))
        = if decide (tw.pendingSnap = none) then
            if decide (T = tw.lastBound
                ∧ tw.lastEnd = some E) then
              match wnext tw.w (.publish m (some (T, E))) with
              | some w'' => some { tw with w := w'' }
              | none => none
            else none
          else none := rfl
    have hd2T : decide (T = tw.lastBound
        ∧ tw.lastEnd = some E) = true := by
      cases hd2 : decide (T = tw.lastBound
          ∧ tw.lastEnd = some E) with
      | true => rfl
      | false => exact absurd hguardT (of_decide_eq_false hd2)
    rw [hstep, if_pos hdT, if_pos hd2T] at hs
    cases hw : wnext tw.w (.publish m (some (T, E))) with
    | none =>
      rw [hw] at hs
      cases hs
    | some w' =>
      rw [hw] at hs
      have htw : tw' = { tw with w := w' } :=
        (Option.some.inj hs).symm
      by_cases hg2 : T ≤ E ∧ endAt tw.w E = true
          ∧ m.ckpt = some (E - tw.w.deleted)
      · cases hd3 : Durable.dnext tw.w.d (.publishMeta m) with
        | none =>
          exfalso
          have hnone : wnext tw.w (.publish m (some (T, E)))
              = none := by
            simp [DurableInv.wnext, hd3, hg2]
          rw [hnone] at hw
          cases hw
        | some d' =>
          have hw' : w' = { { tw.w with d := d' } with
              inflight := some (publishTarget tw.w.d,
                some (T, E)) } := by
            have h2 := hw
            simp only [DurableInv.wnext, hd3, hg2, ite_true] at h2
            exact (Option.some.inj h2).symm
          have hinflOk' : ∀ t T' E',
              w'.inflight = some (t, some (T', E')) →
              T' = tw.lastBound ∧ tw.lastEnd = some E'
                ∧ T' ≤ tw.snapBegin := by
            intro t T' E' hi
            have hinf2 : w'.inflight
                = some (publishTarget tw.w.d, some (T, E)) := by
              rw [hw']
            rw [hinf2] at hi
            have h2 := Option.some.inj hi
            have h3 := Prod.mk.inj h2
            have h4 : (T, E) = (T', E') := Option.some.inj h3.2
            have h5 := Prod.mk.inj h4
            obtain ⟨rfl, rfl⟩ := h5
            exact ⟨hguardT.1, hguardT.2,
              by rw [hguardT.1]; exact h.lastBoundBegin⟩
          have hres := publish_tail h hw hw' hd3 hps hinflOk'
          rwa [← htw] at hres
      · exfalso
        have hnone : wnext tw.w (.publish m (some (T, E)))
            = none := by
          simp [DurableInv.wnext, hg2]
        rw [hnone] at hw
        cases hw


/-- An `endPublish` durable step changes only the
meta copies: segments, pending, and pages are
unchanged. -/
theorem dnext_endPublish_facts {d d' : DurableState}
    (hs : Durable.dnext d .endPublish = some d') :
    d'.segs = d.segs ∧ d'.pending = d.pending
      ∧ d'.pages = d.pages := by
  cases hcA : d.metaA with
  | publishing old m =>
    have h2 : Durable.dnext d .endPublish
        = some { d with metaA := .intact m } := by
      simp [Durable.dnext, hcA]
    rw [h2] at hs
    have hd : d' = { d with metaA := .intact m } :=
      (Option.some.inj hs).symm
    subst hd
    exact ⟨rfl, rfl, rfl⟩
  | _ =>
    cases hcB : d.metaB with
    | publishing old m =>
      have h2 : Durable.dnext d .endPublish
          = some { d with metaB := .intact m } := by
        simp [Durable.dnext, hcA, hcB]
      rw [h2] at hs
      have hd : d' = { d with metaB := .intact m } :=
        (Option.some.inj hs).symm
      subst hd
      exact ⟨rfl, rfl, rfl⟩
    | _ =>
      exfalso
      have h2 : Durable.dnext d .endPublish = none := by
        simp [Durable.dnext, hcA, hcB]
      rw [h2] at hs
      cases hs

/-- The common tail of an endPublish step: the
in-flight publish lands — the in-flight slot clears,
and (for a licensing publish) the named checkpoint
becomes the in-flight one, whose facts the invariant
already carries.  Bounds gain at most that
checkpoint's bound, which every carried entry
already dominates. -/
theorem endPublish_tail {tw : TState} (h : TInv tw)
    {t : Nat} {role : Option (Nat × Nat)} {d' : DurableState}
    {w' : WState}
    (hw : wnext tw.w .endPublish = some w')
    (hw' : w' = { (landPublish tw.w t role) with d := d' })
    (hd' : d'.segs = tw.w.d.segs ∧ d'.pending = tw.w.d.pending
      ∧ d'.pages = tw.w.d.pages)
    (hinfl : tw.w.inflight = some (t, role)) :
    TInv { tw with w := w' } := by
  have hsegs : w'.d.segs = tw.w.d.segs := by
    rw [hw']
    show d'.segs = tw.w.d.segs
    exact hd'.1
  have hpend : w'.d.pending = tw.w.d.pending := by
    rw [hw']
    show d'.pending = tw.w.d.pending
    exact hd'.2.1
  have hpages : ∀ q, pageState w'.d q
      = pageState tw.w.d q := by
    intro q
    have hp : w'.d.pages = tw.w.d.pages := by
      rw [hw']
      show d'.pages = tw.w.d.pages
      exact hd'.2.2
    show Model.alookup w'.d.pages q
        = Model.alookup tw.w.d.pages q
    rw [hp]
  have hdel : w'.deleted = tw.w.deleted := by
    rw [hw']
    show (landPublish tw.w t role).deleted = tw.w.deleted
    cases role with
    | none => rfl
    | some TE => rfl
  have htb : w'.truncBound = tw.w.truncBound := by
    rw [hw']
    show (landPublish tw.w t role).truncBound = tw.w.truncBound
    cases role with
    | none => rfl
    | some TE => rfl
  have hinfl' : w'.inflight = none := by
    rw [hw']
    show (landPublish tw.w t role).inflight = none
    cases role with
    | none => rfl
    | some TE => rfl
  have hdlen : durableRecs w'.d = durableRecs tw.w.d := by
    unfold Durable.durableRecs
    rw [hsegs]
  have hhist : hist { tw with w := w' } = hist tw := by
    show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
        = hist tw
    simp only [hdlen, hpend, hist]
  have hstr : streamLen { tw with w := w' } = streamLen tw := by
    unfold streamLen
    rw [hhist]
  have hepoch : epochStart { tw with w := w' } = epochStart tw :=
    epochStart_eq_of_lastEnd rfl
  have hbmem : ∀ Tb ∈ bounds { tw with w := w' },
      Tb ∈ bounds tw ∨ ∃ T₀ E₀, role = some (T₀, E₀)
        ∧ Tb = T₀ ∧ T₀ = tw.lastBound ∧ T₀ ≤ tw.snapBegin := by
    intro Tb hTb
    have hTb' : Tb ∈ w'.truncBound.toList
        ++ (w'.named.map Prod.fst).toList := hTb
    rw [htb] at hTb'
    cases List.mem_append.mp hTb' with
    | inl h1 =>
      exact Or.inl (List.mem_append_left _ h1)
    | inr h2 =>
      cases hrole : role with
      | none =>
        have e1 : w'.named = tw.w.named := by
          simp only [hw', hrole, DurableInv.landPublish]
        rw [e1] at h2
        exact Or.inl (List.mem_append_right _ h2)
      | some TE =>
        obtain ⟨T₀, E₀⟩ := TE
        have e1 : w'.named = some (T₀, E₀) := by
          simp only [hw', hrole, DurableInv.landPublish]
        rw [e1] at h2
        have hTb2 : Tb = T₀ := by
          simpa using h2
        rw [hrole] at hinfl
        obtain ⟨h1, -, h3'⟩ := h.inflightOk t T₀ E₀ hinfl
        exact Or.inr ⟨T₀, E₀, rfl, hTb2, h1, h3'⟩
  have hnamedOk : ∀ T E, w'.named = some (T, E) →
      (∃ r, (hist tw)[E]? = some r ∧ r.kind = .endCheckpoint)
      ∧ tw.w.deleted ≤ E ∧ T ≤ tw.snapBegin
      ∧ (tw.lastEnd = some E → T = tw.lastBound) := by
    intro T E hn
    cases hrole : role with
    | none =>
      have e1 : w'.named = tw.w.named := by
        simp only [hw', hrole, DurableInv.landPublish]
      rw [e1] at hn
      obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
        h.namedOk T E hn
      exact ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩
    | some TE =>
      obtain ⟨T₀, E₀⟩ := TE
      have e1 : w'.named = some (T₀, E₀) := by
        simp only [hw', hrole, DurableInv.landPublish]
      rw [e1] at hn
      have hTE : (T, E) = (T₀, E₀) := (Option.some.inj hn).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTE
      rw [hrole] at hinfl
      obtain ⟨h1, h2, h3⟩ := h.inflightOk t T E hinfl
      obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 E h2
      have hdelE : tw.w.deleted ≤ E :=
        (DurableInv.endAt_spec _ _
          (h.f8.inflightEndOk t T E hinfl).2).1
      exact ⟨⟨r₀, hr₀, hk₀⟩, hdelE, h3, fun _ => h1⟩
  refine ⟨DurableInv.f8_step h.f8 hw, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show tw.gone.length = w'.deleted
    rw [hdel]
    exact h.goneLen
  · intro e he
    obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e he
    exact ⟨r₀, by rw [hhist]; exact hr₀, hk₀⟩
  · intro i r₀ hi hk
    rw [hhist] at hi
    obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r₀ hi hk
    exact ⟨e, he, hle⟩
  · exact h.snapBeginLeEnd
  · intro i r₀ hi hk hge
    rw [hhist] at hi
    exact h.noEndAfterBegin i r₀ hi hk hge
  · intro B d hpd
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.pendOk B d hpd
    refine ⟨c1, c2, ?_, ?_, ?_, ?_, c7⟩
    · rw [hstr]; exact c3
    · intro en hen
      obtain ⟨r₀, hr₀, ht₀⟩ := c4 en hen
      exact ⟨r₀, by rw [hhist]; exact hr₀, ht₀⟩
    · intro en hen Tb hTb
      cases hbmem Tb hTb with
      | inl h1 => exact c5 en hen Tb h1
      | inr h2 =>
        obtain ⟨T₀, E₀, -, rfl, h1, -⟩ := h2
        rw [h1]
        exact c7 en hen
    · intro en hen
      show w'.deleted ≤ en.2
      rw [hdel]; exact c6 en hen
  · intro hi
    exact absurd hinfl' hi
  · intro t' T E hi
    rw [hinfl'] at hi
    cases hi
  · exact h.lastBoundBegin
  · intro p hp
    obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp
    exact ⟨g, r₀, by rw [hhist]; exact hr₀, hf₀,
      by rw [hepoch]; exact hg₀⟩
  · intro g r₀ hg hk
    rw [hhist] at hg
    obtain ⟨g', r', hr', hf', hlt', hne'⟩ := h.spanOk g r₀ hg hk
    refine ⟨g', r', by rw [hhist]; exact hr', hf', hlt', ?_⟩
    intro i ri hi hi1 hi2
    rw [hhist] at hi
    exact hne' i ri hi hi1 hi2
  · intro e he
    obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk e he
    refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, hl₀⟩
    intro Tb hTb
    cases hbmem Tb hTb with
    | inl h1 => exact hb₀ Tb h1
    | inr h2 =>
      obtain ⟨T₀, E₀, -, rfl, h1, -⟩ := h2
      rw [h1]
      exact h.frameBound e he
  · intro e he
    exact h.frameBound e he
  · intro e he
    obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk e he
    refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, ?_⟩
    · intro Tb hTb
      cases hbmem Tb hTb with
      | inl h1 => exact hb₀ Tb h1
      | inr h2 =>
        obtain ⟨T₀, E₀, -, rfl, h1, -⟩ := h2
        rw [h1]
        exact h.snapBound e he
    · show w'.deleted ≤ e.2
      rw [hdel]; exact hd₀
  · intro e he
    exact h.snapBound e he
  · intro e he
    have h2 := h.snapDurable e he
    show e.2 < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2
  · intro Tb hTb
    cases hbmem Tb hTb with
    | inl h1 => exact h.boundsBegin Tb h1
    | inr h2 =>
      obtain ⟨T₀, E₀, -, rfl, -, h3'⟩ := h2
      exact h3'
  · intro T E hn
    have hn' : w'.named = some (T, E) := hn
    obtain ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩ :=
      hnamedOk T E hn'
    exact ⟨r₀, by rw [hhist]; exact hr₀, hk₀,
      by show w'.deleted ≤ E; rw [hdel]; exact hd₀, hsb₀, hcond₀⟩
  · intro p hp
    have h2 := h.tornOk p hp
    show (pageState w'.d p).isSome = true
    rw [hpages p]
    exact h2
  · intro e he
    have h2 := h.landedOk e he
    show e.2 ≤ tw.gone.length + (durableRecs w'.d).length
    rw [hdlen]
    exact h2
  · intro e he B d hpd
    exact h.frameSnap e he B d hpd
  · intro i r₀ hi hk
    rw [hhist] at hi
    have h2 := h.endDurable i r₀ hi hk
    show i < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2

/-- Landing a publish preserves the invariant. -/
theorem t_inv_step_endPublish {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .endPublish = some tw') : TInv tw' := by
  have hstep : tnext tw .endPublish
      = match wnext tw.w .endPublish with
        | some w'' => some { tw with w := w'' }
        | none => none := rfl
  cases hinfl : tw.w.inflight with
  | none =>
    exfalso
    have hnone : wnext tw.w .endPublish = none := by
      cases hd : Durable.dnext tw.w.d .endPublish with
      | none => simp [DurableInv.wnext, hd, hinfl]
      | some d' => simp [DurableInv.wnext, hd, hinfl]
    rw [hstep, hnone] at hs
    cases hs
  | some tr =>
    obtain ⟨t, role⟩ := tr
    cases hd' : Durable.dnext tw.w.d .endPublish with
    | none =>
      exfalso
      have hnone : wnext tw.w .endPublish = none := by
        simp [DurableInv.wnext, hd', hinfl]
      rw [hstep, hnone] at hs
      cases hs
    | some d' =>
      cases hw : wnext tw.w .endPublish with
      | none =>
        rw [hstep, hw] at hs
        cases hs
      | some w' =>
        rw [hstep, hw] at hs
        have htw : tw' = { tw with w := w' } :=
          (Option.some.inj hs).symm
        have hw' : w' = { (landPublish tw.w t role)
            with d := d' } := by
          have h2 := hw
          simp only [DurableInv.wnext, hd', hinfl] at h2
          exact (Option.some.inj h2).symm
        have hres := endPublish_tail h hw hw'
          (dnext_endPublish_facts hd') hinfl
        rwa [← htw] at hres


/-- Indexing into the left factor of an append below its
length. -/
theorem getElem?_append_left_of_lt {α : Type} (l₁ l₂ : List α)
    {i : Nat} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]? = l₁[i]? := by
  rw [List.getElem?_append]
  simp [hi]

/-- A durable crash step changes only the pending list
(dropped), the meta copies (resolved), and the pages
(resolved); the segments are untouched. -/
theorem dnext_crash_facts {d d' : DurableState}
    {metaRes : MetaRes} {pageRes : List (Nat × PageRes)}
    (hs : Durable.dnext d (.crash metaRes pageRes) = some d') :
    d'.segs = d.segs ∧ d'.pending = []
      ∧ d'.pages = resolvePages pageRes d.pages := by
  have h2 : Durable.dnext d (.crash metaRes pageRes)
      = some { d with
        pending := [],
        metaA := resolveMeta metaRes d.metaA,
        metaB := resolveMeta metaRes d.metaB,
        pages := resolvePages pageRes d.pages } := rfl
  rw [h2] at hs
  have hd : d' = { d with
      pending := [],
      metaA := resolveMeta metaRes d.metaA,
      metaB := resolveMeta metaRes d.metaB,
      pages := resolvePages pageRes d.pages } :=
    (Option.some.inj hs).symm
  subst hd
  exact ⟨rfl, rfl, rfl⟩

/-- A torn page is in the tear list, so the augmented
resolution list resolves it landed. -/
theorem alookup_tear_landed {tear : List Nat}
    {pageRes : List (Nat × PageRes)} {p : Nat}
    (hp : p ∈ tear) :
    Model.alookup
        (tear.map (fun q => (q, PageRes.landed)) ++ pageRes) p
      = some PageRes.landed := by
  induction tear with
  | nil => cases hp
  | cons a tear ih =>
    cases List.mem_cons.mp hp with
    | inl h =>
      subst h
      simp [Model.alookup]
    | inr h =>
      have ih' := ih h
      by_cases hpa : a = p
      · subst hpa
        simp [Model.alookup]
      · simp [Model.alookup, hpa, ih']

/-- `resolvePage` preserves the page id. -/
theorem resolvePage_fst {res : List (Nat × PageRes)}
    {e e' : Nat × PageDurable}
    (h : resolvePage res e = some e') : e'.1 = e.1 := by
  cases e with
  | mk q v =>
    cases v with
    | stable s =>
      have h2 : resolvePage res (q, .stable s)
          = some (q, .stable s) := rfl
      rw [h2] at h
      have h3 : e' = (q, .stable s) := (Option.some.inj h).symm
      rw [h3]
    | writing o ns =>
      cases hal : Model.alookup res q with
      | some r =>
        cases r with
        | landed =>
          have h2 : resolvePage res (q, .writing o ns)
              = some (q, .stable ns) := by
            simp [resolvePage, hal]
          rw [h2] at h
          have h3 : e' = (q, .stable ns) :=
            (Option.some.inj h).symm
          rw [h3]
        | absent =>
          cases o with
          | some oo =>
            have h2 : resolvePage res (q, .writing (some oo) ns)
                = some (q, .stable oo) := by
              simp [resolvePage, hal]
            rw [h2] at h
            have h3 : e' = (q, .stable oo) :=
              (Option.some.inj h).symm
            rw [h3]
          | none =>
            have h2 : resolvePage res (q, .writing none ns)
                = none := by
              simp [resolvePage, hal]
            rw [h2] at h
            cases h
      | none =>
        cases o with
        | some oo =>
          have h2 : resolvePage res (q, .writing (some oo) ns)
              = some (q, .stable oo) := by
            simp [resolvePage, hal]
          rw [h2] at h
          have h3 : e' = (q, .stable oo) :=
            (Option.some.inj h).symm
          rw [h3]
        | none =>
          have h2 : resolvePage res (q, .writing none ns)
              = none := by
            simp [resolvePage, hal]
          rw [h2] at h
          cases h

/-- A page that is mid-write-back with stamp `new` and
whose resolution is `landed` reads back as the stable
`new` image after a crash resolution. -/
theorem alookup_resolvePages_of_writing
    {ps : List (Nat × PageDurable)}
    {res : List (Nat × PageRes)} {p : Nat}
    {old : Option Nat} {new : Nat}
    (h : Model.alookup ps p = some (.writing old new))
    (hres : Model.alookup res p = some .landed) :
    Model.alookup (resolvePages res ps) p
      = some (.stable new) := by
  induction ps with
  | nil => simp [Model.alookup] at h
  | cons e ps ih =>
    cases e with
    | mk q v =>
      by_cases hqp : q = p
      · subst hqp
        have hv : v = .writing old new := by
          have h2 := h
          simp [Model.alookup] at h2
          exact h2
        subst hv
        have hrp : resolvePage res (q, .writing old new)
            = some (q, .stable new) := by
          simp [resolvePage, hres]
        show Model.alookup (resolvePages res
            ((q, .writing old new) :: ps)) q = some (.stable new)
        simp [resolvePages, hrp, Model.alookup]
      · have h' : Model.alookup ps p
            = some (.writing old new) := by
          have h2 := h
          simp [Model.alookup, hqp] at h2
          exact h2
        have ih' := ih h'
        cases hrp : resolvePage res (q, v) with
        | none =>
          show Model.alookup (resolvePages res ((q, v) :: ps)) p
              = some (.stable new)
          simp [resolvePages, hrp]
          exact ih'
        | some e' =>
          have hkey : e'.1 = q := resolvePage_fst hrp
          show Model.alookup (resolvePages res ((q, v) :: ps)) p
              = some (.stable new)
          simp only [resolvePages, List.filterMap_cons, hrp,
            Model.alookup]
          rw [hkey, if_neg hqp]
          exact ih'

/-- Entries of the post-crash `landed` ghost are either
fresh landings (value `n`) or old entries. -/
theorem mem_crashLanded {tw : TState}
    {pageRes' : List (Nat × PageRes)} {n : Nat}
    {e : Nat × Nat}
    (he : e ∈ crashLanded tw pageRes' n) :
    e.2 = n ∨ e ∈ tw.landed := by
  have key : ∀ (ps : List (Nat × PageDurable))
      (acc : List (Nat × Nat)),
      (∀ x ∈ acc, x.2 = n ∨ x ∈ tw.landed) →
      ∀ x ∈ ps.foldl (crashLandStep pageRes' n) acc,
        x.2 = n ∨ x ∈ tw.landed := by
    intro ps
    induction ps with
    | nil =>
      intro acc hacc x hx
      exact hacc x hx
    | cons a ps ih =>
      intro acc hacc x hx
      rw [List.foldl_cons] at hx
      refine ih _ ?_ x hx
      intro y hy
      cases ha : a.2 with
      | stable s =>
        have hstep : crashLandStep pageRes' n acc a = acc := by
          show (match a.2 with
            | .writing _ _ => if decide
                (Model.alookup pageRes' a.1 = some PageRes.landed)
              then Model.aset acc a.1 n else acc
            | .stable _ => acc) = acc
          rw [ha]
        rw [hstep] at hy
        exact hacc y hy
      | writing o ns =>
        by_cases hc : Model.alookup pageRes' a.1
            = some PageRes.landed
        · have hstep : crashLandStep pageRes' n acc a
              = Model.aset acc a.1 n := by
            show (match a.2 with
              | .writing _ _ => if decide
                  (Model.alookup pageRes' a.1
                    = some PageRes.landed)
                then Model.aset acc a.1 n else acc
              | .stable _ => acc) = Model.aset acc a.1 n
            rw [ha]
            simp [hc]
          rw [hstep] at hy
          cases mem_aset hy with
          | inl h1 =>
            left
            rw [h1]
          | inr h2 => exact hacc y h2
        · have hstep : crashLandStep pageRes' n acc a = acc := by
            show (match a.2 with
              | .writing _ _ => if decide
                  (Model.alookup pageRes' a.1
                    = some PageRes.landed)
                then Model.aset acc a.1 n else acc
              | .stable _ => acc) = acc
            rw [ha]
            simp [hc]
          rw [hstep] at hy
          exact hacc y hy
  exact key _ _ (fun x hx => Or.inr hx) e he


/-- The common tail of a crash step.  The pending log is
dropped, so the post-crash history is a PREFIX of the
pre-crash one (the durable part); every carried fact
transfers along the prefix, the torn pages are exactly
the tear list plus the previously torn pages still
present and not landed, and the `landed` ghost gains
only fresh landings at the post-crash cut.  The three
`wnext` crash arms differ only in the in-flight publish
bookkeeping, isolated in the hypotheses `hdel`–`hbmem`. -/
theorem crash_tail {tw : TState} (h : TInv tw)
    {metaRes : MetaRes} {pageRes' : List (Nat × PageRes)}
    {tear : List Nat} {d' : DurableState} {w' : WState}
    (hw : wnext tw.w (.crash metaRes pageRes') = some w')
    (hd' : d'.segs = tw.w.d.segs ∧ d'.pending = []
      ∧ d'.pages = resolvePages pageRes' tw.w.d.pages)
    (hwd : w'.d = d')
    (hdel : w'.deleted = tw.w.deleted)
    (htb : w'.truncBound = tw.w.truncBound)
    (hinfl' : w'.inflight = none)
    (hg : ∀ p ∈ tear, ∃ o n, pageState tw.w.d p
      = some (.writing o n))
    (hdres : ∀ p ∈ tear, Model.alookup pageRes' p
      = some PageRes.landed)
    (hnamedOk : ∀ T E, w'.named = some (T, E) →
      (∃ r, (hist tw)[E]? = some r ∧ r.kind = .endCheckpoint)
      ∧ tw.w.deleted ≤ E ∧ T ≤ tw.snapBegin
      ∧ (tw.lastEnd = some E → T = tw.lastBound))
    (hbmem : ∀ Tb ∈ bounds { tw with w := w' },
      Tb ∈ bounds tw ∨ Tb = tw.lastBound) :
    TInv { { { { { { tw with w := w' } with frame := [] } with
        pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) } := by
  have hgl : tw.gone.length = tw.w.deleted := h.goneLen
  have hpend' : w'.d.pending = [] := by
    rw [hwd]
    exact hd'.2.1
  have hdlen : durableRecs w'.d = durableRecs tw.w.d := by
    unfold Durable.durableRecs
    rw [hwd, hd'.1]
  have hhistS : hist { { { { { { tw with w := w' } with
        frame := [] } with pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) }
      = tw.gone ++ durableRecs tw.w.d := by
    show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
        = tw.gone ++ durableRecs tw.w.d
    rw [hdlen, hpend']
    simp
  have hlenS : (hist { { { { { { tw with w := w' } with
        frame := [] } with pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) }).length
      = tw.gone.length + (durableRecs tw.w.d).length := by
    rw [hhistS, List.length_append]
  have hpreF : ∀ i r, (hist { { { { { { tw with w := w' } with
        frame := [] } with pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) })[i]?
        = some r →
      (hist tw)[i]? = some r
        ∧ i < tw.gone.length + (durableRecs tw.w.d).length := by
    intro i r hi
    have hi2 : (tw.gone ++ durableRecs tw.w.d)[i]? = some r := by
      rw [← hhistS]
      exact hi
    have hlt : i < tw.gone.length
        + (durableRecs tw.w.d).length := by
      have h2 := index_lt_of_getElem?_some hi2
      rwa [List.length_append] at h2
    refine ⟨?_, hlt⟩
    show ((tw.gone ++ durableRecs tw.w.d) ++ tw.w.d.pending)[i]?
        = some r
    have hlt2 : i < (tw.gone ++ durableRecs tw.w.d).length := by
      rw [List.length_append]
      exact hlt
    rw [getElem?_append_left_of_lt _ _ hlt2]
    exact hi2
  have hpreB : ∀ i r, (hist tw)[i]? = some r →
      i < tw.gone.length + (durableRecs tw.w.d).length →
      (hist { { { { { { tw with w := w' } with frame := [] } with
        pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) })[i]?
        = some r := by
    intro i r hr hi
    rw [hhistS]
    show (tw.gone ++ durableRecs tw.w.d)[i]? = some r
    have h1 : (hist tw)[i]?
        = (tw.gone ++ durableRecs tw.w.d)[i]? := by
      show ((tw.gone ++ durableRecs tw.w.d) ++ tw.w.d.pending)[i]?
          = (tw.gone ++ durableRecs tw.w.d)[i]?
      have hi2 : i < (tw.gone ++ durableRecs tw.w.d).length := by
        rw [List.length_append]
        exact hi
      rw [getElem?_append_left_of_lt _ _ hi2]
    rw [h1] at hr
    exact hr
  have hhist' : hist { tw with w := w' }
      = hist { { { { { { tw with w := w' } with frame := [] } with
        pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) } := by
    show (tw.gone ++ durableRecs w'.d ++ w'.d.pending)
        = hist { { { { { { tw with w := w' } with frame := [] } with
        pendingSnap := none } with
      torn := crashTorn tw w' pageRes' tear } with
    landed := crashLanded tw pageRes'
      (tw.gone.length + (durableRecs w'.d).length) } with
    fpi := tw.fpi.filter (fun p =>
      hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) }
    rw [hhistS, hdlen, hpend']
    simp
  refine ⟨DurableInv.f8_step h.f8 hw, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show tw.gone.length = w'.deleted
    rw [hdel]
    exact h.goneLen
  · intro e he
    obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e he
    have hcut : e < tw.gone.length
        + (durableRecs tw.w.d).length := by
      have h2 := h.endDurable e r₀ hr₀ hk₀
      omega
    exact ⟨r₀, hpreB e r₀ hr₀ hcut, hk₀⟩
  · intro i r₀ hi hk
    obtain ⟨hiT, -⟩ := hpreF i r₀ hi
    obtain ⟨e, he, hle⟩ := h.lastEndOk.2 i r₀ hiT hk
    exact ⟨e, he, hle⟩
  · exact h.snapBeginLeEnd
  · intro i r₀ hi hk hge
    obtain ⟨hiT, -⟩ := hpreF i r₀ hi
    exact h.noEndAfterBegin i r₀ hiT hk hge
  · intro B d hpd
    cases hpd
  · intro _
    rfl
  · intro t T E hi
    have hi2 : w'.inflight = some (t, some (T, E)) := hi
    rw [hinfl'] at hi2
    cases hi2
  · exact h.lastBoundBegin
  · intro p hp
    have hp2 : p ∈ tw.fpi.filter (fun p =>
        hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) :=
      hp
    obtain ⟨hp1, hp2'⟩ := List.mem_filter.mp hp2
    obtain ⟨j, r₀, hr₀, hf₀, hg₀⟩ := hasFpiFrom_true hp2'
    refine ⟨j, r₀, ?_, hf₀, ?_⟩
    · rw [← hhist']
      exact hr₀
    · have he2 : epochStart { { { { { { tw with w := w' } with
          frame := [] } with pendingSnap := none } with
        torn := crashTorn tw w' pageRes' tear } with
      landed := crashLanded tw pageRes'
        (tw.gone.length + (durableRecs w'.d).length) } with
      fpi := tw.fpi.filter (fun p =>
        hasFpiFrom (hist { tw with w := w' }) (epochStart tw) p) }
        = epochStart tw := epochStart_eq_of_lastEnd rfl
      rw [he2]
      omega
  · intro g r₀ hg2 hk
    obtain ⟨hgT, hgcut⟩ := hpreF g r₀ hg2
    obtain ⟨g', r', hr', hf', hlt', hne'⟩ := h.spanOk g r₀ hgT hk
    refine ⟨g', r', ?_, hf', hlt', ?_⟩
    · exact hpreB g' r' hr' (by omega)
    · intro i ri hi hi1 hi2
      obtain ⟨hiT, -⟩ := hpreF i ri hi
      exact hne' i ri hiT hi1 hi2
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk e he
    have hcut : e.2 < tw.gone.length
        + (durableRecs tw.w.d).length := by
      have h2 := h.snapDurable e he
      omega
    refine ⟨r₀, hpreB e.2 r₀ hr₀ hcut, ht₀, ?_, ?_⟩
    · intro Tb hTb
      cases hbmem Tb hTb with
      | inl h1 => exact hb₀ Tb h1
      | inr h1 =>
        rw [h1]
        exact h.snapBound e he
    · show w'.deleted ≤ e.2
      rw [hdel]
      exact hd₀
  · intro e he
    exact h.snapBound e he
  · intro e he
    have h2 := h.snapDurable e he
    show e.2 < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2
  · intro Tb hTb
    cases hbmem Tb hTb with
    | inl h1 => exact h.boundsBegin Tb h1
    | inr h1 =>
      rw [h1]
      exact h.lastBoundBegin
  · intro T E hn
    have hn2 : w'.named = some (T, E) := hn
    obtain ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩ :=
      hnamedOk T E hn2
    have hcut : E < tw.gone.length
        + (durableRecs tw.w.d).length := by
      have h2 := h.endDurable E r₀ hr₀ hk₀
      omega
    exact ⟨r₀, hpreB E r₀ hr₀ hcut, hk₀,
      by show w'.deleted ≤ E; rw [hdel]; exact hd₀, hsb₀, hcond₀⟩
  · intro p hp
    have hp2 : p ∈ crashTorn tw w' pageRes' tear := hp
    unfold crashTorn at hp2
    cases List.mem_append.mp hp2 with
    | inl hpT =>
      obtain ⟨o, n, hwr⟩ := hg p hpT
      have hfin : pageState w'.d p = some (.stable n) := by
        have h1 : Model.alookup
            (resolvePages pageRes' tw.w.d.pages) p
            = some (.stable n) :=
          alookup_resolvePages_of_writing hwr (hdres p hpT)
        have h2 : pageState w'.d p = Model.alookup
            (resolvePages pageRes' tw.w.d.pages) p := by
          show Model.alookup w'.d.pages p
              = Model.alookup
                (resolvePages pageRes' tw.w.d.pages) p
          rw [hwd, hd'.2.2]
        rw [h2]
        exact h1
      show (pageState w'.d p).isSome = true
      rw [hfin]
      rfl
    | inr hpF =>
      obtain ⟨-, hcond⟩ := List.mem_filter.mp hpF
      show (pageState w'.d p).isSome = true
      exact (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hcond).1).2
  · intro e he
    have he2 : e ∈ crashLanded tw pageRes'
        (tw.gone.length + (durableRecs w'.d).length) := he
    cases mem_crashLanded he2 with
    | inl h1 =>
      show e.2 ≤ tw.gone.length + (durableRecs w'.d).length
      omega
    | inr h2 =>
      have h3 := h.landedOk e h2
      show e.2 ≤ tw.gone.length + (durableRecs w'.d).length
      rw [hdlen]
      exact h3
  · intro e he
    cases he
  · intro i r₀ hi hk
    obtain ⟨hiT, -⟩ := hpreF i r₀ hi
    have h2 := h.endDurable i r₀ hiT hk
    show i < w'.deleted + (durableRecs w'.d).length
    rw [hdel, hdlen]
    exact h2


/-- A crash preserves the invariant: the three `wnext`
arms (publish landed / publish reverted / no publish in
flight) share the durable facts and differ only in the
publish bookkeeping handed to `crash_tail`. -/
theorem t_inv_step_crash {tw tw' : TState} (h : TInv tw)
    {metaRes : MetaRes} {pageRes : List (Nat × PageRes)}
    {tear : List Nat}
    (hs : tnext tw (.crash metaRes pageRes tear) = some tw') :
    TInv tw' := by
  have hs2 := hs
  simp only [tnext] at hs2
  split at hs2
  · rename_i hg
    have hg' : ∀ p ∈ tear, ∃ o n, pageState tw.w.d p
        = some (.writing o n) := by
      intro p hp
      have hall := List.all_eq_true.mp hg p hp
      cases hps : pageState tw.w.d p with
      | none =>
        rw [hps] at hall
        cases hall
      | some v =>
        cases v with
        | stable s =>
          rw [hps] at hall
          cases hall
        | writing o n =>
          exact ⟨o, n, rfl⟩
    split at hs2
    · rename_i _opt w' hw
      have htw : tw' = _ := (Option.some.inj hs2).symm
      cases hd' : Durable.dnext tw.w.d
          (.crash metaRes
            (tear.map (fun p => (p, PageRes.landed))
              ++ pageRes)) with
      | none =>
        exfalso
        have hnone : wnext tw.w (.crash metaRes
            (tear.map (fun p => (p, PageRes.landed))
              ++ pageRes)) = none := by
          simp [DurableInv.wnext, hd']
        rw [hnone] at hw
        cases hw
      | some d' =>
        have hdfacts := dnext_crash_facts hd'
        have hdres' : ∀ p ∈ tear,
            Model.alookup
                (tear.map (fun p => (p, PageRes.landed))
                  ++ pageRes) p
              = some PageRes.landed :=
          fun p hp => alookup_tear_landed hp
        cases hinfl : tw.w.inflight with
        | none =>
        have hw' : w' = { tw.w with d := d' } := by
          have h2 : wnext tw.w (.crash metaRes
              (tear.map (fun p => (p, PageRes.landed))
                ++ pageRes))
              = some { tw.w with d := d' } := by
            simp [DurableInv.wnext, hd', hinfl]
          rw [h2] at hw
          exact (Option.some.inj hw).symm
        have htbA : w'.truncBound = tw.w.truncBound := by
          rw [hw']
        have hnamA : w'.named = tw.w.named := by
          rw [hw']
        have hres := crash_tail h hw hdfacts
          (by rw [hw']) (by rw [hw']) htbA (by rw [hw', hinfl])
          hg' hdres'
          (fun T E hn => by
            have hn2 : tw.w.named = some (T, E) := by
              rwa [hw'] at hn
            obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
              h.namedOk T E hn2
            exact ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩)
          (fun Tb hTb => Or.inl (by
            have hTb' : Tb ∈ w'.truncBound.toList
                ++ (w'.named.map Prod.fst).toList := hTb
            rw [htbA, hnamA] at hTb'
            exact hTb'))
        rw [htw]
        exact hres
        | some tr =>
          obtain ⟨t, role⟩ := tr
          cases metaRes with
          | landed =>
            have hw' : w' = { landPublish tw.w t role
                with d := d' } := by
              have h2 := hw
              simp only [DurableInv.wnext, hd', hinfl] at h2
              exact (Option.some.inj h2).symm
            have htbA : w'.truncBound = tw.w.truncBound := by
              rw [hw']
              show (landPublish tw.w t role).truncBound
                  = tw.w.truncBound
              cases role <;> rfl
            have hres := crash_tail h hw hdfacts
              (by rw [hw'])
              (by
                rw [hw']
                show (landPublish tw.w t role).deleted
                    = tw.w.deleted
                exact landPublish_deleted _ _ _)
              htbA
              (by
                rw [hw']
                show (landPublish tw.w t role).inflight = none
                cases role <;> rfl)
              hg' hdres'
              (fun T E hn => by
                cases hrole : role with
                | none =>
                  have e1 : w'.named = tw.w.named := by
                    simp only [hw', hrole, DurableInv.landPublish]
                  rw [e1] at hn
                  obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
                    h.namedOk T E hn
                  exact ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩
                | some TE =>
                  obtain ⟨T₀, E₀⟩ := TE
                  have e1 : w'.named = some (T₀, E₀) := by
                    simp only [hw', hrole, DurableInv.landPublish]
                  rw [e1] at hn
                  have hTE : (T, E) = (T₀, E₀) :=
                    (Option.some.inj hn).symm
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTE
                  rw [hrole] at hinfl
                  obtain ⟨h1, h2, h3⟩ :=
                    h.inflightOk t T E hinfl
                  obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 E h2
                  have hdelE : tw.w.deleted ≤ E :=
                    (DurableInv.endAt_spec _ _
                      (h.f8.inflightEndOk t T E hinfl).2).1
                  exact ⟨⟨r₀, hr₀, hk₀⟩, hdelE, h3, fun _ => h1⟩)
              (fun Tb hTb => by
                have hTb' : Tb ∈ w'.truncBound.toList
                    ++ (w'.named.map Prod.fst).toList := hTb
                rw [htbA] at hTb'
                cases List.mem_append.mp hTb' with
                | inl h1 =>
                  exact Or.inl (List.mem_append_left _ h1)
                | inr h2 =>
                  cases hrole : role with
                  | none =>
                    have e1 : w'.named = tw.w.named := by
                      simp only [hw', hrole,
                        DurableInv.landPublish]
                    rw [e1] at h2
                    exact Or.inl (List.mem_append_right _ h2)
                  | some TE =>
                    obtain ⟨T₀, E₀⟩ := TE
                    have e1 : w'.named = some (T₀, E₀) := by
                      simp only [hw', hrole,
                        DurableInv.landPublish]
                    rw [e1] at h2
                    have hTb2 : Tb = T₀ := by
                      simpa using h2
                    rw [hrole] at hinfl
                    obtain ⟨h1, -, -⟩ :=
                      h.inflightOk t T₀ E₀ hinfl
                    exact Or.inr (by rw [hTb2, h1]))
            rw [htw]
            exact hres
          | torn =>
          have hw' : w' = { { tw.w with d := d' }
              with inflight := none } := by
            have h2 : wnext tw.w (.crash .torn
                (tear.map (fun p => (p, PageRes.landed))
                  ++ pageRes))
                = some { { tw.w with d := d' }
                  with inflight := none } := by
              simp [DurableInv.wnext, hd', hinfl]
            rw [h2] at hw
            exact (Option.some.inj hw).symm
          have htbA : w'.truncBound = tw.w.truncBound := by
            rw [hw']
          have hnamA : w'.named = tw.w.named := by
            rw [hw']
          have hres := crash_tail h hw hdfacts
            (by rw [hw']) (by rw [hw']) htbA (by rw [hw'])
            hg' hdres'
            (fun T E hn => by
              have hn2 : tw.w.named = some (T, E) := by
                rwa [hw'] at hn
              obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
                h.namedOk T E hn2
              exact ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩)
            (fun Tb hTb => Or.inl (by
              have hTb' : Tb ∈ w'.truncBound.toList
                  ++ (w'.named.map Prod.fst).toList := hTb
              rw [htbA, hnamA] at hTb'
              exact hTb'))
          rw [htw]
          exact hres
          | reverted =>
          have hw' : w' = { { tw.w with d := d' }
              with inflight := none } := by
            have h2 : wnext tw.w (.crash .reverted
                (tear.map (fun p => (p, PageRes.landed))
                  ++ pageRes))
                = some { { tw.w with d := d' }
                  with inflight := none } := by
              simp [DurableInv.wnext, hd', hinfl]
            rw [h2] at hw
            exact (Option.some.inj hw).symm
          have htbA : w'.truncBound = tw.w.truncBound := by
            rw [hw']
          have hnamA : w'.named = tw.w.named := by
            rw [hw']
          have hres := crash_tail h hw hdfacts
            (by rw [hw']) (by rw [hw']) htbA (by rw [hw'])
            hg' hdres'
            (fun T E hn => by
              have hn2 : tw.w.named = some (T, E) := by
                rwa [hw'] at hn
              obtain ⟨r₀, hr₀, hk₀, hd₀, hsb₀, hcond₀⟩ :=
                h.namedOk T E hn2
              exact ⟨⟨r₀, hr₀, hk₀⟩, hd₀, hsb₀, hcond₀⟩)
            (fun Tb hTb => Or.inl (by
              have hTb' : Tb ∈ w'.truncBound.toList
                  ++ (w'.named.map Prod.fst).toList := hTb
              rw [htbA, hnamA] at hTb'
              exact hTb'))
          rw [htw]
          exact hres
    · cases hs2
  · cases hs2

/-- A truncation preserves the invariant: the history is
unchanged (the dropped prefix moves from the durable
segments into `gone`), the new deleted count is at most
the bound, and the bound itself was already dominated
by every carried entry (it is in force before the step,
as the named checkpoint's bound). -/
theorem t_inv_step_truncate {tw tw' : TState} (h : TInv tw)
    (hs : tnext tw .truncate = some tw') : TInv tw' := by
  have hstep : tnext tw .truncate
      = match wnext tw.w .truncate with
        | some w'' => some { { tw with w := w'' } with
          gone := tw.gone ++ (durableRecs tw.w.d).take
            ((durableRecs tw.w.d).length
              - (durableRecs w''.d).length) }
        | none => none := rfl
  cases hinfl : tw.w.inflight with
  | some tr =>
    exfalso
    have hwn : wnext tw.w .truncate = none := by
      simp [DurableInv.wnext, hinfl]
    rw [hstep, hwn] at hs
    cases hs
  | none =>
    cases hnamed : tw.w.named with
    | none =>
      exfalso
      have hwn : wnext tw.w .truncate = none := by
        simp [DurableInv.wnext, hinfl, hnamed]
      rw [hstep, hwn] at hs
      cases hs
    | some be =>
      obtain ⟨bound, e⟩ := be
      have hguard : tw.w.deleted ≤ bound ∧ bound ≤ e
          ∧ endAt tw.w e = true := by
        by_cases hg : tw.w.deleted ≤ bound ∧ bound ≤ e
            ∧ endAt tw.w e = true
        · exact hg
        · exfalso
          have hwn : wnext tw.w .truncate = none := by
            simp [DurableInv.wnext, hinfl, hnamed, hg]
          rw [hstep, hwn] at hs
          cases hs
      obtain ⟨hdelb, hbe, hende⟩ := hguard
      have hguard' : tw.w.deleted ≤ bound ∧ bound ≤ e
          ∧ endAt tw.w e = true := ⟨hdelb, hbe, hende⟩
      cases hw : wnext tw.w .truncate with
      | none =>
        rw [hstep, hw] at hs
        cases hs
      | some w' =>
        rw [hstep, hw] at hs
        have htw : tw' = { { tw with w := w' } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs w'.d).length) } :=
          (Option.some.inj hs).symm
        have hw' : w' = truncState tw.w bound e := by
          have h3 : wnext tw.w .truncate
              = some (truncState tw.w bound e) := by
            simp [DurableInv.wnext, hinfl, hnamed, hguard',
              DurableInv.truncState]
          rw [h3] at hw
          exact (Option.some.inj hw).symm
        subst hw'
        have hdlle : droppedLen tw.w.d.segs
              (bound - tw.w.deleted)
            ≤ (durableRecs tw.w.d).length :=
          flatten_take_length_le tw.w.d.segs
            (dropCount tw.w.d.segs (bound - tw.w.deleted))
        have hdl : (tw.w.d.segs.take
              (dropCount tw.w.d.segs (bound - tw.w.deleted))).flatten.length
            = droppedLen tw.w.d.segs (bound - tw.w.deleted) :=
          rfl
        have hdelT : (truncState tw.w bound e).deleted
            = tw.w.deleted + droppedLen tw.w.d.segs
              (bound - tw.w.deleted) := rfl
        have hdlenT : (durableRecs
              (truncState tw.w bound e).d).length
            = (durableRecs tw.w.d).length
              - droppedLen tw.w.d.segs (bound - tw.w.deleted) := by
          have h1 : durableRecs (truncState tw.w bound e).d
              = (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs (bound - tw.w.deleted)) := by
            show (tw.w.d.segs.drop
                (dropCount tw.w.d.segs
                  (bound - tw.w.deleted))).flatten
              = (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs (bound - tw.w.deleted))
            rw [flatten_drop, hdl]
          have h2 : (durableRecs tw.w.d).length
              = (tw.w.d.segs.flatten).length := rfl
          rw [h1, List.length_drop, h2]
        have hidx : (durableRecs tw.w.d).length
              - (durableRecs (truncState tw.w bound e).d).length
            = droppedLen tw.w.d.segs (bound - tw.w.deleted) := by
          rw [hdlenT]
          omega
        have hglenT : (tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length)).length
            = tw.gone.length + droppedLen tw.w.d.segs
              (bound - tw.w.deleted) := by
          rw [List.length_append, List.length_take, hidx]
          omega
        have hhist : hist { { tw with
              w := truncState tw.w bound e } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length) }
            = hist tw := by
          show ((tw.gone ++ (durableRecs tw.w.d).take
                ((durableRecs tw.w.d).length
                  - (durableRecs
                    (truncState tw.w bound e).d).length))
              ++ durableRecs (truncState tw.w bound e).d
              ++ (truncState tw.w bound e).d.pending)
              = hist tw
          have hpendT : (truncState tw.w bound e).d.pending
              = tw.w.d.pending := rfl
          have hdrecT : durableRecs (truncState tw.w bound e).d
              = (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs
                  (bound - tw.w.deleted)) := by
            show (tw.w.d.segs.drop
                (dropCount tw.w.d.segs
                  (bound - tw.w.deleted))).flatten
              = (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs (bound - tw.w.deleted))
            rw [flatten_drop, hdl]
          rw [hidx, hdrecT, hpendT]
          show (tw.gone
              ++ (tw.w.d.segs.flatten).take
                (droppedLen tw.w.d.segs (bound - tw.w.deleted))
              ++ (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs (bound - tw.w.deleted))
              ++ tw.w.d.pending) = hist tw
          have happ : (tw.gone
                ++ (tw.w.d.segs.flatten).take
                  (droppedLen tw.w.d.segs (bound - tw.w.deleted)))
              ++ (tw.w.d.segs.flatten).drop
                (droppedLen tw.w.d.segs (bound - tw.w.deleted))
              = tw.gone ++ tw.w.d.segs.flatten := by
            rw [List.append_assoc, List.take_append_drop]
          rw [happ]
          rfl
        have hstr : streamLen { { tw with
              w := truncState tw.w bound e } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length) }
            = streamLen tw := by
          unfold streamLen
          rw [hhist]
        have hepoch : epochStart { { tw with
              w := truncState tw.w bound e } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length) }
            = epochStart tw := epochStart_eq_of_lastEnd rfl
        have hboundmem : bound ∈ bounds tw := by
          show bound ∈ tw.w.truncBound.toList
            ++ (tw.w.named.map Prod.fst).toList
          rw [hnamed]
          exact List.mem_append_right _ (by simp)
        have hTbS : ∀ Tb ∈ bounds { { tw with
              w := truncState tw.w bound e } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length) },
            Tb = bound := by
          intro Tb hTb
          have hTb' : Tb ∈ (truncState tw.w bound e).truncBound.toList
              ++ ((truncState tw.w bound e).named.map
                Prod.fst).toList := hTb
          have htr : (truncState tw.w bound e).truncBound
              = some bound := rfl
          have hnm : (truncState tw.w bound e).named
              = some (bound, e) := hnamed
          rw [htr, hnm] at hTb'
          simpa using hTb'
        have hdelS : tw.w.deleted + droppedLen tw.w.d.segs
              (bound - tw.w.deleted) ≤ bound :=
          Nat.le_trans (Nat.add_le_add_left
            (droppedLen_le tw.w.d.segs (bound - tw.w.deleted))
            tw.w.deleted) (by omega)
        obtain ⟨rE, hrE, hkE, hdE, hsbE, hcondE⟩ :=
          h.namedOk bound e hnamed
        have hbS : bound ≤ tw.snapBegin := by
          by_cases hc : tw.snapBegin ≤ e
          · have hle := h.noEndAfterBegin e rE hrE hkE hc
            rw [hcondE hle]
            exact h.lastBoundBegin
          · omega
        have hinflS : (truncState tw.w bound e).inflight
            = none := hinfl
        have hres : TInv { { tw with
              w := truncState tw.w bound e } with
            gone := tw.gone ++ (durableRecs tw.w.d).take
              ((durableRecs tw.w.d).length
                - (durableRecs
                  (truncState tw.w bound e).d).length) } := by
          refine ⟨DurableInv.f8_step h.f8 hw, ?_, ⟨?_, ?_⟩, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_⟩
          · show (tw.gone ++ (durableRecs tw.w.d).take
                ((durableRecs tw.w.d).length
                  - (durableRecs
                    (truncState tw.w bound e).d).length)).length
              = (truncState tw.w bound e).deleted
            rw [hglenT, hdelT, h.goneLen]
          · intro e' he
            obtain ⟨r₀, hr₀, hk₀⟩ := h.lastEndOk.1 e' he
            exact ⟨r₀, by rw [hhist]; exact hr₀, hk₀⟩
          · intro i r₀ hi hk
            rw [hhist] at hi
            obtain ⟨e', he', hle⟩ := h.lastEndOk.2 i r₀ hi hk
            exact ⟨e', he', hle⟩
          · exact h.snapBeginLeEnd
          · intro i r₀ hi hk hge
            rw [hhist] at hi
            exact h.noEndAfterBegin i r₀ hi hk hge
          · intro B d hpd
            obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
              h.pendOk B d hpd
            refine ⟨c1, c2, ?_, ?_, ?_, ?_, c7⟩
            · rw [hstr]
              exact c3
            · intro en hen
              obtain ⟨r₀, hr₀, ht₀⟩ := c4 en hen
              exact ⟨r₀, by rw [hhist]; exact hr₀, ht₀⟩
            · intro en hen Tb hTb
              rw [hTbS Tb hTb]
              exact c5 en hen bound hboundmem
            · intro en hen
              have hb := c5 en hen bound hboundmem
              show (truncState tw.w bound e).deleted ≤ en.2
              rw [hdelT]
              omega
          · intro hi
            exact absurd hinflS hi
          · intro t T E hi
            have hi2 : (truncState tw.w bound e).inflight
                = some (t, some (T, E)) := hi
            rw [hinflS] at hi2
            cases hi2
          · exact h.lastBoundBegin
          · intro p hp
            obtain ⟨g, r₀, hr₀, hf₀, hg₀⟩ := h.fpiOk p hp
            exact ⟨g, r₀, by rw [hhist]; exact hr₀, hf₀,
              by rw [hepoch]; exact hg₀⟩
          · intro g r₀ hg2 hk
            rw [hhist] at hg2
            obtain ⟨g', r', hr', hf', hlt', hne'⟩ :=
              h.spanOk g r₀ hg2 hk
            refine ⟨g', r', by rw [hhist]; exact hr', hf', hlt',
              ?_⟩
            intro i ri hi hi1 hi2
            rw [hhist] at hi
            exact hne' i ri hi hi1 hi2
          · intro en hen
            obtain ⟨r₀, hr₀, ht₀, hb₀, hl₀⟩ := h.frameOk en hen
            refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, hl₀⟩
            intro Tb hTb
            rw [hTbS Tb hTb]
            exact hb₀ bound hboundmem
          · intro en hen
            exact h.frameBound en hen
          · intro en hen
            obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk en hen
            refine ⟨r₀, by rw [hhist]; exact hr₀, ht₀, ?_, ?_⟩
            · intro Tb hTb
              rw [hTbS Tb hTb]
              exact hb₀ bound hboundmem
            · have hb := hb₀ bound hboundmem
              show (truncState tw.w bound e).deleted ≤ en.2
              rw [hdelT]
              omega
          · intro en hen
            exact h.snapBound en hen
          · intro en hen
            have h2 := h.snapDurable en hen
            show en.2 < (truncState tw.w bound e).deleted
              + (durableRecs (truncState tw.w bound e).d).length
            rw [hdelT, hdlenT]
            omega
          · intro Tb hTb
            rw [hTbS Tb hTb]
            exact hbS
          · intro T E hn
            have hn2 : tw.w.named = some (T, E) := hn
            rw [hnamed] at hn2
            have hTE : (T, E) = (bound, e) :=
              (Option.some.inj hn2).symm
            obtain ⟨hT, hE⟩ := Prod.mk.inj hTE
            refine ⟨rE, ?_, hkE, ?_, by rw [hT]; exact hbS, ?_⟩
            · rw [hE, hhist]
              exact hrE
            · show (truncState tw.w bound e).deleted ≤ E
              rw [hE, hdelT]
              omega
            · intro hle
              rw [hT]
              refine hcondE ?_
              have hle2 : tw.lastEnd = some E := hle
              rwa [hE] at hle2
          · intro p hp
            exact h.tornOk p hp
          · intro en hen
            have h2 := h.landedOk en hen
            show en.2 ≤ (tw.gone ++ (durableRecs tw.w.d).take
                ((durableRecs tw.w.d).length
                  - (durableRecs
                    (truncState tw.w bound e).d).length)).length
              + (durableRecs (truncState tw.w bound e).d).length
            rw [hglenT, hdlenT]
            omega
          · intro en hen B d hpd
            exact h.frameSnap en hen B d hpd
          · intro i r₀ hi hk
            rw [hhist] at hi
            have h2 := h.endDurable i r₀ hi hk
            show i < (truncState tw.w bound e).deleted
              + (durableRecs (truncState tw.w bound e).d).length
            rw [hdelT, hdlenT]
            omega
        rw [htw]
        exact hres


/-- Every step preserves the invariant (dispatch). -/
theorem t_inv_step {tw tw' : TState} (h : TInv tw) {l : TLabel}
    (hs : tnext tw l = some tw') : TInv tw' := by
  cases l with
  | append r => exact t_inv_step_append h r hs
  | flushLog => exact t_inv_step_flushLog h hs
  | rotateSeg => exact t_inv_step_rotateSeg h hs
  | writeBack p stamp => exact t_inv_step_writeBack h p stamp hs
  | landWriteBack p => exact t_inv_step_landWriteBack h p hs
  | beginCkpt => exact t_inv_step_beginCkpt h hs
  | endCkpt bound => exact t_inv_step_endCkpt h bound hs
  | publish m role => exact t_inv_step_publish h m role hs
  | endPublish => exact t_inv_step_endPublish h hs
  | crash metaRes pageRes tear =>
    exact t_inv_step_crash h hs
  | truncate => exact t_inv_step_truncate h hs
  | openRung1 => exact t_inv_step_openRung1 h hs
  | openRung2 => exact t_inv_step_openRung2 h hs
  | republishRung2 => exact t_inv_step_republishRung2 h hs

/-- The invariant holds at every reachable state. -/
theorem t_inv_run {ls : List TLabel} {tw₀ tw : TState}
    (h : TInv tw₀) (hr : runT ls tw₀ = some tw) : TInv tw := by
  induction ls generalizing tw₀ with
  | nil =>
    have h2 : tw₀ = tw := (Option.some.inj hr)
    subst h2
    exact h
  | cons l ls ih =>
    cases hstep : tnext tw₀ l with
    | none =>
      simp [runT, hstep] at hr
    | some tw1 =>
      have hr2 : runT ls tw1 = some tw := by
        have h2 : runT (l :: ls) tw₀ = runT ls tw1 := by
          show (match tnext tw₀ l with
            | some tw' => runT ls tw'
            | none => none) = runT ls tw1
          rw [hstep]
        rwa [h2] at hr
      exact ih (t_inv_step h hstep) hr2

/-- The invariant holds at every reachable state of the
extended model. -/
theorem t_inv_of_execution {tw : TState} (h : TReachable tw) :
    TInv tw := by
  obtain ⟨ls, hls⟩ := h
  exact t_inv_run t_inv_initial hls

/-! ### The headline theorems -/

/-- **Epoch first touch** (the FPI discipline, proved):
every span record in the history is preceded, within
its own checkpoint epoch, by an FPI for the same page —
the first touching record of each epoch is never a
span.  This is the part of the design's discipline that
DOES hold unconditionally. -/
theorem epoch_first_touch {tw : TState} (h : TInv tw)
    {g : Nat} {r : LogRec} (hr : (hist tw)[g]? = some r)
    (hk : r.kind = .update) :
    ∃ g' r', (hist tw)[g']? = some r' ∧ IsFpi r' r.page
      ∧ g' < g
      ∧ ∀ i ri, (hist tw)[i]? = some ri → g' < i → i ≤ g →
        ri.kind ≠ .endCheckpoint :=
  h.spanOk g r hr hk

/-- Entries of the seeded scan: seed entries, or the
first touching record at/after the Begin position. -/
theorem scanDpt_mem {acc : List (Nat × Nat)} {start g : Nat}
    {rs : List LogRec} {e : Nat × Nat}
    (he : e ∈ scanDpt acc start g rs) :
    e ∈ acc ∨ ∃ i r, rs[i]? = some r ∧ Touches r e.1
      ∧ e.2 = g + i ∧ start ≤ e.2 := by
  induction rs generalizing acc g with
  | nil =>
    exact Or.inl he
  | cons r rs ih =>
    have he2 : e ∈ scanDpt (if touchesB r r.page
        && (Model.alookup acc r.page).isNone
        && decide (start ≤ g)
      then acc ++ [(r.page, g)] else acc) start (g + 1) rs :=
      he
    cases ih he2 with
    | inl hacc =>
      cases hc : (touchesB r r.page
          && (Model.alookup acc r.page).isNone
          && decide (start ≤ g)) with
      | false =>
        rw [hc] at hacc
        exact Or.inl hacc
      | true =>
        rw [hc] at hacc
        cases List.mem_append.mp hacc with
        | inl h1 =>
          exact Or.inl h1
        | inr h1 =>
          have heq : e = (r.page, g) := by
            have h2 : e ∈ [(r.page, g)] := h1
            exact List.mem_singleton.mp h2
          have ht : Touches r e.1 := by
            have h3 : touchesB r r.page = true :=
              (Bool.and_eq_true_iff.mp
                (Bool.and_eq_true_iff.mp hc).1).1
            have h4 : Touches r r.page := touchesB_true.mp h3
            rw [heq]
            exact h4
          have hs2 : start ≤ e.2 := by
            have h3 : decide (start ≤ g) = true :=
              (Bool.and_eq_true_iff.mp hc).2
            have h4 : start ≤ g := of_decide_eq_true h3
            rw [heq]
            exact h4
          exact Or.inr ⟨0, r, by simp, ht, by simp [heq], hs2⟩
    | inr hscan =>
      obtain ⟨i, r', hr', ht', h2, hs2⟩ := hscan
      exact Or.inr ⟨i + 1, r', by
        rw [List.getElem?_cons_succ]; exact hr', ht', by omega,
        hs2⟩

/-- **Retention**: the rebuilt recLSN of any page is a
retained durable position whose record touches the
page, and every truncation bound in force is at most
it — truncation never removes the record at a rebuilt
recLSN (nor anything from it onward that the scan
used). -/
theorem anaRecLsn_retained {tw : TState} (h : TInv tw)
    {p q : Nat} (hq : anaRecLsn tw p = some q) :
    ∃ r, (hist tw)[q]? = some r ∧ Touches r p
      ∧ tw.w.deleted ≤ q
      ∧ q < tw.w.deleted + (durableRecs tw.w.d).length
      ∧ ∀ T ∈ bounds tw, T ≤ q := by
  have hmem : (p, q) ∈ anaDpt tw := Model.mem_of_alookup hq
  cases scanDpt_mem hmem with
  | inl hseed =>
    obtain ⟨r₀, hr₀, ht₀, hb₀, hd₀⟩ := h.snapOk (p, q) hseed
    exact ⟨r₀, hr₀, ht₀, hd₀, h.snapDurable (p, q) hseed, hb₀⟩
  | inr hscan =>
    obtain ⟨i, r₀, hr₀, ht₀, hq2, hstart⟩ := hscan
    have hq2' : q = tw.w.deleted + i := hq2
    have hstart' : tw.snapBegin ≤ q := hstart
    refine ⟨r₀, ?_, ht₀, by omega, ?_, ?_⟩
    · rw [hq2', hist_durable h i
        (index_lt_of_getElem?_some hr₀)]
      exact hr₀
    · have hi := index_lt_of_getElem?_some hr₀
      omega
    · intro T hT
      have hb := h.boundsBegin T hT
      omega

/-- The record at a retained history position in the
durable range is the durable record there. -/
theorem durable_at_of_hist {tw : TState} (h : TInv tw)
    {q : Nat} {r : LogRec} (hr : (hist tw)[q]? = some r)
    (h1 : tw.w.deleted ≤ q)
    (h2 : q < tw.w.deleted + (durableRecs tw.w.d).length) :
    (durableRecs tw.w.d)[q - tw.w.deleted]? = some r := by
  have hi : q - tw.w.deleted < (durableRecs tw.w.d).length := by
    omega
  have e1 := hist_durable h (q - tw.w.deleted) hi
  have e2 : tw.w.deleted + (q - tw.w.deleted) = q := by omega
  rw [e2] at e1
  rwa [e1] at hr

/-- The first-touch scan, reaching a touching record
whose global position is `q`, returns it: positions
before it are below `q` and are skipped on the
position test alone. -/
theorem firstTouchFrom_at {p q : Nat} {rs : List LogRec}
    {g i : Nat} {r : LogRec} (hr : rs[i]? = some r)
    (ht : Touches r p) (hqi : q = g + i) :
    firstTouchFrom p q rs g = some (q, r) := by
  induction rs generalizing g i with
  | nil =>
    simp at hr
  | cons r₀ rs ih =>
    cases i with
    | zero =>
      have hr0 : r = r₀ := by
        have h2 : (r₀ :: rs)[0]? = some r₀ := by
          simp
        rw [h2] at hr
        exact (Option.some.inj hr).symm
      subst hr0
      have hcond : (decide (q ≤ g) && touchesB r p)
          = true := by
        have ht2 : touchesB r p = true := touchesB_true.mpr ht
        rw [ht2]
        simp [hqi]
      show (if decide (q ≤ g) && touchesB r p
        then some (g, r)
        else firstTouchFrom p q rs (g + 1)) = some (q, r)
      rw [hcond]
      simp [hqi]
    | succ i =>
      have hr' : rs[i]? = some r := by
        have h2 := hr
        rwa [List.getElem?_cons_succ] at h2
      have hb : (decide (q ≤ g) && touchesB r₀ p)
          = false := by
        have hng : ¬ q ≤ g := by omega
        simp [hng]
      show (if decide (q ≤ g) && touchesB r₀ p
        then some (g, r₀)
        else firstTouchFrom p q rs (g + 1)) = some (q, r)
      rw [hb]
      exact ih hr' (by omega)

/-- **Coverage at an FPI recLSN**: when the record at
the rebuilt recLSN is itself a PageImage, the page is
covered — redo's first touch installs it wholesale. -/
theorem coverage_of_fpi_at_recLsn {tw : TState} (h : TInv tw)
    {p q : Nat} {r : LogRec} (hq : anaRecLsn tw p = some q)
    (hr : (hist tw)[q]? = some r) (hk : r.kind = .pageImage) :
    covered tw p = true := by
  obtain ⟨r₀, hr₀, ht₀, hd₀, hlt₀, -⟩ :=
    anaRecLsn_retained h hq
  have hrr : r₀ = r := by
    rw [hr] at hr₀
    exact (Option.some.inj hr₀).symm
  rw [hrr] at hr₀ ht₀
  have hd : (durableRecs tw.w.d)[q - tw.w.deleted]?
      = some r :=
    durable_at_of_hist h hr₀ hd₀ hlt₀
  have hft : firstTouchFrom p q (durableRecs tw.w.d)
        tw.w.deleted = some (q, r) :=
    firstTouchFrom_at hd ht₀ (by omega)
  unfold covered
  rw [hq]
  show (match firstTouchFrom p q (durableRecs tw.w.d)
        tw.w.deleted with
      | some (_, r') => decide (r'.kind = .pageImage)
      | none => false) = true
  rw [hft]
  show decide (r.kind = .pageImage) = true
  rw [hk]
  rfl

/-- **The span shape**: when the record at the rebuilt
recLSN is a span, an FPI for the page still exists
earlier in the same epoch — the FPI is never missing;
what the (α)/(γ) shapes break is only its position
relative to the rebuilt recLSN (it predates it, so
redo reaches the span first, and in shape (γ) the
truncation bound has already unlinked it). -/
theorem span_shape {tw : TState} (h : TInv tw)
    {p q : Nat} {r : LogRec} (hq : anaRecLsn tw p = some q)
    (hr : (hist tw)[q]? = some r) (hk : r.kind = .update) :
    ∃ g' r', (hist tw)[g']? = some r' ∧ IsFpi r' p ∧ g' < q
      ∧ ∀ i ri, (hist tw)[i]? = some ri → g' < i → i ≤ q →
        ri.kind ≠ .endCheckpoint := by
  obtain ⟨r₀, hr₀, ht₀, -, -, -⟩ := anaRecLsn_retained h hq
  have hrr : r₀ = r := by
    rw [hr] at hr₀
    exact (Option.some.inj hr₀).symm
  rw [hrr] at hr₀ ht₀
  obtain ⟨g', r', hr', hf', hlt', hne'⟩ := h.spanOk q r hr hk
  refine ⟨g', r', hr', ?_, hlt', hne'⟩
  have hp : r.page = p := ht₀.2
  rwa [hp] at hf'

/-- **The commissioned coverage invariant is FALSE**:
there is a reachable, invariant-carrying state with a
torn page that is not covered (shape (γ); shape (α) is
pinned by `alpha_torn_uncovered`).  The strongest true
forms are `epoch_first_touch`, `anaRecLsn_retained`,
`coverage_of_fpi_at_recLsn`, and `span_shape`. -/
theorem naive_coverage_falsified :
    ¬ (∀ tw : TState, TReachable tw → TInv tw →
      ∀ p ∈ tw.torn, covered tw p = true) := by
  intro hall
  have hcov := hall gammaFinal gamma_reachable
    (t_inv_of_execution gamma_reachable) 7
    gamma_torn_uncovered.1
  rw [gamma_torn_uncovered.2] at hcov
  cases hcov


end TornPages
