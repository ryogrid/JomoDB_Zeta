/-
  Analysis — analysis correctness (PROOF-PLAN.md §6.2 item 4,
  TODO-PROOF.md S4.3).

  §6.2.4: the analysis scan — from `B`, the BeginCheckpoint
  LSN of the checkpoint `open` seeded from (or the §6.5
  reconstruction scan when both meta copies are invalid) —
  over the valid prefix yields the **true ATT/DPT at the
  prefix end**: a transaction is a loser iff it has records
  in the prefix and no Commit; its outcome
  (committing/committed) matches its records; the DPT's
  recLSNs are the true first-dirty LSNs.

  ## Where the pass is defined

  No analysis pass exists in the proof tree to prove things
  about: the S0.6 durable model's records
  (`Proofs/Durable.lean`) carry only a kind and a page — no
  transaction id, no checkpoint snapshot — so no ATT can be
  computed from them at all, and `P2Statement`'s `losersOf`
  is the semantic route over runtime labels, not the
  record-level pass. The pass is therefore defined here, as
  a pure model function over the implementation's own
  decoded record type `JomoDB.LogRecord` (the codec-tied
  format of S1.3: `txId`, `prevLsn`, `undoNextLsn`, the
  EndCheckpoint ATT/DPT snapshots), mirroring the
  implementation's analysis in `JomoDB/Recovery.lean`
  branch for branch:

  - the per-record step `applyRec` is
    `Recovery.applyAnalysisRecord` (DPT first — a
    page-touching record inserts its page at the record's
    LSN if absent — then the per-type ATT rules; system
    records with `txId = 0` never touch the ATT;
    EndCheckpoint records are the caller's business there
    and a no-op here);
  - the seed `adopt` is `Recovery.adoptSnapshot` (the
    snapshot's ATT/DPT become the tables; an Aborting
    entry's `undoNextLsn`, which the codec does not carry,
    is resolved from the record at its last LSN — a CLR
    dictates its own, an Abort record the record before
    it, anything else the record itself);
  - the scan driver is `analyzeLog`'s forward scan: seed
    from a checkpoint, scan from its begin LSN to the end
    of the valid prefix. `analyzeLog`'s restart rule
    (04 §4.2 — a newer EndCheckpoint found mid-scan
    restarts the scan from its begin with its snapshot) is
    *absorbed*, not modelled step by step: under snapshot
    correctness (below) every restart lands on the same
    tables, because a scan seeded with the true tables at
    any point of the prefix and run to the end yields the
    true tables at the end (the master lemma,
    `scanFrom_eq_trueTables`). The two endpoints are
    proved: seeding from a named/last checkpoint
    (`seeded_scan_lookup_eq_true`) and the §6.5
    reconstruction, which seeds from the *last*
    EndCheckpoint in the retained log or, when there is
    none, runs the empty-snapshot scan
    (`reconstruction_lookup_eq_true`,
    `reconstruction_no_ckpt`).

  "True" throughout: the tables the **unseeded fold over
  the whole prefix** computes (`trueTables R`) — the
  prefix's own semantics, no checkpoint involved. The
  characterisation theorems at the end of the module pin
  those tables to the records themselves (§6.2.4's three
  clauses), so "true" is not merely "whatever the fold
  says".

  ## LSN convention

  As everywhere in this tree (S0.6/S0.7), a record's LSN
  is its index in the retained stream, shifted by the
  scan's base: the record at list position `i` of a scan
  started at `base` has LSN `base + i`. The
  implementation's byte-offset LSNs are the scanner/codec
  layer's business (S1.4); every use analysis makes of an
  LSN — equality, order, min — is index-faithful. A
  snapshot's LSN fields are read in the same index space.

  ## Two modelling choices, recorded

  1. **Committing entries' `undoNextLsn`.** The
     implementation's two sites disagree: the per-record
     step leaves a committing entry's `undoNextLsn` at
     whatever the transaction's updates last set, while
     snapshot adoption sets it to `0`. The field is dead
     for a winner — undo walks only Running/Aborting
     entries (04 §3; `RecoveryResult.undoCount`'s doc) —
     and the snapshot codec does not carry it, so adoption
     *must* invent a value. The model adopts the adoption
     convention (a Commit record sets `undoNextLsn := 0`),
     which is the only choice under which seeded and
     unseeded analysis agree on the nose.
  2. **Presence, not the `firstLsn = 0` sentinel.** The
     implementation detects a transaction's first record
     by the entry's `firstLsn` still being `0`. The model
     uses association-list presence instead. The two agree
     except for a transaction whose first record sits at
     LSN `0` and has a second record — there the sentinel
     conflates "unset" with the genesis offset. The
     model's reading is the design's stated one (04 §3:
     `firstLsn` is the transaction's first record).

  ## Hypotheses the theorems carry

  - **Snapshot correctness** (for the seeded forms): the
    checkpoint's ATT/DPT snapshot, read through `adopt`,
    is the true tables at its begin LSN `B` — i.e. the
    snapshot equals the unseeded fold over `R.take B`.
    This is the writer-side fact the checkpoint protocol
    maintains (design `03` §4: the protocol quiesces
    appends, writes Begin, then snapshots — "the
    snapshots describe the state at the Begin",
    `JomoDB/Checkpoint.lean`); it is a hypothesis here,
    not a theorem of this module.
  - **No write after abort** (`NoWriteAfterAbort`, for
    snapshot adoption only): once a transaction has a CLR
    or Abort record in the prefix, its later records are
    CLRs or its End record — undo is the only writer of
    an aborting transaction. The unseeded characterisations
    and the master lemma need no such hypothesis; it is
    exactly what makes `adoptSnapshot`'s one-record
    `undoNextLsn` resolution (which reads only the record
    *at* the entry's last LSN) agree with the fold, whose
    aborting `undoNextLsn` is dictated by the last
    CLR/Abort record: under the hypothesis the two records
    coincide.
-/

import JomoDB.LogRecord
import Proofs.Model
import Proofs.WellFormed

namespace Analysis

open Model JomoDB

/-! ### The tables -/

/-- One ATT entry as the model analysis leaves it: the
mirror of `JomoDB.Recovery.TxAttState`, with LSNs as
stream indices (see the header's convention). The
default entry — status `running`, all LSNs `0` — is the
implementation's `{}`. -/
structure AttState where
  status : AttStatus := .running
  firstLsn : Nat := 0
  lastLsn : Nat := 0
  undoNextLsn : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The analysis tables under construction: the ATT,
keyed by transaction, and the DPT, keyed by page with
the page's recLSN as value. Association lists, as
everywhere in this tree; the implementation's
`Std.TreeMap`s are read through lookups, and every
theorem below is stated through lookups or about the
fold, so the representation order never matters. -/
structure Tables where
  att : List (JomoDB.TxId × AttState) := []
  dpt : List (JomoDB.PageId × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- The empty tables: the unseeded scan's seed, and the
§6.5 reconstruction's seed when the retained log holds
no EndCheckpoint. -/
def emptyTables : Tables := ⟨[], []⟩

/-- One entry of a checkpoint ATT snapshot, at the
model's index-LSN reading: what `adopt` consumes. The
codec's `AttEntry` carries no `undoNextLsn` — adoption
reconstructs it (`adoptAttEntry` below). -/
structure SnapEntry where
  status : AttStatus := .running
  firstLsn : Nat := 0
  lastLsn : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The snapshot projection of a table entry: drop the
`undoNextLsn` the codec cannot carry. -/
def snapEntryOf (e : AttState) : SnapEntry :=
  ⟨e.status, e.firstLsn, e.lastLsn⟩

/-- A codec `AttEntry` read at the model's index-LSN
convention. -/
def snapOfAttEntry (e : AttEntry) : SnapEntry :=
  ⟨e.status, e.firstLsn.toNat, e.lastLsn.toNat⟩

/-! ### Record classification (mirrors `Recovery.lean`) -/

/-- Page-bearing record types (`Recovery.isPageBearing`):
the types whose records change a page's bytes. -/
def isPageBearing (t : LogRecordType) : Bool :=
  t == .update || t == .clr || t == .pageImage
    || t == .pageRewrite

/-- Whether a record actually touches a page for DPT
purposes (`Recovery.touchesPage`): a CLR with no spans
(the dummy and fallback CLRs, page 0) touches no page;
every other page-bearing record does. -/
def touchesPage (r : LogRecord) : Bool :=
  if r.type == .clr && r.spans.isEmpty then false
  else isPageBearing r.type

/-- The ATT-affecting record types: a record of one of
these types creates or updates its transaction's ATT
entry and sets the entry's `firstLsn`/`lastLsn`. (`end`
is deliberately absent: it *removes* the entry.
Checkpoint and FSM records never touch the ATT.) -/
def isTxType (t : LogRecordType) : Bool :=
  t == .update || t == .pageImage || t == .pageRewrite
    || t == .clr || t == .commit || t == .abort

/-- The status-bearing record types: a record of one of
these types fixes its transaction's outcome in the ATT
(Commit → committing; CLR/Abort → aborting). -/
def isStatusType (t : LogRecordType) : Bool :=
  t == .commit || t == .clr || t == .abort

/-! ### The per-record step -/

/-- One transaction's entry after one of its records:
`Recovery.applyAnalysisRecord`'s ATT half, as a function
of the previous entry (`none` = no entry yet). The
record's `lsn` is its stream index (the header's
convention). Checkpoint/FSM records leave the entry
untouched; `end` removes it. On Commit the entry's
`undoNextLsn` is set to `0` — the adoption convention
of the header's modelling choice 1. -/
def stepTx (e : Option AttState) (lsn : Nat) (r : LogRecord) :
    Option AttState :=
  match r.type with
  | .update | .pageImage | .pageRewrite =>
    let e0 : AttState := e.getD {}
    let e1 : AttState :=
      if e.isNone then { e0 with firstLsn := lsn } else e0
    let e2 : AttState := { e1 with lastLsn := lsn }
    some (if e1.status == .running
      then { e2 with undoNextLsn := lsn } else e2)
  | .clr =>
    let e0 : AttState := e.getD {}
    let e1 : AttState :=
      if e.isNone then { e0 with firstLsn := lsn } else e0
    some { { { e1 with lastLsn := lsn } with
      status := .aborting } with
      undoNextLsn := r.undoNextLsn.toNat }
  | .commit =>
    let e0 : AttState := e.getD {}
    let e1 : AttState :=
      if e.isNone then { e0 with firstLsn := lsn } else e0
    some { { { e1 with lastLsn := lsn } with
      status := .committing } with undoNextLsn := 0 }
  | .abort =>
    let e0 : AttState := e.getD {}
    let e1 : AttState :=
      if e.isNone then { e0 with firstLsn := lsn } else e0
    some { { { e1 with lastLsn := lsn } with
      status := .aborting } with
      undoNextLsn := r.prevLsn.toNat }
  | .«end» => none
  | .beginCheckpoint | .endCheckpoint | .fsmSnapshot => e

/-- The ATT after one record: system records
(`txId = 0`) never touch it; any other record updates
its own transaction's entry through `stepTx` (an `end`
record removes it). -/
def applyAtt (att : List (JomoDB.TxId × AttState))
    (lsn : Nat) (r : LogRecord) :
    List (JomoDB.TxId × AttState) :=
  if r.txId == 0 then att
  else match stepTx (alookup att r.txId) lsn r with
    | some e => aset att r.txId e
    | none => aremove att r.txId

/-- Does this record dirty a page the tables do not
already hold? The DPT half of the per-record step. -/
def dptHit (tb : Tables) (r : LogRecord) : Bool :=
  touchesPage r && (alookup tb.dpt r.pageId).isNone

/-- The tables after one record (`applyRec` =
`Recovery.applyAnalysisRecord`, whole): the DPT gains
the record's page at the record's LSN if the record
touches a page that is not already dirty; the ATT moves
through `applyAtt`. -/
def applyRec (tb : Tables) (lsn : Nat) (r : LogRecord) :
    Tables :=
  { att := applyAtt tb.att lsn r,
    dpt := if dptHit tb r then aset tb.dpt r.pageId lsn
      else tb.dpt }

/-! ### Lookup facts for one step -/

/-- One record's ATT step, read at the record's own
transaction: the entry moves through `stepTx` (system
records are the identity — and `stepTx` at key `0` is
never consulted, since the fold only routes a record to
its own key). -/
theorem alookup_applyAtt_self (att : List (JomoDB.TxId × AttState))
    (lsn : Nat) (r : LogRecord) (h0 : r.txId ≠ 0) :
    alookup (applyAtt att lsn r) r.txId
      = stepTx (alookup att r.txId) lsn r := by
  unfold applyAtt
  rw [if_neg (by simpa using h0)]
  cases h : stepTx (alookup att r.txId) lsn r with
  | some e => rw [alookup_aset_self]
  | none => rw [alookup_aremove_self]

/-- One record's ATT step, read at any other
transaction: nothing changes. -/
theorem alookup_applyAtt_of_ne
    (att : List (JomoDB.TxId × AttState)) (lsn : Nat)
    (r : LogRecord) {U : JomoDB.TxId} (hU : U ≠ r.txId) :
    alookup (applyAtt att lsn r) U = alookup att U := by
  unfold applyAtt
  by_cases h0 : r.txId == 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    cases stepTx (alookup att r.txId) lsn r with
    | some e => exact alookup_aset_of_ne att e hU
    | none => exact alookup_aremove_of_ne att hU

/-- One record's DPT step, read at the record's own
page: a touching record on a clean page sets the
recLSN; anything else leaves the lookup as it was. -/
theorem alookup_applyRec_dpt (tb : Tables) (lsn : Nat)
    (r : LogRecord) :
    alookup (applyRec tb lsn r).dpt r.pageId
      = if dptHit tb r then some lsn
        else alookup tb.dpt r.pageId := by
  unfold applyRec
  by_cases h : dptHit tb r = true
  · rw [if_pos h, if_pos h, alookup_aset_self]
  · rw [if_neg h, if_neg h]

/-- One record's DPT step, read at any other page:
nothing changes. -/
theorem alookup_applyRec_dpt_of_ne (tb : Tables)
    (lsn : Nat) (r : LogRecord) {p : JomoDB.PageId}
    (hp : p ≠ r.pageId) :
    alookup (applyRec tb lsn r).dpt p = alookup tb.dpt p := by
  unfold applyRec
  by_cases h : dptHit tb r = true
  · rw [if_pos h]
    exact alookup_aset_of_ne tb.dpt lsn hp
  · rw [if_neg h]

/-! ### The scan: a fold over LSN-tagged records -/

/-- A record list with each record tagged by its LSN:
the record at position `i` of a scan started at `base`
gets LSN `base + i`. -/
def tagFrom (base : Nat) : List LogRecord → List (Nat × LogRecord)
  | [] => []
  | r :: rs => (base, r) :: tagFrom (base + 1) rs

/-- The fold over a tagged list: apply each record at
its tagged LSN, in order. -/
def analyzeTagged (seed : Tables) :
    List (Nat × LogRecord) → Tables
  | [] => seed
  | (lsn, r) :: rs => analyzeTagged (applyRec seed lsn r) rs

/-- The analysis scan: fold `R` onto `seed`, the record
at position `i` at LSN `base + i`. This is the model's
`analyzeLog` forward scan (the header's restart
discussion applies). -/
def analyzeFrom (seed : Tables) (base : Nat)
    (R : List LogRecord) : Tables :=
  analyzeTagged seed (tagFrom base R)

/-- **The true tables of a prefix**: the unseeded fold
over the whole prefix — the standard §6.2.4's seeded
scans are measured against. -/
def trueTables (R : List LogRecord) : Tables :=
  analyzeFrom emptyTables 0 R

/-- Tagging splits over append, at the shifted base. -/
theorem tagFrom_append (base : Nat) (R₁ R₂ : List LogRecord) :
    tagFrom base (R₁ ++ R₂)
      = tagFrom base R₁ ++ tagFrom (base + R₁.length) R₂ := by
  induction R₁ generalizing base with
  | nil => simp [tagFrom]
  | cons r rs ih =>
    simp only [List.cons_append, tagFrom, List.length_cons]
    rw [show base + (rs.length + 1) = base + 1 + rs.length
      from by omega, ih]

/-- The tagged fold splits over append. -/
theorem analyzeTagged_append (seed : Tables)
    (L₁ L₂ : List (Nat × LogRecord)) :
    analyzeTagged seed (L₁ ++ L₂)
      = analyzeTagged (analyzeTagged seed L₁) L₂ := by
  induction L₁ generalizing seed with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨lsn, r⟩ := p
    simp only [List.cons_append, analyzeTagged]
    exact ih _

/-- **Fold composition** (the analysis form of the
master lemma): scanning a concatenation is scanning the
parts in sequence, the second at its shifted base. -/
theorem analyzeFrom_append (seed : Tables) (base : Nat)
    (R₁ R₂ : List LogRecord) :
    analyzeFrom seed base (R₁ ++ R₂)
      = analyzeFrom (analyzeFrom seed base R₁)
          (base + R₁.length) R₂ := by
  unfold analyzeFrom
  rw [tagFrom_append, analyzeTagged_append]

/-- A tagged record is a record of the list, at the
position its tag names. -/
theorem mem_tagFrom (base i : Nat) (r : LogRecord)
    (R : List LogRecord) :
    (i, r) ∈ tagFrom base R
      ↔ base ≤ i ∧ i < base + R.length
        ∧ R[i - base]? = some r := by
  induction R generalizing base i with
  | nil => simp [tagFrom]
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    constructor
    · intro h
      simp only [tagFrom, List.mem_cons] at h
      cases h with
      | inl h =>
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        have h1' : i = base := h1
        have h2' : r = x := h2
        refine ⟨by omega, by omega, ?_⟩
        have hsub : i - base = 0 := by omega
        rw [hsub, List.getElem?_cons_zero, h2']
      | inr h =>
        have h' := (ih (base + 1) i).mp h
        obtain ⟨hb, hlt, hget⟩ := h'
        refine ⟨by omega, by omega, ?_⟩
        have hi : i - base = (i - (base + 1)) + 1 := by omega
        rw [hi, List.getElem?_cons_succ]
        exact hget
    · intro h
      obtain ⟨hb, hlt, hget⟩ := h
      simp only [tagFrom, List.mem_cons]
      by_cases hi : i = base
      · left
        subst hi
        simp only [Nat.sub_self] at hget
        rw [List.getElem?_cons_zero] at hget
        cases hget
        rfl
      · right
        apply (ih (base + 1) i).mpr
        refine ⟨by omega, by omega, ?_⟩
        have hi : i - base = (i - (base + 1)) + 1 := by omega
        rw [hi, List.getElem?_cons_succ] at hget
        exact hget

/-- Tagged LSNs strictly increase along the list: the
fold's positions are ordered. -/
theorem pairwise_tagFrom (base : Nat) (R : List LogRecord) :
    List.Pairwise (fun a b : Nat × LogRecord => a.1 < b.1)
      (tagFrom base R) := by
  induction R generalizing base with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [tagFrom, List.pairwise_cons]
    constructor
    · intro a ha
      have h' := (mem_tagFrom (base + 1) a.1 a.2 xs).mp ha
      omega
    · exact ih _

/-! ### Locality: one key at a time

The fold's ATT at `T` depends only on the seed's entry
at `T` and on `T`'s own records; the DPT at `p` only on
the seed's entry at `p` and on the records touching
`p`. These two facts carry both the characterisations
below and the seed-congruence the adoption theorem
uses. -/

/-- The single-transaction fold: `T`'s entry after a
tagged list of (only) its own records. -/
def attFold (e : Option AttState) :
    List (Nat × LogRecord) → Option AttState
  | [] => e
  | (lsn, r) :: rs => attFold (stepTx e lsn r) rs

/-- The single-page fold: `p`'s recLSN after a tagged
list of (only) records touching `p` — the seed's value
if it has one, else the first record's LSN. -/
def dptFold (e : Option Nat) :
    List (Nat × LogRecord) → Option Nat
  | [] => e
  | (lsn, _) :: rs =>
    match e with
    | some v => some v
    | none => dptFold (some lsn) rs

/-- The single-transaction fold over one more record. -/
theorem attFold_cons (e : Option AttState) (lsn : Nat)
    (r : LogRecord) (M : List (Nat × LogRecord)) :
    attFold e ((lsn, r) :: M)
      = attFold (stepTx e lsn r) M := rfl

/-- **ATT locality.** For `T ≠ 0`, the fold's ATT at
`T` is the single-transaction fold of the seed's entry
at `T` over `T`'s records alone. -/
theorem att_local (seed : Tables)
    (L : List (Nat × LogRecord)) {T : JomoDB.TxId}
    (hT : T ≠ 0) :
    alookup (analyzeTagged seed L).att T
      = attFold (alookup seed.att T)
          (L.filter (fun p => p.2.txId == T)) := by
  induction L generalizing seed with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨lsn, r⟩ := p
    simp only [analyzeTagged]
    rw [ih]
    by_cases hTx : (r.txId == T) = true
    · have hTx' : r.txId = T := by simpa using hTx
      have hstep : alookup (applyRec seed lsn r).att T
          = stepTx (alookup seed.att T) lsn r := by
        have h := alookup_applyAtt_self seed.att lsn r
          (hTx'.symm ▸ hT)
        rwa [hTx'] at h
      rw [hstep]
      simp only [List.filter_cons, hTx, if_true]
      rw [attFold_cons]
    · have hne : T ≠ r.txId := by
        intro hh
        apply hTx
        rw [hh]
        simp
      have hstep : alookup (applyRec seed lsn r).att T
          = alookup seed.att T :=
        alookup_applyAtt_of_ne seed.att lsn r hne
      rw [hstep]
      have hF : (r.txId == T) = false := by simpa using hTx
      simp [hF]

/-- A set DPT seed is never overwritten. -/
theorem dptFold_some (v : Nat) (M : List (Nat × LogRecord)) :
    dptFold (some v) M = some v := by
  cases M with
  | nil => rfl
  | cons p ps =>
    obtain ⟨lsn, r⟩ := p
    rfl

/-- The unset DPT fold is the first record's LSN. -/
theorem dptFold_none (M : List (Nat × LogRecord)) :
    dptFold none M = M.head?.map Prod.fst := by
  cases M with
  | nil => rfl
  | cons p ps =>
    obtain ⟨lsn, r⟩ := p
    simp only [dptFold, List.head?_cons, Option.map_some]
    exact dptFold_some lsn ps

/-- The single-page fold over one more record: a set
seed wins; an unset seed takes the record's LSN. -/
theorem dptFold_cons_step (e : Option Nat) (lsn : Nat)
    (r : LogRecord) (M : List (Nat × LogRecord)) :
    dptFold e ((lsn, r) :: M)
      = if e.isNone then some lsn else e := by
  cases e with
  | none =>
    simp only [dptFold, Option.isNone_none, if_true]
    exact dptFold_some lsn M
  | some v =>
    simp only [Option.isNone_some, if_false]
    exact dptFold_some v ((lsn, r) :: M)

/-- **DPT locality.** The fold's DPT at `p` is the
single-page fold of the seed's entry at `p` over the
records touching `p` alone. -/
theorem dpt_local (seed : Tables)
    (L : List (Nat × LogRecord)) (p : JomoDB.PageId) :
    alookup (analyzeTagged seed L).dpt p
      = dptFold (alookup seed.dpt p)
          (L.filter (fun q => touchesPage q.2
            && q.2.pageId == p)) := by
  induction L generalizing seed with
  | nil => rfl
  | cons q ps ih =>
    obtain ⟨lsn, r⟩ := q
    simp only [analyzeTagged]
    rw [ih]
    by_cases hHit : (touchesPage r && r.pageId == p) = true
    · obtain ⟨ht, hp⟩ : touchesPage r = true
          ∧ (r.pageId == p) = true := by
        rwa [Bool.and_eq_true] at hHit
      have hp' : r.pageId = p := by simpa using hp
      subst hp'
      simp only [List.filter_cons, hHit, if_true]
      rw [dptFold_cons_step]
      have hstep : alookup (applyRec seed lsn r).dpt r.pageId
          = if dptHit seed r then some lsn
            else alookup seed.dpt r.pageId :=
        alookup_applyRec_dpt seed lsn r
      rw [hstep]
      by_cases hseed : (alookup seed.dpt r.pageId).isNone = true
      · have hnone : alookup seed.dpt r.pageId = none := by
          cases hlk : alookup seed.dpt r.pageId with
          | none => rfl
          | some v =>
            rw [hlk] at hseed
            simp at hseed
        have hhit : dptHit seed r = true := by
          unfold dptHit
          rw [ht, hnone]
          rfl
        rw [if_pos hhit, if_pos hseed, dptFold_some]
      · have hsome : ∃ v, alookup seed.dpt r.pageId
            = some v := by
          cases hlk : alookup seed.dpt r.pageId with
          | none =>
            rw [hlk] at hseed
            simp at hseed
          | some v => exact ⟨v, rfl⟩
        obtain ⟨v, hv⟩ := hsome
        have hhit : dptHit seed r = false := by
          unfold dptHit
          rw [hv]
          simp
        have hhit' : ¬ (dptHit seed r = true) := by
          simpa using hhit
        rw [if_neg hhit', hv]
        simp only [Option.isNone_some, if_false]
        exact dptFold_some v _
    · by_cases hpp : r.pageId = p
      · subst hpp
        have ht : touchesPage r = false := by
          cases htr : touchesPage r with
          | false => rfl
          | true =>
            exfalso
            apply hHit
            rw [htr]
            simp
        have hhit' : ¬ (dptHit seed r = true) := by
          unfold dptHit
          rw [ht]
          simp
        have hdpt : (applyRec seed lsn r).dpt = seed.dpt := by
          show (if dptHit seed r then aset seed.dpt r.pageId lsn
            else seed.dpt) = seed.dpt
          rw [if_neg hhit']
        rw [hdpt]
        simp [List.filter_cons, ht]
      · have hstep : alookup (applyRec seed lsn r).dpt p
            = alookup seed.dpt p :=
          alookup_applyRec_dpt_of_ne seed lsn r
            (fun hh => hpp hh.symm)
        rw [hstep]
        have hF : (r.pageId == p) = false := by
          simpa using hpp
        have hF2 : (touchesPage r && r.pageId == p) = false := by
          rw [hF]
          simp
        simp [List.filter_cons, hF2]

/-! ### The master lemma: a correct seed at `B` scans to
the truth -/

/-- The fold at one ATT key, over a scan range: the
locality fact restated for `analyzeFrom`. -/
theorem analyzeFrom_att (seed : Tables) (base : Nat)
    (R : List LogRecord) {T : JomoDB.TxId} (hT : T ≠ 0) :
    alookup (analyzeFrom seed base R).att T
      = attFold (alookup seed.att T)
          ((tagFrom base R).filter (fun p => p.2.txId == T)) :=
  att_local seed (tagFrom base R) hT

/-- The fold at one DPT key, over a scan range. -/
theorem analyzeFrom_dpt (seed : Tables) (base : Nat)
    (R : List LogRecord) (p : JomoDB.PageId) :
    alookup (analyzeFrom seed base R).dpt p
      = dptFold (alookup seed.dpt p)
          ((tagFrom base R).filter (fun q => touchesPage q.2
            && q.2.pageId == p)) :=
  dpt_local seed (tagFrom base R) p

/-- Seed congruence at one ATT key: the scan's result
at `T` depends on the seed only through its entry at
`T`. -/
theorem analyzeFrom_att_congr {seed₁ seed₂ : Tables}
    (base : Nat) (R : List LogRecord) {T : JomoDB.TxId}
    (hT : T ≠ 0)
    (h : alookup seed₁.att T = alookup seed₂.att T) :
    alookup (analyzeFrom seed₁ base R).att T
      = alookup (analyzeFrom seed₂ base R).att T := by
  rw [analyzeFrom_att seed₁ base R hT,
    analyzeFrom_att seed₂ base R hT, h]

/-- Seed congruence at one DPT key. -/
theorem analyzeFrom_dpt_congr {seed₁ seed₂ : Tables}
    (base : Nat) (R : List LogRecord) (p : JomoDB.PageId)
    (h : alookup seed₁.dpt p = alookup seed₂.dpt p) :
    alookup (analyzeFrom seed₁ base R).dpt p
      = alookup (analyzeFrom seed₂ base R).dpt p := by
  rw [analyzeFrom_dpt seed₁, analyzeFrom_dpt seed₂, h]

/-- **The master lemma** (§6.2.4's scan claim, exact
form): a scan seeded with the true tables at `B` and
run over the rest of the prefix yields the true tables
of the whole prefix. -/
theorem scanFrom_eq_trueTables (R : List LogRecord)
    (B : Nat) (hB : B ≤ R.length) (seed : Tables)
    (hseed : seed = trueTables (R.take B)) :
    analyzeFrom seed B (R.drop B) = trueTables R := by
  subst hseed
  have hlen : (R.take B).length = B := by
    rw [List.length_take, Nat.min_eq_left hB]
  have happ := analyzeFrom_append emptyTables 0
    (R.take B) (R.drop B)
  rw [List.take_append_drop] at happ
  unfold trueTables
  rw [hlen, Nat.zero_add] at happ
  exact happ.symm

/-! ### Projections of a tagged list

The characterisations read a transaction's records
through three projections: its first record, its last
record, and its last status-bearing record. -/

/-- The first ATT-affecting record of a tagged list. -/
def firstTx : List (Nat × LogRecord) → Option (Nat × LogRecord)
  | [] => none
  | p :: ps => if isTxType p.2.type then some p else firstTx ps

/-- The last ATT-affecting record of a tagged list. -/
def lastTx : List (Nat × LogRecord) → Option (Nat × LogRecord)
  | [] => none
  | p :: ps => (lastTx ps).or
    (if isTxType p.2.type then some p else none)

/-- The last status-bearing record of a tagged list. -/
def lastStatus :
    List (Nat × LogRecord) → Option (Nat × LogRecord)
  | [] => none
  | p :: ps => (lastStatus ps).or
    (if isStatusType p.2.type then some p else none)

/-- A status-bearing record is ATT-affecting. -/
theorem isTxType_of_isStatusType {t : LogRecordType}
    (h : isStatusType t = true) : isTxType t = true := by
  cases t <;> simp_all [isStatusType, isTxType]

theorem or_eq_none {α : Type} {o o' : Option α} :
    o.or o' = none ↔ o = none ∧ o' = none := by
  cases o <;> cases o' <;> simp

theorem if_some_none_eq_none {c : Bool}
    {p : Nat × LogRecord} :
    (if c then some p else none) = none ↔ c = false := by
  cases c <;> simp

theorem firstTx_mem {Y : List (Nat × LogRecord)}
    {q : Nat × LogRecord} (h : firstTx Y = some q) :
    q ∈ Y ∧ isTxType q.2.type = true := by
  induction Y with
  | nil => simp [firstTx] at h
  | cons p ps ih =>
    simp only [firstTx] at h
    by_cases hp : isTxType p.2.type = true
    · rw [if_pos hp] at h
      cases h
      exact ⟨List.Mem.head ps, hp⟩
    · rw [if_neg hp] at h
      have h' := ih h
      exact ⟨List.Mem.tail p h'.1, h'.2⟩

theorem firstTx_none_iff {Y : List (Nat × LogRecord)} :
    firstTx Y = none
      ↔ ∀ p ∈ Y, isTxType p.2.type = false := by
  induction Y with
  | nil => simp [firstTx]
  | cons p ps ih =>
    simp only [firstTx]
    constructor
    · intro h q hq
      by_cases hp : isTxType p.2.type = true
      · rw [if_pos hp] at h
        simp at h
      · rw [if_neg hp] at h
        cases hq with
        | head => exact by simpa using hp
        | tail _ hq' => exact ih.mp h q hq'
    · intro h
      have hp : isTxType p.2.type = false :=
        h p (List.Mem.head ps)
      rw [if_neg (by simpa using hp : ¬ (isTxType p.2.type = true))]
      exact ih.mpr (fun q hq => h q (List.Mem.tail p hq))

theorem lastTx_mem {Y : List (Nat × LogRecord)}
    {q : Nat × LogRecord} (h : lastTx Y = some q) :
    q ∈ Y ∧ isTxType q.2.type = true := by
  induction Y with
  | nil => simp [lastTx] at h
  | cons p ps ih =>
    simp only [lastTx] at h
    cases hps : lastTx ps with
    | some q' =>
      have h2 : (lastTx ps).or
          (if isTxType p.2.type then some p else none)
          = some q' := by rw [hps]; rfl
      rw [h2] at h
      cases h
      have h' := ih hps
      exact ⟨List.Mem.tail p h'.1, h'.2⟩
    | none =>
      rw [hps] at h
      have h2 : (none : Option (Nat × LogRecord)).or
          (if isTxType p.2.type then some p else none)
          = if isTxType p.2.type then some p else none := rfl
      rw [h2] at h
      by_cases hp : isTxType p.2.type = true
      · rw [if_pos hp] at h
        cases h
        exact ⟨List.Mem.head ps, hp⟩
      · rw [if_neg hp] at h
        simp at h

theorem lastTx_none_iff {Y : List (Nat × LogRecord)} :
    lastTx Y = none
      ↔ ∀ p ∈ Y, isTxType p.2.type = false := by
  induction Y with
  | nil => simp [lastTx]
  | cons p ps ih =>
    simp only [lastTx, or_eq_none, if_some_none_eq_none]
    constructor
    · intro h q hq
      cases hq with
      | head => exact h.2
      | tail _ hq' => exact ih.mp h.1 q hq'
    · intro h
      exact ⟨ih.mpr (fun q hq => h q (List.Mem.tail p hq)),
        h p (List.Mem.head ps)⟩

theorem lastStatus_mem {Y : List (Nat × LogRecord)}
    {q : Nat × LogRecord} (h : lastStatus Y = some q) :
    q ∈ Y ∧ isStatusType q.2.type = true := by
  induction Y with
  | nil => simp [lastStatus] at h
  | cons p ps ih =>
    simp only [lastStatus] at h
    cases hps : lastStatus ps with
    | some q' =>
      have h2 : (lastStatus ps).or
          (if isStatusType p.2.type then some p else none)
          = some q' := by rw [hps]; rfl
      rw [h2] at h
      cases h
      have h' := ih hps
      exact ⟨List.Mem.tail p h'.1, h'.2⟩
    | none =>
      rw [hps] at h
      have h2 : (none : Option (Nat × LogRecord)).or
          (if isStatusType p.2.type then some p else none)
          = if isStatusType p.2.type then some p else none :=
        rfl
      rw [h2] at h
      by_cases hp : isStatusType p.2.type = true
      · rw [if_pos hp] at h
        cases h
        exact ⟨List.Mem.head ps, hp⟩
      · rw [if_neg hp] at h
        simp at h

theorem lastStatus_none_iff {Y : List (Nat × LogRecord)} :
    lastStatus Y = none
      ↔ ∀ p ∈ Y, isStatusType p.2.type = false := by
  induction Y with
  | nil => simp [lastStatus]
  | cons p ps ih =>
    simp only [lastStatus, or_eq_none, if_some_none_eq_none]
    constructor
    · intro h q hq
      cases hq with
      | head => exact h.2
      | tail _ hq' => exact ih.mp h.1 q hq'
    · intro h
      exact ⟨ih.mpr (fun q hq => h q (List.Mem.tail p hq)),
        h p (List.Mem.head ps)⟩

/-- Under increasing positions, the first record's
position is the least. -/
theorem firstTx_min {Y : List (Nat × LogRecord)}
    (hincr : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1) Y)
    {q : Nat × LogRecord} (h : firstTx Y = some q) :
    ∀ p ∈ Y, isTxType p.2.type = true → q.1 ≤ p.1 := by
  induction Y with
  | nil => simp [firstTx] at h
  | cons p ps ih =>
    rw [List.pairwise_cons] at hincr
    simp only [firstTx] at h
    by_cases hp : isTxType p.2.type = true
    · rw [if_pos hp] at h
      cases h
      intro x hx hxtx
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hx' =>
        have := hincr.1 x hx'
        omega
    · rw [if_neg hp] at h
      have ih' := ih hincr.2 h
      intro x hx hxtx
      cases hx with
      | head => exact absurd hxtx hp
      | tail _ hx' => exact ih' x hx' hxtx

/-- Under increasing positions, the last record's
position is the greatest. -/
theorem lastTx_max {Y : List (Nat × LogRecord)}
    (hincr : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1) Y)
    {q : Nat × LogRecord} (h : lastTx Y = some q) :
    ∀ p ∈ Y, isTxType p.2.type = true → p.1 ≤ q.1 := by
  induction Y with
  | nil => simp [lastTx] at h
  | cons p ps ih =>
    rw [List.pairwise_cons] at hincr
    simp only [lastTx] at h
    cases hps : lastTx ps with
    | some q' =>
      have h2 : (lastTx ps).or
          (if isTxType p.2.type then some p else none)
          = some q' := by rw [hps]; rfl
      rw [h2] at h
      cases h
      have ih' := ih hincr.2 hps
      intro x hx hxtx
      cases hx with
      | head =>
        have hmem : q ∈ ps := (lastTx_mem hps).1
        have := hincr.1 q hmem
        omega
      | tail _ hx' => exact ih' x hx' hxtx
    | none =>
      rw [hps] at h
      have h2 : (none : Option (Nat × LogRecord)).or
          (if isTxType p.2.type then some p else none)
          = if isTxType p.2.type then some p else none := rfl
      rw [h2] at h
      by_cases hp : isTxType p.2.type = true
      · rw [if_pos hp] at h
        cases h
        intro x hx hxtx
        cases hx with
        | head => exact Nat.le_refl _
        | tail _ hx' =>
          have hnone := lastTx_none_iff.mp hps x hx'
          rw [hnone] at hxtx
          simp at hxtx
      · rw [if_neg hp] at h
        simp at h

/-- Under increasing positions, the last status
record's position is the greatest among status
records. -/
theorem lastStatus_max {Y : List (Nat × LogRecord)}
    (hincr : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1) Y)
    {q : Nat × LogRecord} (h : lastStatus Y = some q) :
    ∀ p ∈ Y, isStatusType p.2.type = true → p.1 ≤ q.1 := by
  induction Y with
  | nil => simp [lastStatus] at h
  | cons p ps ih =>
    rw [List.pairwise_cons] at hincr
    simp only [lastStatus] at h
    cases hps : lastStatus ps with
    | some q' =>
      have h2 : (lastStatus ps).or
          (if isStatusType p.2.type then some p else none)
          = some q' := by rw [hps]; rfl
      rw [h2] at h
      cases h
      have ih' := ih hincr.2 hps
      intro x hx hxtx
      cases hx with
      | head =>
        have hmem : q ∈ ps := (lastStatus_mem hps).1
        have := hincr.1 q hmem
        omega
      | tail _ hx' => exact ih' x hx' hxtx
    | none =>
      rw [hps] at h
      have h2 : (none : Option (Nat × LogRecord)).or
          (if isStatusType p.2.type then some p else none)
          = if isStatusType p.2.type then some p else none :=
        rfl
      rw [h2] at h
      by_cases hp : isStatusType p.2.type = true
      · rw [if_pos hp] at h
        cases h
        intro x hx hxtx
        cases hx with
        | head => exact Nat.le_refl _
        | tail _ hx' =>
          have hnone := lastStatus_none_iff.mp hps x hx'
          rw [hnone] at hxtx
          simp at hxtx
      · rw [if_neg hp] at h
        simp at h


/-! ### The current incarnation: records after the last
`end`

An `end` record closes its transaction: the ATT entry
it had built is erased, and any later record of the
same id starts a fresh entry. The fold over a
transaction's records therefore only depends on the
records after its last `end` — its current incarnation.
-/

theorem beq_end_of_eq {t : LogRecordType}
    (h : t = .«end») : (t == .«end») = true := by
  cases h
  rfl

theorem beq_end_false_of_ne {t : LogRecordType}
    (h : t ≠ .«end») : (t == .«end») = false := by
  cases t <;> simp_all

theorem eq_end_of_beq {t : LogRecordType}
    (h : (t == .«end») = true) : t = .«end» := by
  simpa using h

theorem ne_end_of_beq_false {t : LogRecordType}
    (h : (t == .«end») = false) : t ≠ .«end» := by
  simpa using h

/-- Does a tagged list contain an `end` record? -/
def hasEnd (M : List (Nat × LogRecord)) : Bool :=
  M.any (fun p => p.2.type == .«end»)

theorem hasEnd_cons {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)} :
    hasEnd (p :: ps)
      = ((p.2.type == .«end») || hasEnd ps) := by
  unfold hasEnd
  rw [List.any_cons]

/-- One step of the reset scan: an `end` record resets
the accumulator; any other record is appended. -/
def resetStep (acc : List (Nat × LogRecord))
    (p : Nat × LogRecord) : List (Nat × LogRecord) :=
  if p.2.type == .«end» then [] else acc ++ [p]

theorem resetStep_end {acc : List (Nat × LogRecord)}
    {p : Nat × LogRecord} (hp : p.2.type = .«end») :
    resetStep acc p = [] := by
  unfold resetStep
  rw [if_pos (beq_end_of_eq hp)]

theorem resetStep_not_end {acc : List (Nat × LogRecord)}
    {p : Nat × LogRecord} (hp : p.2.type ≠ .«end») :
    resetStep acc p = acc ++ [p] := by
  unfold resetStep
  rw [if_neg (by
    simpa using beq_end_false_of_ne hp :
      ¬ ((p.2.type == .«end») = true))]

/-- The suffix of a tagged list after its last `end`
record. -/
def afterLastEnd (M : List (Nat × LogRecord)) :
    List (Nat × LogRecord) :=
  M.foldl resetStep []

theorem afterLastEnd_cons_end {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)}
    (hp : p.2.type = .«end») :
    afterLastEnd (p :: ps) = afterLastEnd ps := by
  unfold afterLastEnd
  rw [List.foldl_cons, resetStep_end hp]

/-- The reset scan with a general accumulator: an `end`
anywhere in the list wipes the accumulator (the result
is the list's own after-last-`end` suffix); with no
`end`, everything is appended. -/
theorem foldl_afterLastEnd_eq (M : List (Nat × LogRecord))
    (acc : List (Nat × LogRecord)) :
    M.foldl resetStep acc
      = if hasEnd M then afterLastEnd M else acc ++ M := by
  induction M generalizing acc with
  | nil =>
    simp [hasEnd]
  | cons p ps ih =>
    rw [List.foldl_cons]
    by_cases hp : p.2.type = .«end»
    · rw [resetStep_end hp, ih]
      have hhas : hasEnd (p :: ps) = true := by
        rw [hasEnd_cons, beq_end_of_eq hp, Bool.true_or]
      rw [if_pos hhas, afterLastEnd_cons_end hp]
      by_cases hps : hasEnd ps = true
      · rw [if_pos hps]
      · have hps' : ¬ (hasEnd ps = true) := by simpa using hps
        rw [if_neg hps']
        show ([] : List (Nat × LogRecord)) ++ ps
          = afterLastEnd ps
        have h2 : ps.foldl resetStep [] = [] ++ ps := by
          have h3 := ih (acc := ([] : List (Nat × LogRecord)))
          rw [if_neg hps'] at h3
          exact h3
        exact h2.symm
    · rw [resetStep_not_end hp, ih]
      have hhas : hasEnd (p :: ps) = hasEnd ps := by
        rw [hasEnd_cons, beq_end_false_of_ne hp, Bool.false_or]
      rw [hhas]
      by_cases hps : hasEnd ps = true
      · rw [if_pos hps, if_pos hps]
        have h2 : afterLastEnd (p :: ps) = afterLastEnd ps := by
          show (p :: ps).foldl resetStep []
            = afterLastEnd ps
          rw [List.foldl_cons, resetStep_not_end hp]
          have h3 := ih (acc := [p])
          rw [if_pos hps] at h3
          exact h3
        rw [h2]
      · have hps' : ¬ (hasEnd ps = true) := by simpa using hps
        rw [if_neg hps', if_neg hps', List.append_assoc]
        rfl

theorem afterLastEnd_cons_of_not_end
    {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)}
    (hp : p.2.type ≠ .«end») :
    afterLastEnd (p :: ps)
      = if hasEnd ps then afterLastEnd ps else p :: ps := by
  show (p :: ps).foldl resetStep []
    = if hasEnd ps then afterLastEnd ps else p :: ps
  rw [List.foldl_cons, resetStep_not_end hp]
  have h3 := foldl_afterLastEnd_eq ps [p]
  exact h3

/-- The incarnation contains no `end` record. -/
theorem afterLastEnd_no_end {M : List (Nat × LogRecord)}
    {p : Nat × LogRecord} (h : p ∈ afterLastEnd M) :
    p.2.type ≠ .«end» := by
  have key : ∀ (M : List (Nat × LogRecord))
      (acc : List (Nat × LogRecord)),
      (∀ q ∈ acc, q.2.type ≠ .«end») →
      ∀ q ∈ M.foldl resetStep acc,
        q.2.type ≠ .«end» := by
    intro M
    induction M with
    | nil =>
      intro acc hacc q hq
      exact hacc q hq
    | cons x xs ih =>
      intro acc hacc q hq
      rw [List.foldl_cons] at hq
      apply ih _ _ q hq
      intro y hy
      by_cases hx : x.2.type = .«end»
      · rw [resetStep_end hx] at hy
        cases hy
      · rw [resetStep_not_end hx] at hy
        rw [List.mem_append] at hy
        cases hy with
        | inl hy' => exact hacc y hy'
        | inr hy' =>
          rw [List.mem_singleton] at hy'
          cases hy'
          exact hx
  exact key M [] (fun q hq => by cases hq) p h

/-- The incarnation's records are records of the list. -/
theorem afterLastEnd_mem {M : List (Nat × LogRecord)}
    {p : Nat × LogRecord} (h : p ∈ afterLastEnd M) :
    p ∈ M := by
  have key : ∀ (M : List (Nat × LogRecord))
      (acc : List (Nat × LogRecord)) (q : Nat × LogRecord),
      q ∈ M.foldl resetStep acc →
        q ∈ acc ∨ q ∈ M := by
    intro M
    induction M with
    | nil =>
      intro acc q hq
      exact Or.inl hq
    | cons x xs ih =>
      intro acc q hq
      rw [List.foldl_cons] at hq
      have h' := ih _ q hq
      cases h' with
      | inl h' =>
        by_cases hx : x.2.type = .«end»
        · rw [resetStep_end hx] at h'
          cases h'
        · rw [resetStep_not_end hx] at h'
          rw [List.mem_append] at h'
          cases h' with
          | inl h'' => exact Or.inl h''
          | inr h'' =>
            rw [List.mem_singleton] at h''
            cases h''
            exact Or.inr (List.Mem.head xs)
      | inr h' => exact Or.inr (List.Mem.tail x h')
  cases key M [] p h with
  | inl h' => cases h'
  | inr h' => exact h'

/-- The decomposition: a tagged list is its incarnation,
possibly preceded by records ending in an `end`. -/
theorem afterLastEnd_decomp (M : List (Nat × LogRecord)) :
    (M = afterLastEnd M
      ∧ ∀ p ∈ M, p.2.type ≠ .«end»)
    ∨ (∃ X e,
        M = X ++ e :: afterLastEnd M
        ∧ e.2.type = .«end») := by
  induction M with
  | nil =>
    left
    exact ⟨rfl, fun p hp => by cases hp⟩
  | cons p ps ih =>
    cases ih with
    | inl ih =>
      obtain ⟨hM, hne⟩ := ih
      by_cases hp : p.2.type = .«end»
      · right
        refine ⟨[], p, ?_, hp⟩
        rw [afterLastEnd_cons_end hp, ← hM, List.nil_append]
      · left
        have hpend : ∀ q ∈ (p :: ps), q.2.type ≠ .«end» := by
          intro q hq
          cases hq with
          | head => exact hp
          | tail _ hq' => exact hne q hq'
        refine ⟨?_, hpend⟩
        rw [afterLastEnd_cons_of_not_end hp]
        have hps : hasEnd ps = false := by
          unfold hasEnd
          rw [List.any_eq_false]
          intro q hq
          simp [beq_end_false_of_ne (hne q hq)]
        rw [if_neg (by simpa using hps : ¬ (hasEnd ps = true))]
    | inr ih =>
      obtain ⟨X, e, hM, he⟩ := ih
      right
      have hps : hasEnd ps = true := by
        unfold hasEnd
        rw [List.any_eq_true]
        refine ⟨e, ?_, beq_end_of_eq he⟩
        rw [hM]
        simp
      by_cases hp : p.2.type = .«end»
      · refine ⟨p :: X, e, ?_, he⟩
        rw [afterLastEnd_cons_end hp]
        exact (congrArg (fun l => p :: l) hM).trans
          List.cons_append.symm
      · refine ⟨p :: X, e, ?_, he⟩
        rw [afterLastEnd_cons_of_not_end hp, if_pos hps]
        exact (congrArg (fun l => p :: l) hM).trans
          List.cons_append.symm

/-- Increasing positions survive the incarnation
suffix. -/
theorem afterLastEnd_pairwise {M : List (Nat × LogRecord)}
    (hincr : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1) M) :
    List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1)
      (afterLastEnd M) := by
  have key : ∀ (M : List (Nat × LogRecord))
      (acc : List (Nat × LogRecord)),
      List.Pairwise
          (fun a b : Nat × LogRecord => a.1 < b.1) M →
      List.Pairwise
          (fun a b : Nat × LogRecord => a.1 < b.1) acc →
      (∀ a ∈ acc, ∀ m ∈ M, a.1 < m.1) →
      List.Pairwise
          (fun a b : Nat × LogRecord => a.1 < b.1)
          (M.foldl resetStep acc) := by
    intro M
    induction M with
    | nil =>
      intro acc _ hacc _
      exact hacc
    | cons x xs ih =>
      intro acc hM hacc hcross
      rw [List.pairwise_cons] at hM
      rw [List.foldl_cons]
      by_cases hx : x.2.type = .«end»
      · rw [resetStep_end hx]
        exact ih [] hM.2 List.Pairwise.nil (fun a ha => by
          cases ha)
      · rw [resetStep_not_end hx]
        apply ih _ hM.2 _ _
        · rw [List.pairwise_append]
          refine ⟨hacc, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          cases hb
          exact hcross a ha x (List.Mem.head xs)
        · intro a ha m hm
          rw [List.mem_append] at ha
          cases ha with
          | inl ha' => exact hcross a ha' m (List.Mem.tail x hm)
          | inr ha' =>
            rw [List.mem_singleton] at ha'
            cases ha'
            exact hM.1 m hm
  exact key M [] hincr List.Pairwise.nil (fun a ha => by
    cases ha)

/-- **The fold restarts at the last `end`.** Folding a
transaction's records is folding its current
incarnation, from a fresh entry if an `end` occurs, and
from the given entry otherwise. -/
theorem attFold_afterLastEnd (e : Option AttState)
    (M : List (Nat × LogRecord)) :
    attFold e M
      = attFold (if hasEnd M then none else e)
          (afterLastEnd M) := by
  induction M generalizing e with
  | nil =>
    simp [hasEnd, afterLastEnd]
  | cons p ps ih =>
    by_cases hp : p.2.type = .«end»
    · have hstep : stepTx e p.1 p.2 = none := by
        unfold stepTx
        rw [hp]
      have hhas : hasEnd (p :: ps) = true := by
        rw [hasEnd_cons, beq_end_of_eq hp, Bool.true_or]
      show attFold (stepTx e p.1 p.2) ps = _
      rw [hstep, hhas, afterLastEnd_cons_end hp,
        if_pos (by rfl : (true : Bool) = true)]
      have ih' := ih (e := none)
      rw [ih']
      by_cases hps : hasEnd ps = true
      · rw [if_pos hps]
      · rw [if_neg (by simpa using hps : ¬ (hasEnd ps = true))]
    · have hhas : hasEnd (p :: ps) = hasEnd ps := by
        rw [hasEnd_cons, beq_end_false_of_ne hp, Bool.false_or]
      show attFold (stepTx e p.1 p.2) ps = _
      rw [hhas, afterLastEnd_cons_of_not_end hp]
      by_cases hps : hasEnd ps = true
      · rw [if_pos hps, if_pos hps]
        have ih' := ih (e := stepTx e p.1 p.2)
        rw [if_pos hps] at ih'
        exact ih'
      · rw [if_neg (by simpa using hps : ¬ (hasEnd ps = true)),
          if_neg (by simpa using hps : ¬ (hasEnd ps = true))]
        show attFold (stepTx e p.1 p.2) ps
          = attFold e (p :: ps)
        rfl


/-! ### The fold over an end-free list, explicitly

Over a list with no `end` record, the fold's result is
read off three projections: the entry exists iff some
ATT-affecting record occurs; its `firstLsn` is the
seed's, or the first record's position; its `lastLsn`
is the last record's position; its status is fixed by
the last status record (or kept from the seed); its
`undoNextLsn` is dictated by the last status record —
`0` for Commit, the record's own field for CLR/Abort —
and, with no status record, is the last record's
position for a running entry and the seed's otherwise.
-/

theorem firstTx_cons {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)} :
    firstTx (p :: ps)
      = if isTxType p.2.type then some p else firstTx ps :=
  rfl

theorem lastTx_cons {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)} :
    lastTx (p :: ps) = (lastTx ps).or
      (if isTxType p.2.type then some p else none) :=
  rfl

theorem lastStatus_cons {p : Nat × LogRecord}
    {ps : List (Nat × LogRecord)} :
    lastStatus (p :: ps) = (lastStatus ps).or
      (if isStatusType p.2.type then some p else none) :=
  rfl

theorem firstTx_none_iff_lastTx_none
    {Y : List (Nat × LogRecord)} :
    firstTx Y = none ↔ lastTx Y = none := by
  rw [firstTx_none_iff, lastTx_none_iff]

theorem lastStatus_none_of_lastTx_none
    {Y : List (Nat × LogRecord)} (h : lastTx Y = none) :
    lastStatus Y = none := by
  cases h2 : lastStatus Y with
  | none => rfl
  | some s =>
    have hm := lastStatus_mem h2
    have htx : isTxType s.2.type = true :=
      isTxType_of_isStatusType hm.2
    have hf := lastTx_none_iff.mp h s hm.1
    rw [htx] at hf
    simp at hf

/-- The explicit fold result, from an entry and the
three projections (`f` = first, `q` = last, `s` = last
status record). -/
def endFreeOf (e : Option AttState)
    (f q s : Option (Nat × LogRecord)) :
    Option AttState :=
  match q with
  | none => e
  | some qv =>
    match f with
    | none => e
    | some fv =>
      some
        { status :=
            match s with
            | some sv =>
              if sv.2.type = .commit then .committing
              else .aborting
            | none => (e.getD {}).status
          firstLsn :=
            match e with
            | some e' => e'.firstLsn
            | none => fv.1
          lastLsn := qv.1
          undoNextLsn :=
            match s with
            | some sv =>
              if sv.2.type = .commit then 0
              else if sv.2.type = .clr
                then sv.2.undoNextLsn.toNat
              else sv.2.prevLsn.toNat
            | none =>
              if (e.getD {}).status = .running then qv.1
              else (e.getD {}).undoNextLsn }

/-- The explicit fold result over a tagged list. -/
def endFreeResult (e : Option AttState)
    (Y : List (Nat × LogRecord)) : Option AttState :=
  endFreeOf e (firstTx Y) (lastTx Y) (lastStatus Y)

/-- **One-step coherence of the explicit form.** -/
theorem endFreeResult_step (e : Option AttState)
    (p : Nat × LogRecord) (ps : List (Nat × LogRecord))
    (hp : p.2.type ≠ .«end») :
    endFreeResult (stepTx e p.1 p.2) ps
      = endFreeResult e (p :: ps) := by
  cases he : e with
  | none =>
    cases hlt : lastTx ps <;>
      cases hft : firstTx ps <;>
      cases hst : lastStatus ps <;>
      cases ht : p.2.type <;>
      simp_all [stepTx, endFreeResult, endFreeOf,
        firstTx_cons, lastTx_cons, lastStatus_cons,
        isTxType, isStatusType,
        firstTx_none_iff_lastTx_none,
        lastStatus_none_of_lastTx_none]
  | some e' =>
    cases hes : e'.status <;>
      cases hlt : lastTx ps <;>
      cases hft : firstTx ps <;>
      cases hst : lastStatus ps <;>
      cases ht : p.2.type <;>
      simp_all [stepTx, endFreeResult, endFreeOf,
        firstTx_cons, lastTx_cons, lastStatus_cons,
        isTxType, isStatusType,
        firstTx_none_iff_lastTx_none,
        lastStatus_none_of_lastTx_none]

/-- **The fold over an end-free list is the explicit
form.** -/
theorem attFold_endFree (e : Option AttState)
    (Y : List (Nat × LogRecord)) :
    (∀ p ∈ Y, p.2.type ≠ .«end») →
    attFold e Y = endFreeResult e Y := by
  induction Y generalizing e with
  | nil =>
    intro _
    rfl
  | cons p ps ih =>
    intro hY
    have hps : ∀ q ∈ ps, q.2.type ≠ .«end» :=
      fun q hq => hY q (List.Mem.tail p hq)
    have hp : p.2.type ≠ .«end» := hY p (List.Mem.head ps)
    show attFold (stepTx e p.1 p.2) ps = _
    rw [ih _ hps, endFreeResult_step e p ps hp]

/-! ### The true ATT, characterised

For the unseeded fold over the whole prefix (the true
tables), a transaction's entry is the explicit form
read off its current incarnation — the records after
its last `end`. -/

/-- `T`'s records in `R`, tagged by position. -/
def txRecords (R : List LogRecord) (T : JomoDB.TxId) :
    List (Nat × LogRecord) :=
  (tagFrom 0 R).filter (fun p => p.2.txId == T)

/-- `T`'s current incarnation in `R`: its records after
its last `end` record. -/
def incarnation (R : List LogRecord) (T : JomoDB.TxId) :
    List (Nat × LogRecord) :=
  afterLastEnd (txRecords R T)

theorem incarnation_pairwise (R : List LogRecord)
    (T : JomoDB.TxId) :
    List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1)
      (incarnation R T) :=
  afterLastEnd_pairwise
    (List.Pairwise.filter _ (pairwise_tagFrom 0 R))

theorem incarnation_mem {R : List LogRecord}
    {T : JomoDB.TxId} {p : Nat × LogRecord}
    (h : p ∈ incarnation R T) :
    p ∈ txRecords R T :=
  afterLastEnd_mem h

theorem incarnation_no_end {R : List LogRecord}
    {T : JomoDB.TxId} {p : Nat × LogRecord}
    (h : p ∈ incarnation R T) :
    p.2.type ≠ .«end» :=
  afterLastEnd_no_end h

/-- **The true ATT entry is the explicit form of the
incarnation.** -/
theorem att_eq (R : List LogRecord) {T : JomoDB.TxId}
    (hT : T ≠ 0) :
    alookup (trueTables R).att T
      = endFreeOf none (firstTx (incarnation R T))
          (lastTx (incarnation R T))
          (lastStatus (incarnation R T)) := by
  have h1 : alookup (trueTables R).att T
      = attFold none (txRecords R T) :=
    att_local emptyTables (tagFrom 0 R) hT
  rw [h1, attFold_afterLastEnd]
  have h2 : (if hasEnd (txRecords R T)
      then (none : Option AttState) else none) = none := by
    cases h : hasEnd (txRecords R T) <;> simp [h]
  rw [h2]
  exact attFold_endFree none _
    (fun p hp => incarnation_no_end hp)

/-- The true entry exists iff the incarnation holds an
ATT-affecting record. -/
theorem att_present_iff (R : List LogRecord)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    (∃ a, alookup (trueTables R).att T = some a)
      ↔ ∃ p ∈ incarnation R T,
        isTxType p.2.type = true := by
  rw [att_eq R hT]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    cases hlt : lastTx (incarnation R T) with
    | none =>
      rw [hlt] at ha
      cases ha
    | some q =>
      have hm := lastTx_mem hlt
      exact ⟨q, hm.1, hm.2⟩
  · intro h
    obtain ⟨p, hp, hptx⟩ := h
    cases hlt : lastTx (incarnation R T) with
    | none =>
      have hf := lastTx_none_iff.mp hlt p hp
      rw [hptx] at hf
      simp at hf
    | some q =>
      cases hft : firstTx (incarnation R T) with
      | none =>
        have hf : lastTx (incarnation R T) = none :=
          firstTx_none_iff_lastTx_none.mp hft
        rw [hlt] at hf
        simp at hf
      | some f =>
        exact ⟨_, rfl⟩

/-- The true entry's `firstLsn` is the incarnation's
first ATT-affecting record's position. -/
theorem att_firstLsn (R : List LogRecord)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    (alookup (trueTables R).att T).map AttState.firstLsn
      = (firstTx (incarnation R T)).map Prod.fst := by
  rw [att_eq R hT]
  cases hlt : lastTx (incarnation R T) with
  | none =>
    cases hft : firstTx (incarnation R T) with
    | none => rfl
    | some f =>
      have hm := firstTx_mem hft
      have hf2 := lastTx_none_iff.mp hlt f hm.1
      rw [hm.2] at hf2
      simp at hf2
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      have hm := lastTx_mem hlt
      have hf2 := firstTx_none_iff.mp hft q hm.1
      rw [hm.2] at hf2
      simp at hf2
    | some f => rfl

/-- The true entry's `lastLsn` is the incarnation's
last ATT-affecting record's position. -/
theorem att_lastLsn (R : List LogRecord)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    (alookup (trueTables R).att T).map AttState.lastLsn
      = (lastTx (incarnation R T)).map Prod.fst := by
  rw [att_eq R hT]
  cases hlt : lastTx (incarnation R T) with
  | none =>
    cases hft : firstTx (incarnation R T) with
    | none => rfl
    | some f =>
      have hm := firstTx_mem hft
      have hf2 := lastTx_none_iff.mp hlt f hm.1
      rw [hm.2] at hf2
      simp at hf2
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      have hm := lastTx_mem hlt
      have hf2 := firstTx_none_iff.mp hft q hm.1
      rw [hm.2] at hf2
      simp at hf2
    | some f => rfl

/-- With a last status record, the true entry's status
is the one it dictates. -/
theorem att_status_of_lastStatus_some
    (R : List LogRecord) {T : JomoDB.TxId} (hT : T ≠ 0)
    {s : Nat × LogRecord} {a : AttState}
    (hst : lastStatus (incarnation R T) = some s)
    (ha : alookup (trueTables R).att T = some a) :
    a.status = if s.2.type = .commit then .committing
      else .aborting := by
  rw [att_eq R hT, hst] at ha
  cases hlt : lastTx (incarnation R T) with
  | none =>
    rw [hlt] at ha
    cases ha
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      rw [hlt, hft] at ha
      cases ha
    | some f =>
      rw [hlt, hft] at ha
      cases ha
      rfl

/-- With no status record in the incarnation, a
present entry is still running. -/
theorem att_status_of_lastStatus_none
    (R : List LogRecord) {T : JomoDB.TxId} (hT : T ≠ 0)
    (hst : lastStatus (incarnation R T) = none)
    {a : AttState}
    (ha : alookup (trueTables R).att T = some a) :
    a.status = .running := by
  rw [att_eq R hT, hst] at ha
  cases hlt : lastTx (incarnation R T) with
  | none =>
    rw [hlt] at ha
    cases ha
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      rw [hlt, hft] at ha
      cases ha
    | some f =>
      rw [hlt, hft] at ha
      cases ha
      rfl

/-- With a last status record, the true entry's
`undoNextLsn` is the one it dictates: `0` for Commit,
the record's own undo pointer for CLR/Abort. -/
theorem att_undoNext_of_lastStatus_some
    (R : List LogRecord) {T : JomoDB.TxId} (hT : T ≠ 0)
    {s : Nat × LogRecord} {a : AttState}
    (hst : lastStatus (incarnation R T) = some s)
    (ha : alookup (trueTables R).att T = some a) :
    a.undoNextLsn
      = if s.2.type = .commit then 0
        else if s.2.type = .clr
          then s.2.undoNextLsn.toNat
        else s.2.prevLsn.toNat := by
  rw [att_eq R hT, hst] at ha
  cases hlt : lastTx (incarnation R T) with
  | none =>
    rw [hlt] at ha
    cases ha
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      rw [hlt, hft] at ha
      cases ha
    | some f =>
      rw [hlt, hft] at ha
      cases ha
      rfl

/-- With no status record, a present (running) entry's
undo pointer is its own last position. -/
theorem att_undoNext_of_lastStatus_none
    (R : List LogRecord) {T : JomoDB.TxId} (hT : T ≠ 0)
    (hst : lastStatus (incarnation R T) = none)
    {a : AttState}
    (ha : alookup (trueTables R).att T = some a) :
    a.undoNextLsn = a.lastLsn := by
  rw [att_eq R hT, hst] at ha
  cases hlt : lastTx (incarnation R T) with
  | none =>
    rw [hlt] at ha
    cases ha
  | some q =>
    cases hft : firstTx (incarnation R T) with
    | none =>
      rw [hlt, hft] at ha
      cases ha
    | some f =>
      rw [hlt, hft] at ha
      cases ha
      rfl

/-- **Losers, at the record level (§6.2.4's clause).**
The true ATT holds `T` with a non-committing status —
running or aborting, i.e. a transaction recovery must
still process (a loser) — iff its incarnation holds an
ATT-affecting record and its last status record, if
any, is not a Commit. The plan's phrasing "records in
the prefix and no Commit" is the special case where
the incarnation holds no Commit record at all; a
Commit followed by a later CLR/Abort still leaves the
entry aborting, and is recorded here in the precise
last-status form. -/
theorem att_loser_iff (R : List LogRecord)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    (∃ a, alookup (trueTables R).att T = some a
      ∧ a.status ≠ .committing)
    ↔ (∃ p ∈ incarnation R T, isTxType p.2.type = true)
      ∧ (∀ s, lastStatus (incarnation R T) = some s
          → s.2.type ≠ .commit) := by
  constructor
  · intro h
    obtain ⟨a, ha, hst⟩ := h
    refine ⟨(att_present_iff R hT).mp ⟨a, ha⟩, ?_⟩
    intro s hs
    have hstat := att_status_of_lastStatus_some R hT hs ha
    intro hcon
    apply hst
    rw [hstat, if_pos hcon]
  · intro h
    obtain ⟨hpres, hnc⟩ := h
    obtain ⟨a, ha⟩ := (att_present_iff R hT).mpr hpres
    refine ⟨a, ha, ?_⟩
    cases hst : lastStatus (incarnation R T) with
    | none =>
      have := att_status_of_lastStatus_none R hT hst ha
      rw [this]
      intro hcon
      cases hcon
    | some s =>
      have hstat := att_status_of_lastStatus_some R hT hst ha
      have hsne := hnc s hst
      rw [hstat, if_neg (by simpa using hsne :
        ¬ (s.2.type = .commit))]
      intro hcon
      cases hcon

/-! ### The true DPT, characterised -/

/-- The records touching page `p`, tagged by
position. -/
def touchRecords (R : List LogRecord) (p : JomoDB.PageId) :
    List (Nat × LogRecord) :=
  (tagFrom 0 R).filter (fun q => touchesPage q.2
    && q.2.pageId == p)

/-- **The true DPT entry is the first touching
record's position.** -/
theorem dpt_eq_firstTouch (R : List LogRecord)
    (p : JomoDB.PageId) :
    alookup (trueTables R).dpt p
      = (touchRecords R p).head?.map Prod.fst := by
  have h : alookup (trueTables R).dpt p
      = dptFold none (touchRecords R p) :=
    dpt_local emptyTables (tagFrom 0 R) p
  rw [dptFold_none] at h
  exact h

/-- The true DPT holds `p` iff some record of the
prefix touches `p`. -/
theorem dpt_present_iff (R : List LogRecord)
    (p : JomoDB.PageId) :
    (∃ v, alookup (trueTables R).dpt p = some v)
      ↔ ∃ r ∈ R, touchesPage r = true
        ∧ r.pageId = p := by
  rw [dpt_eq_firstTouch]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h
    cases htr : touchRecords R p with
    | nil =>
      rw [htr] at hv
      simp at hv
    | cons q qs =>
      have hq : q ∈ touchRecords R p := by
        rw [htr]
        exact List.Mem.head qs
      obtain ⟨hqtag, hqpred⟩ := List.mem_filter.mp hq
      rw [Bool.and_eq_true] at hqpred
      obtain ⟨htouch, hpage⟩ := hqpred
      have hpage' : q.2.pageId = p := by simpa using hpage
      have hm := (mem_tagFrom 0 q.1 q.2 R).mp hqtag
      have hi : q.1 < R.length := by
        have h2 := hm.2.1
        omega
      have h2 : R[q.1]? = some q.2 := hm.2.2
      have hR : q.2 ∈ R :=
        List.mem_iff_getElem.mpr ⟨q.1, hi, by
          have h3 := List.getElem?_eq_getElem (l := R) hi
          rw [h3] at h2
          exact Option.some.inj h2⟩
      exact ⟨q.2, hR, htouch, hpage'⟩
  · intro h
    obtain ⟨r, hrR, htouch, hpage⟩ := h
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hrR
    have htag : (i, r) ∈ tagFrom 0 R := by
      rw [mem_tagFrom]
      refine ⟨Nat.zero_le i, by omega, ?_⟩
      have h3 := List.getElem?_eq_getElem (l := R) hi
      rw [hri] at h3
      exact h3
    have hmem : (i, r) ∈ touchRecords R p :=
      List.mem_filter.mpr ⟨htag, by
        rw [Bool.and_eq_true]
        exact ⟨htouch, by simpa using hpage⟩⟩
    cases htr : touchRecords R p with
    | nil =>
      rw [htr] at hmem
      cases hmem
    | cons q qs =>
      refine ⟨q.1, ?_⟩
      simp

/-- **The true DPT entry is minimal**: no touching
record sits earlier. -/
theorem dpt_minimal (R : List LogRecord)
    (p : JomoDB.PageId) {v : Nat}
    (hv : alookup (trueTables R).dpt p = some v)
    {i : Nat} {r : LogRecord} (hi : R[i]? = some r)
    (htouch : touchesPage r = true) (hpage : r.pageId = p) :
    v ≤ i := by
  rw [dpt_eq_firstTouch] at hv
  have htag : (i, r) ∈ tagFrom 0 R := by
    rw [mem_tagFrom]
    refine ⟨Nat.zero_le i, ?_, hi⟩
    have hb : i < R.length :=
      (List.getElem?_eq_some_iff.mp hi).1
    omega
  have hmem : (i, r) ∈ touchRecords R p :=
    List.mem_filter.mpr ⟨htag, by
      rw [Bool.and_eq_true]
      exact ⟨htouch, by simpa using hpage⟩⟩
  have hpair : List.Pairwise
      (fun a b : Nat × LogRecord => a.1 < b.1)
      (touchRecords R p) :=
    List.Pairwise.filter _ (pairwise_tagFrom 0 R)
  cases htr : touchRecords R p with
  | nil =>
    rw [htr] at hmem
    cases hmem
  | cons q qs =>
    rw [htr] at hv
    rw [htr] at hmem
    rw [htr] at hpair
    have hqv : q.1 = v := by
      have h1 : (q :: qs).head?.map Prod.fst
          = some q.1 := rfl
      rw [h1] at hv
      exact Option.some.inj hv
    rw [List.pairwise_cons] at hpair
    cases hmem with
    | head =>
      have hqv' : i = v := hqv
      omega
    | tail _ hm =>
      have hlt := hpair.1 (i, r) hm
      omega

/-! ### Adoption and the seeded scan

A scan seeded from a checkpoint starts from the
checkpoint's snapshot, adopted: the snapshot's ATT
entries lack `undoNextLsn`, which adoption resolves
(`Recovery.adoptSnapshot`): a running entry's undo
pointer is its last LSN; a committing entry's is `0`;
an aborting entry's is read off the record at its last
LSN. -/

/-- Resolve one snapshot entry against the log. -/
def adoptAttEntry (R : List LogRecord) (s : SnapEntry) :
    AttState :=
  { status := s.status
    firstLsn := s.firstLsn
    lastLsn := s.lastLsn
    undoNextLsn :=
      match s.status with
      | .running => s.lastLsn
      | .committing => 0
      | .aborting =>
        match R[s.lastLsn]? with
        | some r =>
          if r.type = .clr then r.undoNextLsn.toNat
          else if r.type = .abort then r.prevLsn.toNat
          else s.lastLsn
        | none => s.lastLsn }

/-- The seed tables adopted from a checkpoint
snapshot. -/
def adopt (R : List LogRecord)
    (snapAtt : List (JomoDB.TxId × SnapEntry))
    (snapDpt : List (JomoDB.PageId × Nat)) : Tables :=
  { att := snapAtt.map (fun p => (p.1, adoptAttEntry R p.2))
    dpt := snapDpt }

theorem alookup_adopt_att (R : List LogRecord)
    (snapAtt : List (JomoDB.TxId × SnapEntry))
    (snapDpt : List (JomoDB.PageId × Nat))
    (T : JomoDB.TxId) :
    alookup (adopt R snapAtt snapDpt).att T
      = (alookup snapAtt T).map (adoptAttEntry R) := by
  unfold adopt
  induction snapAtt with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, s⟩ := kv
    simp only [List.map_cons]
    by_cases hk : k = T
    · subst hk
      simp [alookup]
    · simp only [alookup, hk, if_false]
      exact ih

theorem alookup_adopt_dpt (R : List LogRecord)
    (snapAtt : List (JomoDB.TxId × SnapEntry))
    (snapDpt : List (JomoDB.PageId × Nat))
    (p : JomoDB.PageId) :
    alookup (adopt R snapAtt snapDpt).dpt p
      = alookup snapDpt p := rfl

/-- **Log well-formedness for adoption.** Once a
transaction's CLR or Abort record appears, its later
records are only CLRs and its `end` — the abort path
of §6.2/§6.3 (no new writes, no Commit after an abort
decision). The scan theorems below need nothing else
about the prefix; this is the one hypothesis adoption
reads the log through. -/
def NoWriteAfterAbort (R : List LogRecord) : Prop :=
  ∀ i j : Nat, ∀ ri rj : LogRecord,
    R[i]? = some ri → R[j]? = some rj → i < j →
    ri.txId = rj.txId → ri.txId ≠ 0 →
    (ri.type = .clr ∨ ri.type = .abort) →
    rj.type = .clr ∨ rj.type = .«end»

/-- An incarnation record, read against the whole
log: its record is the log's record at its position,
the position precedes `B`, and the record is `T`'s. -/
theorem record_of_incarnation (R : List LogRecord)
    {B : Nat} (hB : B ≤ R.length) {T : JomoDB.TxId}
    {p : Nat × LogRecord}
    (hp : p ∈ incarnation (R.take B) T) :
    R[p.1]? = some p.2 ∧ p.1 < B ∧ p.2.txId = T := by
  have hm := incarnation_mem hp
  obtain ⟨htag, hfilter⟩ := List.mem_filter.mp hm
  obtain ⟨hge, hlt, hget⟩ :=
    (mem_tagFrom 0 p.1 p.2 (R.take B)).mp htag
  have hlen : (R.take B).length = B := by
    rw [List.length_take, Nat.min_eq_left hB]
  have hpB : p.1 < B := by omega
  have htake : (R.take B)[p.1]?
      = if p.1 < B then R[p.1]? else none :=
    List.getElem?_take
  rw [if_pos hpB] at htake
  refine ⟨?_, hpB, by simpa using hfilter⟩
  rw [← htake]
  exact hget

/-- In an aborting incarnation, the last record and
the last status record coincide: anything after a
CLR/Abort is a CLR (well-formedness) or the closing
`end`, which the incarnation excludes. -/
theorem lastTx_eq_lastStatus_of_aborting
    (R : List LogRecord) {B : Nat} (hB : B ≤ R.length)
    {T : JomoDB.TxId} (hT : T ≠ 0)
    (hWF : NoWriteAfterAbort R)
    {q s : Nat × LogRecord}
    (hq : lastTx (incarnation (R.take B) T) = some q)
    (hs : lastStatus (incarnation (R.take B) T) = some s)
    (hsnc : s.2.type ≠ .commit) :
    q = s := by
  have hqmem := lastTx_mem hq
  have hsmem := lastStatus_mem hs
  have hpair := incarnation_pairwise (R.take B) T
  have hqR := record_of_incarnation R hB hqmem.1
  have hsR := record_of_incarnation R hB hsmem.1
  have hsct : s.2.type = .clr ∨ s.2.type = .abort := by
    have h := hsmem.2
    cases ht : s.2.type <;> simp_all [isStatusType]
  have hle : s.1 ≤ q.1 :=
    lastTx_max hpair hq s hsmem.1
      (isTxType_of_isStatusType hsmem.2)
  cases Nat.lt_or_ge q.1 s.1 with
  | inl hlt => omega
  | inr hge =>
    by_cases heq : q.1 = s.1
    · have h2 : q.2 = s.2 := by
        have h1 := hqR.1
        rw [heq, hsR.1] at h1
        exact (Option.some.inj h1).symm
      exact Prod.ext_iff.mpr ⟨heq, h2⟩
    · have hlt2 : s.1 < q.1 := by omega
      have hwf := hWF s.1 q.1 s.2 q.2 hsR.1 hqR.1 hlt2
        (by rw [hsR.2.2, hqR.2.2])
        (by rw [hsR.2.2]; exact hT) hsct
      cases hwf with
      | inl hclr =>
        have hqst : isStatusType q.2.type = true := by
          simp [isStatusType, hclr]
        have hle2 := lastStatus_max hpair hs q hqmem.1 hqst
        omega
      | inr hend =>
        exact absurd hend (incarnation_no_end hqmem.1)

/-- **Adoption is exact on true snapshot entries.**
Resolving a true entry's snapshot projection against
the log reproduces the entry — the running and
committing arms by the characterisations, the
aborting arm because the record at the entry's last
position is the incarnation's last status record. -/
theorem adoptEntry_of_true (R : List LogRecord)
    {B : Nat} (hB : B ≤ R.length) {T : JomoDB.TxId}
    (hT : T ≠ 0) (hWF : NoWriteAfterAbort R)
    {a : AttState}
    (ha : alookup (trueTables (R.take B)).att T = some a) :
    adoptAttEntry R (snapEntryOf a) = a := by
  obtain ⟨st, fl, ll, un⟩ := a
  have hlast := att_lastLsn (R.take B) hT
  rw [ha] at hlast
  simp only [Option.map_some] at hlast
  cases hlt : lastTx (incarnation (R.take B) T) with
  | none =>
    rw [hlt] at hlast
    simp at hlast
  | some q =>
    rw [hlt] at hlast
    simp only [Option.map_some] at hlast
    have hq1 : q.1 = ll := (Option.some.inj hlast).symm
    cases hls : lastStatus (incarnation (R.take B) T) with
    | none =>
      have hstat := att_status_of_lastStatus_none
        (R.take B) hT hls ha
      have hund := att_undoNext_of_lastStatus_none
        (R.take B) hT hls ha
      have hstat' : st = .running := hstat
      have hund' : un = ll := hund
      cases st with
      | running =>
        show (⟨.running, fl, ll, ll⟩ : AttState)
          = ⟨.running, fl, ll, un⟩
        rw [hund']
      | committing => cases hstat'
      | aborting => cases hstat
    | some s =>
      have hstat := att_status_of_lastStatus_some
        (R.take B) hT hls ha
      have hund := att_undoNext_of_lastStatus_some
        (R.take B) hT hls ha
      have hstat' : st
          = if s.2.type = .commit then .committing
            else .aborting := hstat
      have hund' : un
          = if s.2.type = .commit then 0
            else if s.2.type = .clr
              then s.2.undoNextLsn.toNat
            else s.2.prevLsn.toNat := hund
      cases st with
      | running =>
        by_cases hc : s.2.type = .commit
        · rw [if_pos hc] at hstat'
          cases hstat'
        · rw [if_neg hc] at hstat'
          cases hstat'
      | committing =>
        have hsc : s.2.type = .commit := by
          by_cases hc : s.2.type = .commit
          · exact hc
          · rw [if_neg hc] at hstat'
            cases hstat'
        rw [if_pos hsc] at hund'
        show (⟨.committing, fl, ll, 0⟩ : AttState)
          = ⟨.committing, fl, ll, un⟩
        rw [hund']
      | aborting =>
        have hsnc : s.2.type ≠ .commit := by
          intro hc
          rw [if_pos hc] at hstat'
          cases hstat'
        have hqs := lastTx_eq_lastStatus_of_aborting
          R hB hT hWF hlt hls hsnc
        have hsR := record_of_incarnation R hB
          (lastStatus_mem hls).1
        have hR : R[ll]? = some s.2 := by
          have h1 : s.1 = ll := by
            rw [← hq1, hqs]
          rw [← h1]
          exact hsR.1
        rw [if_neg hsnc] at hund'

        show (⟨.aborting, fl, ll,
          (match R[ll]? with
          | some r =>
            if r.type = .clr then r.undoNextLsn.toNat
            else if r.type = .abort then r.prevLsn.toNat
            else ll
          | none => ll)⟩ : AttState)
          = ⟨.aborting, fl, ll, un⟩
        rw [hR]
        dsimp only
        have hsct : s.2.type = .clr ∨ s.2.type = .abort := by
          have h := (lastStatus_mem hls).2
          unfold isStatusType at h
          rw [Bool.or_eq_true, Bool.or_eq_true] at h
          cases h with
          | inr h3 => exact Or.inr (by simpa using h3)
          | inl h =>
            cases h with
            | inl h1 =>
              exact absurd (by simpa using h1) hsnc
            | inr h2 => exact Or.inl (by simpa using h2)
        cases hsct with
        | inl hclr =>
          rw [if_pos hclr] at hund'
          rw [if_pos hclr, hund']
        | inr hab =>
          have hnclr : s.2.type ≠ .clr := by
            intro hcon
            rw [hcon] at hab
            cases hab
          rw [if_neg hnclr] at hund'
          rw [if_neg hnclr, if_pos hab, hund']

/-- **The seeded scan is exact (ATT).** A scan from
`B` seeded with the adoption of a correct snapshot of
the prefix before `B` — correct in the lookup sense:
the snapshot's stored fields are the true entries'
— yields the true ATT of the whole prefix. -/
theorem seeded_scan_att_eq_true (R : List LogRecord)
    {B : Nat} (hB : B ≤ R.length)
    (snapAtt : List (JomoDB.TxId × SnapEntry))
    (snapDpt : List (JomoDB.PageId × Nat))
    (hWF : NoWriteAfterAbort R)
    (hsnapAtt : ∀ T, alookup snapAtt T
      = (alookup (trueTables (R.take B)).att T).map
        snapEntryOf)
    (hsnapDpt : ∀ p, alookup snapDpt p
      = alookup (trueTables (R.take B)).dpt p)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    alookup (analyzeFrom (adopt R snapAtt snapDpt) B
      (R.drop B)).att T
      = alookup (trueTables R).att T := by
  have hseed : alookup (adopt R snapAtt snapDpt).att T
      = alookup (trueTables (R.take B)).att T := by
    cases h : alookup (trueTables (R.take B)).att T with
    | none =>
      rw [alookup_adopt_att, hsnapAtt, h]
      rfl
    | some a =>
      rw [alookup_adopt_att, hsnapAtt, h]
      simp only [Option.map_some]
      rw [adoptEntry_of_true R hB hT hWF h]
  calc alookup (analyzeFrom (adopt R snapAtt snapDpt) B
        (R.drop B)).att T
      = alookup (analyzeFrom (trueTables (R.take B)) B
          (R.drop B)).att T :=
        analyzeFrom_att_congr B (R.drop B) hT hseed
    _ = alookup (trueTables R).att T := by
        rw [scanFrom_eq_trueTables R B hB _ rfl]

/-- **The seeded scan is exact (DPT).** -/
theorem seeded_scan_dpt_eq_true (R : List LogRecord)
    {B : Nat} (hB : B ≤ R.length)
    (snapAtt : List (JomoDB.TxId × SnapEntry))
    (snapDpt : List (JomoDB.PageId × Nat))
    (hsnapAtt : ∀ T, alookup snapAtt T
      = (alookup (trueTables (R.take B)).att T).map
        snapEntryOf)
    (hsnapDpt : ∀ p, alookup snapDpt p
      = alookup (trueTables (R.take B)).dpt p)
    (p : JomoDB.PageId) :
    alookup (analyzeFrom (adopt R snapAtt snapDpt) B
      (R.drop B)).dpt p
      = alookup (trueTables R).dpt p := by
  have hseed : alookup (adopt R snapAtt snapDpt).dpt p
      = alookup (trueTables (R.take B)).dpt p := by
    rw [alookup_adopt_dpt]
    exact hsnapDpt p
  calc alookup (analyzeFrom (adopt R snapAtt snapDpt) B
        (R.drop B)).dpt p
      = alookup (analyzeFrom (trueTables (R.take B)) B
          (R.drop B)).dpt p :=
        analyzeFrom_dpt_congr B (R.drop B) p hseed
    _ = alookup (trueTables R).dpt p := by
        rw [scanFrom_eq_trueTables R B hB _ rfl]

/-! ### The §6.5 reconstruction

Rung 2 of the open-time search: with no usable meta,
the last EndCheckpoint in the retained log supplies
the seed — its snapshot, adopted, rescanned from its
BeginCheckpoint position. With no EndCheckpoint at
all, the seed is empty and the scan is the whole log.
-/

/-- Whether a record is an EndCheckpoint. -/
def isCkptType (t : LogRecordType) : Bool :=
  t == .endCheckpoint

/-- The last EndCheckpoint of a tagged list. -/
def lastCkpt :
    List (Nat × LogRecord) → Option (Nat × LogRecord)
  | [] => none
  | p :: ps => (lastCkpt ps).or
    (if isCkptType p.2.type then some p else none)

theorem lastCkpt_mem {Y : List (Nat × LogRecord)}
    {q : Nat × LogRecord} (h : lastCkpt Y = some q) :
    q ∈ Y ∧ isCkptType q.2.type = true := by
  induction Y with
  | nil => simp [lastCkpt] at h
  | cons p ps ih =>
    simp only [lastCkpt] at h
    cases hps : lastCkpt ps with
    | some q' =>
      have h2 : (lastCkpt ps).or
          (if isCkptType p.2.type then some p else none)
          = some q' := by rw [hps]; rfl
      rw [h2] at h
      cases h
      have h' := ih hps
      exact ⟨List.Mem.tail p h'.1, h'.2⟩
    | none =>
      rw [hps] at h
      have h2 : (none : Option (Nat × LogRecord)).or
          (if isCkptType p.2.type then some p else none)
          = if isCkptType p.2.type then some p else none :=
        rfl
      rw [h2] at h
      by_cases hp : isCkptType p.2.type = true
      · rw [if_pos hp] at h
        cases h
        exact ⟨List.Mem.head ps, hp⟩
      · rw [if_neg hp] at h
        simp at h

theorem lastCkpt_none_iff {Y : List (Nat × LogRecord)} :
    lastCkpt Y = none
      ↔ ∀ p ∈ Y, isCkptType p.2.type = false := by
  induction Y with
  | nil => simp [lastCkpt]
  | cons p ps ih =>
    simp only [lastCkpt, or_eq_none, if_some_none_eq_none]
    constructor
    · intro h q hq
      cases hq with
      | head => exact h.2
      | tail _ hq' => exact ih.mp h.1 q hq'
    · intro h
      exact ⟨ih.mpr (fun q hq => h q (List.Mem.tail p hq)),
        h p (List.Mem.head ps)⟩

/-- The snapshot a checkpoint record carries, as
adoption consumes it: ATT entries at the model's
index-LSN reading, DPT entries likewise. -/
def snapAttOf (c : LogRecord) :
    List (JomoDB.TxId × SnapEntry) :=
  c.att.toList.map (fun e => (e.txId, snapOfAttEntry e))

/-- The DPT snapshot a checkpoint record carries. -/
def snapDptOf (c : LogRecord) :
    List (JomoDB.PageId × Nat) :=
  c.dpt.toList.map (fun e => (e.pageId, e.recLsn.toNat))

/-- **The §6.5 reconstruction is exact (ATT).** Seed
from the last EndCheckpoint's snapshot, adopted, and
rescan from its BeginCheckpoint position: the true
ATT results — under the snapshot's correctness at
its Begin (the checkpoint-writing invariant) and log
well-formedness. -/
theorem reconstruction_att_eq_true (R : List LogRecord)
    (hWF : NoWriteAfterAbort R)
    {i : Nat} {c : LogRecord}
    (hlast : lastCkpt (tagFrom 0 R) = some (i, c))
    (hB : c.beginCheckpointLsn.toNat ≤ R.length)
    (hsnapAtt : ∀ T, alookup (snapAttOf c) T
      = (alookup
          (trueTables (R.take c.beginCheckpointLsn.toNat)).att T).map
        snapEntryOf)
    (hsnapDpt : ∀ p, alookup (snapDptOf c) p
      = alookup
          (trueTables (R.take c.beginCheckpointLsn.toNat)).dpt p)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    alookup (analyzeFrom
        (adopt R (snapAttOf c) (snapDptOf c))
        c.beginCheckpointLsn.toNat
        (R.drop c.beginCheckpointLsn.toNat)).att T
      = alookup (trueTables R).att T :=
  seeded_scan_att_eq_true R hB _ _ hWF hsnapAtt hsnapDpt hT

/-- **The §6.5 reconstruction is exact (DPT).** -/
theorem reconstruction_dpt_eq_true (R : List LogRecord)
    (hWF : NoWriteAfterAbort R)
    {i : Nat} {c : LogRecord}
    (hlast : lastCkpt (tagFrom 0 R) = some (i, c))
    (hB : c.beginCheckpointLsn.toNat ≤ R.length)
    (hsnapAtt : ∀ T, alookup (snapAttOf c) T
      = (alookup
          (trueTables (R.take c.beginCheckpointLsn.toNat)).att T).map
        snapEntryOf)
    (hsnapDpt : ∀ p, alookup (snapDptOf c) p
      = alookup
          (trueTables (R.take c.beginCheckpointLsn.toNat)).dpt p)
    (p : JomoDB.PageId) :
    alookup (analyzeFrom
        (adopt R (snapAttOf c) (snapDptOf c))
        c.beginCheckpointLsn.toNat
        (R.drop c.beginCheckpointLsn.toNat)).dpt p
      = alookup (trueTables R).dpt p :=
  seeded_scan_dpt_eq_true R hB _ _ hsnapAtt hsnapDpt p

/-- With no EndCheckpoint in the retained log, the
§6.5 scan is the unseeded scan itself. -/
theorem reconstruction_no_ckpt (R : List LogRecord) :
    analyzeFrom emptyTables 0 R = trueTables R := rfl

/-! ### Smoke checks

Small literal prefixes, computed by the kernel: a
committed transaction, a loser, and a seeded scan
whose DPT seed survives a later touch. -/

/-- A committed transaction's prefix. -/
def smokeCommitted : List LogRecord :=
  [ { type := .update, txId := 7, pageId := 3 },
    { type := .commit, txId := 7 } ]

example : alookup (trueTables smokeCommitted).att 7
    = some ⟨.committing, 0, 1, 0⟩ := by decide

example : alookup (trueTables smokeCommitted).dpt 3
    = some 0 := by decide

/-- A loser transaction's prefix: two updates, no
outcome record. -/
def smokeLoser : List LogRecord :=
  [ { type := .update, txId := 5, pageId := 2 },
    { type := .update, txId := 5, pageId := 2 } ]

example : alookup (trueTables smokeLoser).att 5
    = some ⟨.running, 0, 1, 1⟩ := by decide

/-- A seeded scan: the snapshot at `B = 2` holds the
committed transaction 5 and page 2 dirty since 0; the
suffix adds a fresh transaction 9 touching page 2. -/
def smokeSuffix : List LogRecord :=
  [ { type := .update, txId := 5, pageId := 2 },
    { type := .commit, txId := 5 },
    { type := .update, txId := 9, pageId := 2 } ]

example : alookup (analyzeFrom
      (adopt smokeSuffix [(5, ⟨.committing, 0, 1⟩)]
        [(2, 0)])
      2 (smokeSuffix.drop 2)).att 9
    = some ⟨.running, 2, 2, 2⟩ := by decide

example : alookup (analyzeFrom
      (adopt smokeSuffix [(5, ⟨.committing, 0, 1⟩)]
        [(2, 0)])
      2 (smokeSuffix.drop 2)).att 5
    = some ⟨.committing, 0, 1, 0⟩ := by decide

example : alookup (analyzeFrom
      (adopt smokeSuffix [(5, ⟨.committing, 0, 1⟩)]
        [(2, 0)])
      2 (smokeSuffix.drop 2)).dpt 2
    = some 0 := by decide

end Analysis
