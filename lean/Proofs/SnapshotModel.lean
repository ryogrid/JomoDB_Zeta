/-
# SnapshotModel — the writer model with checkpoint snapshot payloads (S4.3 discharge)

Stage 4 support work for plan §6.2.4 / §6.5: S4.3
(`Proofs/Analysis.lean`) proved the seeded analysis scan
correct under a lookup-level hypothesis — the checkpoint
snapshot's stored ATT/DPT fields equal the true tables'
projections at the checkpoint's BeginCheckpoint position
`B`. Discharging that hypothesis was deferred because no
durable model in the tree carried ATT/DPT snapshot
payloads: `Durable.LogRec` is kind/page only, and S4.1's
`DurableInv.WState` meta is (generation, named
EndCheckpoint index) — its `endCkpt` step appends an
EndCheckpoint but records no snapshot content.

This module is purely additive. It layers an extended
writer state on S4.1's model: alongside the `WState`, the
state carries the full-record (`JomoDB.LogRecord`) stream
in three pieces — `gone` (the prefix truncation has
deleted), `dur` (the durable stream), `pend` (the
volatile tail) — and the list `ckpts` of global positions
of the EndCheckpoint records the checkpoint step has
published. The extended step function `xnext` mirrors
`DurableInv.wnext` label by label (it is defined through
`wnext`, so the S4.1 behaviour is inherited, not
re-modelled); only two steps touch the new components in
an essential way:

- `append` appends a full record to `pend`. It may not
  forge an EndCheckpoint: in the implementation,
  EndCheckpoint records are written only by the
  checkpoint path (`Checkpoint.lean`'s
  `appendEndCheckpoint`); ordinary appends go through
  `appendLogRecord`.
- `endCkpt` additionally publishes the snapshot: the
  EndCheckpoint full record `ckptRecord S` over the
  current stream `S = gone ++ dur ++ pend`, whose
  `att`/`dpt` fields are the analysis fold's true tables
  of `S` and whose `beginCheckpointLsn` is `S.length` —
  the position the Begin record occupies in the abstract
  stream (S4.1's durable model carries no separate Begin
  record; the snapshot describes the state at the Begin,
  design `03` §4 / `Checkpoint.lean`: the protocol
  quiesces appends, writes Begin, then snapshots the live
  ATT/DPT, which the runtime maintains incrementally and
  which therefore equal the fold over the stream up to
  the Begin). Appends are guarded by
  `hist.length + 1 < 2^64` — the commission's
  counters-never-overflow premise, at the one place the
  model mints a new LSN-valued field.

The invariant `XInv` ties the pieces together: the three
stream pieces project (via `proj`) onto S4.1's durable
stream and pending tail, `gone.length` is S4.1's
`deleted` count, and every published EndCheckpoint
satisfies `SnapCorrect` — S4.3's hypothesis pair, quoted
verbatim — against the ghost stream `hist = gone ++ dur
++ pend`, which no step ever rewrites below a published
checkpoint's Begin position (appends and checkpoint
publications only extend it; a crash drops only the
volatile tail, beyond every published Begin; truncation
moves a prefix from `dur` to `gone`, leaving the
concatenation untouched).

## The discharge, and the one mismatch

`snapshot_correct_of_named`: for a reachable state whose
selected meta names a checkpoint (the record at the
named index of the retained stream is an EndCheckpoint),
that record's stored snapshot satisfies Analysis's
hypothesis pair **exactly as S4.3 stated it**, and the
corollaries compose with
`Analysis.seeded_scan_att_eq_true` /
`seeded_scan_dpt_eq_true` (the seeded scan from the
named checkpoint yields the true tables) and with
`Analysis.reconstruction_att_eq_true` /
`reconstruction_dpt_eq_true` (the rung-2 form, via the
last EndCheckpoint of the retained stream).

The exact form is discharged under `w.deleted = 0`. The
mismatch, stated precisely: Analysis reads every LSN
field in the retained log's own index space (its fold
tags records from base `0`), while the writer model —
like the implementation — keeps global LSNs, and
truncation shifts the retained log's index space by the
deleted count. The two readings coincide iff no
truncation has shifted the retained log. In general the
strongest form that holds is `snapCorrect_global`: the
stored snapshot is correct against the global stream
`hist` (of which the retained log is the
`deleted`-shifted suffix) — which is the form the
implementation itself maintains, since its analysis tags
records from the log's true start LSN, not from `0`.
Restating Analysis with a base offset is S4.3's module
to change, not this one's; nothing here restates it.
-/

import Proofs.DurableInv
import Proofs.Analysis
import Proofs.RedoHistory

namespace SnapshotModel

open Model JomoDB Analysis DurableInv

/-! ### The projection to S4.1's record vocabulary -/

/-- The S0.6 record kind of a full record: span-carrying
records (Update, CLR) are `update`; full-page records
(PageImage, PageRewrite) are `pageImage`; the rest are
bookkeeping, with EndCheckpoint named. Mirrors the
classification `Durable.RecKind` documents. -/
def kindOf : LogRecordType → Durable.RecKind
  | .update => .update
  | .clr => .update
  | .pageImage => .pageImage
  | .pageRewrite => .pageImage
  | .commit => .commit
  | .endCheckpoint => .endCheckpoint
  | _ => .other

/-- A full record read at S4.1's abstraction: its kind,
and the page it touches. -/
def proj (r : LogRecord) : Durable.LogRec :=
  ⟨kindOf r.type, r.pageId.toNat⟩

/-! ### The snapshot a checkpoint publishes -/

/-- One ATT entry of the fold, encoded as the codec's
`AttEntry` (the `undoNextLsn` is not carried — adoption
reconstructs it, exactly as in Analysis). -/
def encAtt (p : JomoDB.TxId × AttState) : AttEntry :=
  { txId := p.1, status := p.2.status,
    firstLsn := UInt64.ofNat p.2.firstLsn,
    lastLsn := UInt64.ofNat p.2.lastLsn }

/-- One DPT entry of the fold, encoded as the codec's
`DptEntry`. -/
def encDpt (p : JomoDB.PageId × Nat) : DptEntry :=
  { pageId := p.1, recLsn := UInt64.ofNat p.2 }

/-- The EndCheckpoint record the checkpoint step
publishes over the stream `S`: the snapshot is the
fold's true tables of `S`, and the Begin position is
`S.length` — the fold point, the position the Begin
record occupies in the abstract stream (the End record
itself lands there, there being no separate Begin
record in this model; a Begin record is a no-op for the
tables, so the fold at the Begin and the fold over `S`
agree). All other fields take their defaults, as the
implementation's EndCheckpoint leaves them. -/
def ckptRecord (S : List LogRecord) : LogRecord :=
  { type := .endCheckpoint,
    beginCheckpointLsn := UInt64.ofNat S.length,
    att := ((trueTables S).att.map encAtt).toArray,
    dpt := ((trueTables S).dpt.map encDpt).toArray }

theorem proj_ckptRecord (S : List LogRecord) :
    proj (ckptRecord S) = ⟨.endCheckpoint, 0⟩ := by
  rfl

/-- S4.3's snapshot-correctness hypothesis pair, quoted
verbatim from `Analysis.seeded_scan_att_eq_true` /
`seeded_scan_dpt_eq_true` (with `snapAtt := snapAttOf c`,
`snapDpt := snapDptOf c`, `B := c.beginCheckpointLsn.toNat`,
`R := S`): the snapshot a checkpoint record `c` carries
is the true tables of the prefix up to its Begin. -/
def SnapCorrect (S : List LogRecord) (c : LogRecord) : Prop :=
  (∀ T, alookup (snapAttOf c) T
      = (alookup (trueTables (S.take c.beginCheckpointLsn.toNat)).att T).map
        snapEntryOf) ∧
  (∀ p, alookup (snapDptOf c) p
      = alookup (trueTables (S.take c.beginCheckpointLsn.toNat)).dpt p)

/-! ### Lookup over a mapped association list -/

theorem mem_of_alookup {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} {v : β} :
    alookup l k = some v → (k, v) ∈ l := by
  induction l with
  | nil => simp [alookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [alookup] at h
    by_cases hak : a = k
    · subst hak
      rw [if_pos rfl] at h
      cases h
      exact List.mem_cons_self
    · rw [if_neg hak] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem alookup_map_snd {α β γ : Type} [DecidableEq α]
    (l : List (α × β)) (f : β → γ) (k : α) :
    alookup (l.map (fun p => (p.1, f p.2))) k
      = (alookup l k).map f := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, alookup]
    by_cases hak : a = k
    · subst hak
      rw [if_pos rfl, if_pos rfl]
      rfl
    · rw [if_neg hak, if_neg hak]
      exact ih

/-! ### The fold's entries carry in-stream positions -/

/-- Every ATT entry's first/last LSNs are below `n`:
the fold only ever writes the current record's LSN or
keeps a previous entry's fields. -/
def AttBounded (att : List (JomoDB.TxId × AttState)) (n : Nat) :
    Prop :=
  ∀ p ∈ att, p.2.firstLsn < n ∧ p.2.lastLsn < n

/-- Every DPT entry's recLSN is below `n`. -/
def DptBounded (dpt : List (JomoDB.PageId × Nat)) (n : Nat) :
    Prop :=
  ∀ p ∈ dpt, p.2 < n

theorem mem_aset_forward {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} {v : β} {x : α × β} :
    x ∈ aset l k v → x = (k, v) ∨ x ∈ l := by
  induction l with
  | nil =>
    intro h
    simp [aset] at h
    exact Or.inl h
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    intro h
    by_cases hak : a = k
    · subst hak
      simp [aset] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp [aset, hak] at h
      rcases h with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem attBounded_aset {att : List (JomoDB.TxId × AttState)}
    {n : Nat} (h : AttBounded att n) {k : JomoDB.TxId}
    {v : AttState} (hv : v.firstLsn < n ∧ v.lastLsn < n) :
    AttBounded (aset att k v) n := by
  intro p hp
  rcases mem_aset_forward hp with hp | hp
  · subst hp
    exact hv
  · exact h p hp

theorem dptBounded_aset {dpt : List (JomoDB.PageId × Nat)}
    {n : Nat} (h : DptBounded dpt n) {k : JomoDB.PageId}
    {v : Nat} (hv : v < n) :
    DptBounded (aset dpt k v) n := by
  intro p hp
  rcases mem_aset_forward hp with hp | hp
  · subst hp
    exact hv
  · exact h p hp

theorem mem_aremove {α β : Type} [DecidableEq α]
    {l : List (α × β)} {k : α} {p : α × β} :
    p ∈ aremove l k → p ∈ l := by
  induction l with
  | nil => simp [aremove]
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    intro h
    by_cases hak : a = k
    · subst hak
      simp [aremove] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp [aremove, hak] at h
      rcases h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih h)

/-- One ATT step keeps the bound: the new entry's
first/last LSNs are the step's LSN or the old entry's. -/
theorem stepTx_bounded {e : Option AttState} {lsn n : Nat}
    {r : LogRecord}
    (he : ∀ st, e = some st → st.firstLsn < n ∧ st.lastLsn < n)
    (hl : lsn < n) :
    ∀ st, stepTx e lsn r = some st →
      st.firstLsn < n ∧ st.lastLsn < n := by
  intro st h
  cases e with
  | none =>
    cases hr : r.type
    · -- update: two conditionals (fresh-entry, running test)
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> try contradiction <;> simp_all
      · contradiction
    · -- commit: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · contradiction
    · -- abort: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · contradiction
    · -- «end»: stepTx is `none`, so `h` is absurd
      simp only [stepTx, hr] at h
      cases h
    · -- clr: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · contradiction
    · -- pageImage: two conditionals
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> try contradiction <;> simp_all
      · contradiction
    · -- beginCheckpoint: stepTx is the identity on `e`
      simp only [stepTx, hr] at h
      cases h
    · -- endCheckpoint: identity
      simp only [stepTx, hr] at h
      cases h
    · -- fsmSnapshot: identity
      simp only [stepTx, hr] at h
      cases h
    · -- pageRewrite: two conditionals
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> try contradiction <;> simp_all
      · contradiction
  | some st₀ =>
    have hb := he st₀ rfl
    cases hr : r.type
    · -- update: two conditionals
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> simp_all
      · split <;> try (exact ⟨hb.1, hl⟩) <;> simp_all
    · -- commit: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · try (exact ⟨hb.1, hl⟩) <;> simp_all
    · -- abort: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · try (exact ⟨hb.1, hl⟩) <;> simp_all
    · -- «end»: stepTx is `none`, so `h` is absurd
      simp only [stepTx, hr] at h
      cases h
    · -- clr: one conditional
      simp only [stepTx, hr] at h
      cases h
      split
      · try (exact ⟨hl, hl⟩) <;> simp_all
      · try (exact ⟨hb.1, hl⟩) <;> simp_all
    · -- pageImage: two conditionals
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> simp_all
      · split <;> try (exact ⟨hb.1, hl⟩) <;> simp_all
    · -- beginCheckpoint: identity, so the result is `st₀`
      simp only [stepTx, hr] at h
      cases h
      exact hb
    · -- endCheckpoint: identity
      simp only [stepTx, hr] at h
      cases h
      exact hb
    · -- fsmSnapshot: identity
      simp only [stepTx, hr] at h
      cases h
      exact hb
    · -- pageRewrite: two conditionals
      simp only [stepTx, hr] at h
      cases h
      split
      · split <;> try (exact ⟨hl, hl⟩) <;> simp_all
      · split <;> try (exact ⟨hb.1, hl⟩) <;> simp_all

theorem applyAtt_bounded {att : List (JomoDB.TxId × AttState)}
    {n lsn : Nat} (h : AttBounded att n) (hl : lsn < n)
    (r : LogRecord) :
    AttBounded (applyAtt att lsn r) n := by
  by_cases h0 : r.txId == 0
  · have hEq : applyAtt att lsn r = att := by
      unfold applyAtt
      rw [if_pos h0]
    rw [hEq]
    exact h
  · have hlook : ∀ st, alookup att r.txId = some st →
        st.firstLsn < n ∧ st.lastLsn < n := by
      intro st hs
      exact h _ (mem_of_alookup hs)
    cases hstep : stepTx (alookup att r.txId) lsn r with
    | some e =>
      have hEq : applyAtt att lsn r = aset att r.txId e := by
        unfold applyAtt
        rw [if_neg h0, hstep]
      rw [hEq]
      exact attBounded_aset h (stepTx_bounded hlook hl e hstep)
    | none =>
      have hEq : applyAtt att lsn r = aremove att r.txId := by
        unfold applyAtt
        rw [if_neg h0, hstep]
      rw [hEq]
      intro p hp
      exact h p (mem_aremove hp)

theorem applyRec_bounded {tb : Tables} {n lsn : Nat}
    (h1 : AttBounded tb.att n) (h2 : DptBounded tb.dpt n)
    (hl : lsn < n) (r : LogRecord) :
    AttBounded (applyRec tb lsn r).att n ∧
      DptBounded (applyRec tb lsn r).dpt n := by
  constructor
  · exact applyAtt_bounded h1 hl r
  · unfold applyRec
    by_cases hd : dptHit tb r
    · rw [if_pos hd]
      exact dptBounded_aset h2 hl
    · rw [if_neg hd]
      exact h2

theorem analyzeTagged_bounded (seed : Tables) :
    ∀ (Y : List (Nat × LogRecord)) (n : Nat),
      AttBounded seed.att n → DptBounded seed.dpt n →
      (∀ q ∈ Y, q.1 < n) →
      AttBounded (analyzeTagged seed Y).att n ∧
        DptBounded (analyzeTagged seed Y).dpt n := by
  intro Y
  induction Y generalizing seed with
  | nil => intro n h1 h2 _; exact ⟨h1, h2⟩
  | cons q Y ih =>
    intro n h1 h2 hq
    have hq1 : q.1 < n := hq q (List.mem_cons_self)
    have hstep := applyRec_bounded h1 h2 hq1 q.2
    exact ih (applyRec seed q.1 q.2) n hstep.1 hstep.2
      (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))

theorem tagFrom_fst_lt (base : Nat) :
    ∀ (S : List LogRecord) (q : Nat × LogRecord),
      q ∈ tagFrom base S → q.1 < base + S.length := by
  intro S
  induction S generalizing base with
  | nil => intro q hq; simp [tagFrom] at hq
  | cons r S ih =>
    intro q hq
    simp only [tagFrom, List.mem_cons] at hq
    cases hq with
    | inl h =>
      subst h
      simp only [List.length_cons]
      omega
    | inr h =>
      have h' := ih (base + 1) q h
      simp only [List.length_cons] at h' ⊢
      omega

theorem trueTables_att_bounded (S : List LogRecord) :
    AttBounded (trueTables S).att S.length := by
  have h := analyzeTagged_bounded emptyTables (tagFrom 0 S)
    S.length (fun p hp => by simp [emptyTables] at hp)
    (fun p hp => by simp [emptyTables] at hp)
    (fun q hq => by
      have := tagFrom_fst_lt 0 S q hq
      simpa using this)
  exact h.1

theorem trueTables_dpt_bounded (S : List LogRecord) :
    DptBounded (trueTables S).dpt S.length := by
  have h := analyzeTagged_bounded emptyTables (tagFrom 0 S)
    S.length (fun p hp => by simp [emptyTables] at hp)
    (fun p hp => by simp [emptyTables] at hp)
    (fun q hq => by
      have := tagFrom_fst_lt 0 S q hq
      simpa using this)
  exact h.2

/-! ### The published record carries the correct snapshot -/

theorem snapAttOf_ckptRecord (S : List LogRecord)
    (hS : S.length < 2 ^ 64) :
    snapAttOf (ckptRecord S)
      = (trueTables S).att.map
        (fun p => (p.1, snapEntryOf p.2)) := by
  have hmap : ((trueTables S).att.map encAtt).toArray.toList
      = (trueTables S).att.map encAtt := by simp
  unfold snapAttOf ckptRecord
  rw [hmap, List.map_map]
  apply List.map_congr_left
  intro p hp
  have hb := trueTables_att_bounded S p hp
  have h1 : (UInt64.ofNat p.2.firstLsn).toNat = p.2.firstLsn :=
    RedoHistory.lsn_ofNat_toNat _ (by have h' := hb.1; omega)
  have h2 : (UInt64.ofNat p.2.lastLsn).toNat = p.2.lastLsn :=
    RedoHistory.lsn_ofNat_toNat _ (by have h' := hb.2; omega)
  simp only [Function.comp_apply, encAtt, snapOfAttEntry,
    snapEntryOf, h1, h2]

/-- `List.map` is the identity when the function fixes
every member. -/
theorem map_id_of_forall_mem {α : Type} {f : α → α}
    {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, h a (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem snapDptOf_ckptRecord (S : List LogRecord)
    (hS : S.length < 2 ^ 64) :
    snapDptOf (ckptRecord S) = (trueTables S).dpt := by
  have hmap : ((trueTables S).dpt.map encDpt).toArray.toList
      = (trueTables S).dpt.map encDpt := by simp
  unfold snapDptOf ckptRecord
  rw [hmap, List.map_map]
  apply map_id_of_forall_mem
  intro p hp
  have hb := trueTables_dpt_bounded S p hp
  have h1 : (UInt64.ofNat p.2).toNat = p.2 :=
    RedoHistory.lsn_ofNat_toNat _ (by have h' := hb; omega)
  simp only [Function.comp_apply, encDpt, h1, Prod.eta]

/-- The record the checkpoint step publishes satisfies
`SnapCorrect` against the stream it extends: its Begin
position is the whole stream, so the prefix at the
Begin is the stream itself. -/
theorem snapCorrect_ckptRecord (S : List LogRecord)
    (hS : S.length < 2 ^ 64) :
    SnapCorrect (S ++ [ckptRecord S]) (ckptRecord S) := by
  have hB : (ckptRecord S).beginCheckpointLsn.toNat
      = S.length :=
    RedoHistory.lsn_ofNat_toNat _ hS
  have htake : (S ++ [ckptRecord S]).take
        (ckptRecord S).beginCheckpointLsn.toNat = S := by
    rw [hB]
    rw [List.take_append_of_le_length (Nat.le_refl S.length),
      List.take_length]
  constructor
  · intro T
    rw [htake, snapAttOf_ckptRecord S hS, alookup_map_snd]
  · intro p
    rw [htake, snapDptOf_ckptRecord S hS]

/-! ### The extended writer state

S4.1's writer state tracks the durable log only as
kind/page projections (`Durable.LogRec`) and its meta
names a checkpoint only by index — no snapshot content
exists anywhere in that model. The extended state below
layers ghost *full-record* streams on top of an
unchanged `WState`: `gone` (the truncated-away prefix),
`dur` (the durable records) and `pend` (the volatile
tail), plus the list `ckpts` of global positions whose
checkpoint has been published. The ghost streams project
onto the S4.1 state (`hdur`, `hpend`, `hghost`), so every
extended execution shadows an S4.1 execution. -/

/-- The extended writer state. -/
structure XState where
  w : WState
  gone : List LogRecord
  dur : List LogRecord
  pend : List LogRecord
  ckpts : List Nat

/-- The ghost global stream: every record ever appended,
oldest first. Its indices are the global LSNs — the
index space the full records' LSN fields live in. -/
def hist (x : XState) : List LogRecord :=
  x.gone ++ x.dur ++ x.pend

/-- The extended invariant. The last three components say
that the checkpoints recorded in `ckpts` are exactly the
EndCheckpoint records of the global stream, each sitting
at its own Begin position, durable (below the
gone/durable frontier), and snapshot-correct against the
global stream. -/
structure XInv (x : XState) : Prop where
  hghost : x.gone.length = x.w.deleted
  hdur : x.dur.map proj = Durable.durableRecs x.w.d
  hpend : x.pend.map proj = x.w.d.pending
  hlen : (hist x).length < 2 ^ 64
  hck : ∀ g ∈ x.ckpts, ∃ c, (hist x)[g]? = some c
    ∧ c.type = .endCheckpoint
    ∧ c.beginCheckpointLsn.toNat = g
    ∧ SnapCorrect (hist x) c
  hckAll : ∀ i c, (hist x)[i]? = some c
    → c.type = .endCheckpoint → i ∈ x.ckpts
  hckBelow : ∀ g ∈ x.ckpts,
    g < x.gone.length + x.dur.length

/-- The created database, extended: S4.1's genesis state
with empty ghost streams. -/
def initialX : XState :=
  { w := initialW, gone := [], dur := [], pend := [],
    ckpts := [] }

/-- Labels of the extended model. `append` carries the
full record; its S4.1 shadow appends only the record's
projection. An EndCheckpoint record may not be appended
directly (see `ghostOf`): the only step that writes one
is `endCkpt`, mirroring the implementation, where
`appendEndCheckpoint` is the only writer of
EndCheckpoint records. -/
inductive XLabel where
  | append (r : LogRecord)
  | flush
  | rotate
  | landWriteBack (p : Nat)
  | writeBack (p stamp : Nat)
  | endCkpt (bound : Nat)
  | publish (m : Durable.Meta) (role : Option (Nat × Nat))
  | endPublish
  | crash (metaRes : Durable.MetaRes)
    (pageRes : List (Nat × Durable.PageRes))
  | truncate
  | openRung1
  | openRung2
  | republishRung2

/-- The S4.1 shadow of an extended label. -/
def wlabelOf : XLabel → WLabel
  | .append r => .lift (.appendRec (proj r))
  | .flush => .lift .flushLog
  | .rotate => .lift .rotateSeg
  | .landWriteBack p => .lift (.landWriteBack p)
  | .writeBack p s => .writeBack p s
  | .endCkpt b => .endCkpt b
  | .publish m role => .publish m role
  | .endPublish => .endPublish
  | .crash mr pr => .crash mr pr
  | .truncate => .truncate
  | .openRung1 => .openRung1
  | .openRung2 => .openRung2
  | .republishRung2 => .republishRung2

/-- The ghost update of an extended step.

**How the snapshot content is determined:** at the
`endCkpt` step the published record is
`ckptRecord (hist x)` — its ATT/DPT payloads are the
encodings of the analysis fold's true tables of the
whole stream so far, and its Begin position is the
stream's length. This is the writer-side rule of design
03 §4 as the implementation performs it: the checkpoint
writer serialises the live ATT/DPT, which the runtime
maintains incrementally and which therefore equal the
fold of the log up to the Begin record; the abstract
stream has no separate Begin record (a Begin record is
a table no-op in the fold), so the End record lands at
the Begin position itself. The appends and the
checkpoint step are guarded by the counters-never-
overflow premise (`hist.length + 1 < 2^64`). -/
def ghostOf (x : XState) : XLabel → Option XState
  | .append r =>
    if r.type = .endCheckpoint then none
    else if (hist x).length + 1 < 2 ^ 64 then
      some { x with pend := x.pend ++ [r] }
    else none
  | .flush => some { x with
      dur := x.dur ++ x.pend, pend := [] }
  | .rotate => some x
  | .landWriteBack _ => some x
  | .writeBack _ _ => some x
  | .endCkpt _ =>
    if (hist x).length + 1 < 2 ^ 64 then
      some { x with
        dur := x.dur ++ x.pend ++ [ckptRecord (hist x)],
        pend := [],
        ckpts := x.ckpts ++ [(hist x).length] }
    else none
  | .publish _ _ => some x
  | .endPublish => some x
  | .crash _ _ => some { x with pend := [] }
  | .truncate =>
    match x.w.named with
    | some (bound, _) =>
      let m := droppedLen x.w.d.segs (bound - x.w.deleted)
      some { x with
        gone := x.gone ++ x.dur.take m,
        dur := x.dur.drop m }
    | none => some x
  | .openRung1 => some x
  | .openRung2 => some x
  | .republishRung2 => some x

/-- One extended step: the S4.1 shadow step and the
ghost update must both succeed. -/
def xnext (x : XState) (l : XLabel) : Option XState :=
  (wnext x.w (wlabelOf l)).bind (fun w' =>
    (ghostOf x l).map (fun g => { g with w := w' }))

/-- Run a finite label sequence from `x`. -/
def xrunFrom (x : XState) : List XLabel → Option XState
  | [] => some x
  | l :: ls => match xnext x l with
    | none => none
    | some x' => xrunFrom x' ls

/-- A full extended execution: `ls` runs from the
created database to `x`. -/
def XExecution (ls : List XLabel) (x : XState) : Prop :=
  xrunFrom initialX ls = some x

/-- The length of the global stream. -/
theorem hist_length (x : XState) :
    (hist x).length
      = x.gone.length + x.dur.length + x.pend.length := by
  simp only [hist, List.length_append]

/-- `SnapCorrect` depends on the stream only through
its prefix at the Begin position. -/
theorem snapCorrect_congr {S S' : List LogRecord}
    {c : LogRecord}
    (h : S.take c.beginCheckpointLsn.toNat
      = S'.take c.beginCheckpointLsn.toNat)
    (hS : SnapCorrect S c) : SnapCorrect S' c := by
  unfold SnapCorrect at *
  rwa [h] at hS

/-- Below the durable frontier, the global stream and
its durable prefix agree on prefixes. -/
theorem take_hist_dur {x : XState} {B : Nat}
    (hB : B ≤ x.gone.length + x.dur.length) :
    (hist x).take B = (x.gone ++ x.dur).take B := by
  unfold hist
  exact List.take_append_of_le_length
    (by rw [List.length_append]; exact hB)

/-- Below the durable frontier, the global stream and
its durable prefix agree on lookups. -/
theorem getElem?_hist_dur {x : XState} {g : Nat}
    (hg : g < x.gone.length + x.dur.length) :
    (hist x)[g]? = (x.gone ++ x.dur)[g]? := by
  unfold hist
  exact List.getElem?_append_left
    (by rw [List.length_append]; exact hg)

/-- The invariant holds at creation. -/
theorem xinv_initial : XInv initialX := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · decide
  · intro g hg
    simp [initialX] at hg
  · intro i c h
    simp [hist, initialX] at h
  · intro g hg
    simp [initialX] at hg


/-! ### Field facts about S4.1 steps

The preservation proof needs, for each shadow step, how
the durable state's log fields move. These are read off
`wnext`/`dnext` directly. -/

/-- Converse of `wnext_lift_of_dnext`: a successful
lifted step comes from a successful S0.6 step. -/
theorem wnext_lift_facts {w w' : WState} {l : Durable.DLabel}
    (hl : liftable l = true)
    (h : wnext w (.lift l) = some w') :
    ∃ d', Durable.dnext w.d l = some d'
      ∧ w' = { w with d := d' } := by
  cases hd : Durable.dnext w.d l with
  | none =>
    exfalso
    have h2 : wnext w (.lift l) = none :=
      wnext_lift_of_dnext_none hd
    rw [h2] at h
    cases h
  | some d' =>
    have h2 : wnext w (.lift l) = some { w with d := d' } :=
      wnext_lift_of_dnext hl hd
    rw [h2] at h
    exact ⟨d', rfl, (Option.some.inj h).symm⟩

/-- A landed write-back touches only the page table. -/
theorem dnext_landWriteBack_facts {d d' : Durable.DurableState}
    {p : Nat} (h : Durable.dnext d (.landWriteBack p) = some d') :
    d'.segs = d.segs ∧ d'.pending = d.pending := by
  cases hps : Durable.pageState d p with
  | some v =>
    cases v with
    | writing a b =>
      have h2 : Durable.dnext d (.landWriteBack p)
          = some { d with
            pages := Model.aset d.pages p (.stable b) } := by
        simp [Durable.dnext, hps]
      rw [h2] at h
      cases h
      exact ⟨rfl, rfl⟩
    | stable old =>
      exfalso
      have h2 : Durable.dnext d (.landWriteBack p) = none := by
        simp [Durable.dnext, hps]
      rw [h2] at h
      cases h
  | none =>
    exfalso
    have h2 : Durable.dnext d (.landWriteBack p) = none := by
      simp [Durable.dnext, hps]
    rw [h2] at h
    cases h

/-- A rotation appends an empty segment and requires an
empty pending tail. -/
theorem dnext_rotate_facts {d d' : Durable.DurableState}
    (h : Durable.dnext d .rotateSeg = some d') :
    d' = { d with segs := d.segs ++ [[]] }
      ∧ d.pending = [] := by
  cases hp : d.pending with
  | nil =>
    have h2 : Durable.dnext d .rotateSeg
        = some { d with segs := d.segs ++ [[]] } := by
      simp [Durable.dnext, hp]
    rw [h2] at h
    cases h
    exact ⟨by rw [hp], rfl⟩
  | cons a t =>
    exfalso
    have h2 : Durable.dnext d .rotateSeg = none := by
      simp [Durable.dnext, hp]
    rw [h2] at h
    cases h

/-- A page write-back (the WLabel) touches only the
page table of the durable state. -/
theorem wnext_writeBack_facts {w w' : WState}
    {p stamp : Nat}
    (h : wnext w (.writeBack p stamp) = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  by_cases hle : stamp > globalFlushed w
  · exfalso
    have h2 : wnext w (.writeBack p stamp) = none := by
      simp [wnext, hle]
    rw [h2] at h
    cases h
  · cases hps : Durable.pageState w.d p with
    | some v =>
      cases v with
      | stable old =>
        by_cases hle2 : old ≤ stamp
        · have h2 : wnext w (.writeBack p stamp)
              = some { w with d := { w.d with
                pages := Model.aset w.d.pages p
                  (.writing (some old) stamp) } } := by
            simp [wnext, hle, hps, hle2]
          rw [h2] at h
          cases h
          exact ⟨rfl, rfl, rfl⟩
        · exfalso
          have h2 : wnext w (.writeBack p stamp) = none := by
            simp [wnext, hle, hps, hle2]
          rw [h2] at h
          cases h
      | writing a b =>
        exfalso
        have h2 : wnext w (.writeBack p stamp) = none := by
          simp [wnext, hle, hps]
        rw [h2] at h
        cases h
    | none =>
      have h2 : wnext w (.writeBack p stamp)
          = some { w with d := { w.d with
            pages := Model.aset w.d.pages p
              (.writing none stamp) } } := by
        simp [wnext, hle, hps]
      rw [h2] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A publish step (either role) changes only meta
copies of the durable state, never the log. -/
theorem wnext_publish_facts {w w' : WState}
    {m : Durable.Meta} {role : Option (Nat × Nat)}
    (h : wnext w (.publish m role) = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  cases hd : Durable.dnext w.d (.publishMeta m) with
  | none =>
    exfalso
    have h2 : wnext w (.publish m role) = none := by
      cases role with
      | some be =>
        obtain ⟨bound, e⟩ := be
        by_cases hg : bound ≤ e ∧ endAt w e = true
            ∧ m.ckpt = some (e - w.deleted)
        · simp [wnext, hg, hd]
        · simp [wnext, hg]
      | none => simp [wnext, hd]
    rw [h2] at h
    cases h
  | some d' =>
    have hf := dnext_publishMeta_state_eq w.d d' m hd
    cases role with
    | some be =>
      obtain ⟨bound, e⟩ := be
      by_cases hg : bound ≤ e ∧ endAt w e = true
          ∧ m.ckpt = some (e - w.deleted)
      · have h2 : wnext w (.publish m (some (bound, e)))
            = some { { w with d := d' } with
              inflight := some (Durable.publishTarget w.d,
                some (bound, e)) } := by
          simp [wnext, hg, hd]
        rw [h2] at h
        cases h
        exact ⟨hf.1, hf.2.1, rfl⟩
      · exfalso
        have h2 : wnext w (.publish m (some (bound, e)))
            = none := by simp [wnext, hg]
        rw [h2] at h
        cases h
    | none =>
      have h2 : wnext w (.publish m none)
          = some { { w with d := d' } with
            inflight := some (Durable.publishTarget w.d, none) } := by
        simp [wnext, hd]
      rw [h2] at h
      cases h
      exact ⟨hf.1, hf.2.1, rfl⟩

/-- An `endPublish` step changes only meta copies of
the durable state (through the S0.6 `endPublish` and
the `landPublish` bookkeeping, neither of which touches
the log or the deleted count). -/
theorem wnext_endPublish_facts {w w' : WState}
    (h : wnext w .endPublish = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  cases hd : Durable.dnext w.d .endPublish with
  | none =>
    exfalso
    have h2 : wnext w .endPublish = none := by
      simp [wnext, hd]
    rw [h2] at h
    cases h
  | some d' =>
    have hf : d'.segs = w.d.segs ∧ d'.pending = w.d.pending := by
      cases hA : w.d.metaA <;> cases hB : w.d.metaB <;>
        simp only [Durable.dnext, hA, hB] at hd <;> cases hd <;>
        exact ⟨rfl, rfl⟩
    cases hi : w.inflight with
    | some ir =>
      obtain ⟨t, role⟩ := ir
      cases role with
      | some be =>
        obtain ⟨bound, e⟩ := be
        have h2 : wnext w .endPublish
            = some { (landPublish w t (some (bound, e)))
              with d := d' } := by
          simp only [wnext, hd, hi]
        rw [h2] at h
        cases h
        exact ⟨hf.1, hf.2, rfl⟩
      | none =>
        have h2 : wnext w .endPublish
            = some { (landPublish w t none) with d := d' } := by
          simp only [wnext, hd, hi]
        rw [h2] at h
        cases h
        exact ⟨hf.1, hf.2, rfl⟩
    | none =>
      exfalso
      have h2 : wnext w .endPublish = none := by
        simp [wnext, hd, hi]
      rw [h2] at h
      cases h

/-- A crash clears the pending tail and resolves meta
copies and pages; the durable segments and the deleted
count are untouched. -/
theorem wnext_crash_facts {w w' : WState}
    {mr : Durable.MetaRes}
    {pr : List (Nat × Durable.PageRes)}
    (h : wnext w (.crash mr pr) = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = []
      ∧ w'.deleted = w.deleted := by
  have hd : Durable.dnext w.d (.crash mr pr)
      = some { w.d with
        pending := [],
        metaA := Durable.resolveMeta mr w.d.metaA,
        metaB := Durable.resolveMeta mr w.d.metaB,
        pages := Durable.resolvePages pr w.d.pages } := rfl
  cases hi : w.inflight with
  | some ir =>
    obtain ⟨t, role⟩ := ir
    cases mr with
    | landed =>
      cases role with
      | some be =>
        obtain ⟨bound, e⟩ := be
        have h2 : wnext w (.crash .landed pr)
            = some { (landPublish w t (some (bound, e))) with
              d := { w.d with
                pending := [],
                metaA := Durable.resolveMeta .landed w.d.metaA,
                metaB := Durable.resolveMeta .landed w.d.metaB,
                pages := Durable.resolvePages pr w.d.pages } } := by
          simp only [wnext, hd, hi]
        rw [h2] at h
        cases h
        exact ⟨rfl, rfl, rfl⟩
      | none =>
        have h2 : wnext w (.crash .landed pr)
            = some { (landPublish w t none) with
              d := { w.d with
                pending := [],
                metaA := Durable.resolveMeta .landed w.d.metaA,
                metaB := Durable.resolveMeta .landed w.d.metaB,
                pages := Durable.resolvePages pr w.d.pages } } := by
          simp only [wnext, hd, hi]
        rw [h2] at h
        cases h
        exact ⟨rfl, rfl, rfl⟩
    | reverted =>
      have h2 : wnext w (.crash .reverted pr)
          = some { { w with
            d := { w.d with
              pending := [],
              metaA := Durable.resolveMeta .reverted w.d.metaA,
              metaB := Durable.resolveMeta .reverted w.d.metaB,
              pages := Durable.resolvePages pr w.d.pages } }
            with inflight := none } := by
        simp only [wnext, hd, hi]
      rw [h2] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    | torn =>
      have h2 : wnext w (.crash .torn pr)
          = some { { w with
            d := { w.d with
              pending := [],
              metaA := Durable.resolveMeta .torn w.d.metaA,
              metaB := Durable.resolveMeta .torn w.d.metaB,
              pages := Durable.resolvePages pr w.d.pages } }
            with inflight := none } := by
        simp only [wnext, hd, hi]
      rw [h2] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
  | none =>
    have h2 : wnext w (.crash mr pr)
        = some { w with
          d := { w.d with
            pending := [],
            metaA := Durable.resolveMeta mr w.d.metaA,
            metaB := Durable.resolveMeta mr w.d.metaB,
            pages := Durable.resolvePages pr w.d.pages } } := by
      simp only [wnext, hd, hi]
    rw [h2] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- Rung-1 open only records which copy was loaded. -/
theorem wnext_openRung1_facts {w w' : WState}
    (h : wnext w .openRung1 = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  cases hsel : selCopy w.d with
  | some c =>
    have h2 : wnext w .openRung1
        = some { w with loadedFrom := some c } := by
      simp only [wnext, hsel]
    rw [h2] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    exfalso
    have h2 : wnext w .openRung1 = none := by
      simp [wnext, hsel]
    rw [h2] at h
    cases h

/-- Rung-2 open is a pure read: the state is unchanged. -/
theorem wnext_openRung2_facts {w w' : WState}
    (h : wnext w .openRung2 = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  by_cases hcond : ((Durable.intactMeta w.d.metaA).isNone
      && (Durable.intactMeta w.d.metaB).isNone
      && !w.d.segs.isEmpty && !Durable.isPublishing w.d.metaA
      && !Durable.isPublishing w.d.metaB) = true
  · have h2 : wnext w .openRung2 = some w := by
      simp [wnext, hcond]
    rw [h2] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have h2 : wnext w .openRung2 = none := by
      simp [wnext, hcond]
    rw [h2] at h
    cases h

/-- The rung-2 republish installs a fresh genesis meta
in both copies; the log is untouched. -/
theorem wnext_republish_facts {w w' : WState}
    (h : wnext w .republishRung2 = some w') :
    w'.d.segs = w.d.segs ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted := by
  by_cases hcond : ((Durable.intactMeta w.d.metaA).isNone
      && (Durable.intactMeta w.d.metaB).isNone
      && !Durable.isPublishing w.d.metaA
      && !Durable.isPublishing w.d.metaB) = true
  · have h2 : wnext w .republishRung2
        = some { { w with
          d := { { w.d with
              metaA := .intact ⟨1,
                P2.lastEndIdx (P2.validPrefix w.d)⟩ } with
            metaB := .intact ⟨1,
              P2.lastEndIdx (P2.validPrefix w.d)⟩ } }
          with loadedFrom := some 0 } := by
      simp [wnext, hcond]
    rw [h2] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have h2 : wnext w .republishRung2 = none := by
      simp [wnext, hcond]
    rw [h2] at h
    cases h

/-- A truncation step: the named checkpoint's bound
licenses dropping whole leading segments; the pending
tail and the new deleted count are as stated. -/
theorem wnext_truncate_facts {w w' : WState}
    (h : wnext w .truncate = some w') :
    ∃ bound e, w.named = some (bound, e)
      ∧ w'.d.segs = w.d.segs.drop
          (dropCount w.d.segs (bound - w.deleted))
      ∧ w'.d.pending = w.d.pending
      ∧ w'.deleted = w.deleted
          + droppedLen w.d.segs (bound - w.deleted) := by
  by_cases hi : w.inflight = none
  · cases hn : w.named with
    | some be =>
      obtain ⟨bound, e⟩ := be
      by_cases hg : w.deleted ≤ bound ∧ bound ≤ e
          ∧ endAt w e = true
      · have h2 : wnext w .truncate
            = some { { { { w with
              d := { w.d with
                segs := w.d.segs.drop
                  (dropCount w.d.segs (bound - w.deleted)) } }
              with deleted := w.deleted
                + droppedLen w.d.segs (bound - w.deleted) }
              with lastTrunc := some e }
              with truncBound := some bound } := by
          simp only [wnext, hi, hn, hg, ne_eq,
            eq_self_iff_true, not_true_eq_false, ite_false,
            true_and, and_true, ite_true]
        rw [h2] at h
        cases h
        exact ⟨bound, e, rfl, rfl, rfl, rfl⟩
      · exfalso
        have h2 : wnext w .truncate = none := by
          simp [wnext, hi, hn, hg]
        rw [h2] at h
        cases h
    | none =>
      exfalso
      have h2 : wnext w .truncate = none := by
        simp [wnext, hi, hn]
      rw [h2] at h
      cases h
  · exfalso
    have h2 : wnext w .truncate = none := by
      simp only [wnext, hi, ne_eq, not_false_eq_true,
        ite_true]
    rw [h2] at h
    cases h


/-- Unpack a successful extended step into its shadow
step and its ghost update. -/
theorem xnext_facts {x x' : XState} {l : XLabel}
    (hs : xnext x l = some x') :
    ∃ w' g, wnext x.w (wlabelOf l) = some w'
      ∧ ghostOf x l = some g ∧ x' = { g with w := w' } := by
  unfold xnext at hs
  rw [Option.bind_eq_some_iff] at hs
  obtain ⟨w', hw, h3⟩ := hs
  rw [Option.map_eq_some_iff] at h3
  obtain ⟨g, hg, h4⟩ := h3
  exact ⟨w', g, hw, hg, h4.symm⟩

/-- The invariant is preserved by every extended step.
The proof is by label; the interesting cases are
`append` (the global stream grows at the end, below
every published checkpoint's Begin), `endCkpt` (a new
checkpoint is published with the fold-determined
snapshot), `crash` (the volatile tail is lost, but
published checkpoints sit below the durable frontier),
and `truncate` (the global stream is literally
unchanged; only the gone/durable split moves). -/
theorem xinv_step {x x' : XState} {l : XLabel} (hx : XInv x)
    (hs : xnext x l = some x') : XInv x' := by
  cases l with
  | append r =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    by_cases hne : r.type = .endCheckpoint
    · exfalso
      have hgn : ghostOf x (.append r) = none := by
        simp [ghostOf, hne]
      rw [hgn] at hg
      cases hg
    by_cases hlt : (hist x).length + 1 < 2 ^ 64
    · have hgeq : g = { x with pend := x.pend ++ [r] } := by
        have hgg : ghostOf x (.append r)
            = some { x with pend := x.pend ++ [r] } := by
          simp [ghostOf, hne, hlt]
        rw [hgg] at hg
        exact (Option.some.inj hg).symm
      subst hgeq
      have hw2 : wnext x.w (.lift (.appendRec (proj r)))
          = some w' := hw
      rw [wnext_lift_appendRec] at hw2
      cases hw2
      have hhist : hist { { x with pend := x.pend ++ [r] }
            with w := { x.w with
              d := { x.w.d with
                pending := x.w.d.pending ++ [proj r] } } }
          = hist x ++ [r] := by
        simp [hist, List.append_assoc]
      refine ⟨hx.hghost, hx.hdur, ?_, ?_, ?_, ?_,
        hx.hckBelow⟩
      · show (x.pend ++ [r]).map proj
            = x.w.d.pending ++ [proj r]
        rw [List.map_append, hx.hpend]
        rfl
      · rw [hhist, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      · intro g hg2
        obtain ⟨c, hget, ht, hB, hsnap⟩ :=
          hx.hck g hg2
        have hgl : g < (hist x).length := by
          have hb := hx.hckBelow g hg2
          rw [hist_length]
          omega
        refine ⟨c, ?_, ht, hB, ?_⟩
        · rw [hhist, List.getElem?_append_left hgl]
          exact hget
        · apply snapCorrect_congr _ hsnap
          rw [hhist]
          refine (List.take_append_of_le_length ?_).symm
          rw [hB]
          omega
      · intro i c hi ht
        rw [hhist] at hi
        by_cases hii : i < (hist x).length
        · rw [List.getElem?_append_left hii] at hi
          exact hx.hckAll i c hi ht
        · have hle : (hist x).length ≤ i := by omega
          rw [List.getElem?_append_right hle] at hi
          cases hcase : i - (hist x).length with
          | zero =>
            rw [hcase] at hi
            have hrc : r = c := Option.some.inj hi
            exfalso
            apply hne
            rw [hrc]
            exact ht
          | succ k =>
            simp [hcase] at hi
    · exfalso
      have hgn : ghostOf x (.append r) = none := by
        simp [ghostOf, hne, hlt]
      rw [hgn] at hg
      cases hg
  | flush =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = { x with
        dur := x.dur ++ x.pend, pend := [] } := by
      have hgg : ghostOf x .flush
          = some { x with
            dur := x.dur ++ x.pend, pend := [] } := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    subst hgeq
    obtain ⟨d', hd, hw'⟩ := wnext_lift_facts rfl hw
    subst hw'
    have hhist : hist { { x with
            dur := x.dur ++ x.pend, pend := [] }
          with w := { x.w with d := d' } }
        = hist x := by
      simp [hist, List.append_assoc]
    cases hp : x.w.d.pending with
    | nil =>
      have hd' : d' = x.w.d := by
        have h2 : Durable.dnext x.w.d .flushLog
            = some x.w.d := by
          simp [Durable.dnext, hp]
        rw [h2] at hd
        exact (Option.some.inj hd).symm
      subst hd'
      have hpendnil : x.pend = [] := by
        have h1 : x.pend.map proj = [] := by
          rw [hx.hpend, hp]
        cases h2 : x.pend with
        | nil => rfl
        | cons a t =>
          rw [h2] at h1
          simp at h1
      refine ⟨hx.hghost, ?_, ?_, ?_, ?_, ?_, by
        intro g hg2
        have hg' : g ∈ x.ckpts := hg2
        have hb := hx.hckBelow g hg'
        show g < x.gone.length + (x.dur ++ x.pend).length
        rw [List.length_append]
        omega⟩
      · show (x.dur ++ x.pend).map proj
            = Durable.durableRecs x.w.d
        rw [hpendnil, List.append_nil]
        exact hx.hdur
      · show ([] : List LogRecord).map proj
            = x.w.d.pending
        rw [hp]
        rfl
      · rw [hhist]
        exact hx.hlen
      · intro g hg2
        rw [hhist]
        exact hx.hck g hg2
      · intro i c hi ht
        rw [hhist] at hi
        exact hx.hckAll i c hi ht
    | cons a t =>
      have hd' : d' = { x.w.d with
          segs := Durable.appendToLast x.w.d.segs x.w.d.pending,
          pending := [] } := by
        have h2 : Durable.dnext x.w.d .flushLog
            = some { x.w.d with
              segs := Durable.appendToLast x.w.d.segs x.w.d.pending,
              pending := [] } := by
          simp [Durable.dnext, hp]
        rw [h2] at hd
        exact (Option.some.inj hd).symm
      subst hd'
      refine ⟨hx.hghost, ?_, ?_, ?_, ?_, ?_, by
        intro g hg2
        have hg' : g ∈ x.ckpts := hg2
        have hb := hx.hckBelow g hg'
        show g < x.gone.length + (x.dur ++ x.pend).length
        rw [List.length_append]
        omega⟩
      · show (x.dur ++ x.pend).map proj
            = Durable.durableRecs { x.w.d with
              segs := Durable.appendToLast x.w.d.segs x.w.d.pending,
              pending := [] }
        rw [List.map_append, hx.hdur, hx.hpend]
        show Durable.durableRecs x.w.d ++ x.w.d.pending
            = Durable.durableRecs { x.w.d with
              segs := Durable.appendToLast x.w.d.segs x.w.d.pending,
              pending := [] }
        simp only [Durable.durableRecs,
          appendToLast_flatten, List.append_nil]
      · show ([] : List LogRecord).map proj = []
        rfl
      · rw [hhist]
        exact hx.hlen
      · intro g hg2
        rw [hhist]
        exact hx.hck g hg2
      · intro i c hi ht
        rw [hhist] at hi
        exact hx.hckAll i c hi ht
  | rotate =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x .rotate = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    obtain ⟨d', hd, hw'⟩ := wnext_lift_facts rfl hw
    subst hw'
    obtain ⟨hd', hpend0⟩ := dnext_rotate_facts hd
    subst hd'
    have hpendnil : x.pend = [] := by
      have h1 : x.pend.map proj = [] := by
        rw [hx.hpend, hpend0]
      cases h2 : x.pend with
      | nil => rfl
      | cons a t =>
        rw [h2] at h1
        simp at h1
    refine ⟨hx.hghost, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.dur.map proj = Durable.durableRecs
          { x.w.d with segs := x.w.d.segs ++ [[]] }
      rw [hx.hdur]
      simp [Durable.durableRecs]
    · show x.pend.map proj
          = ({ x.w.d with segs := x.w.d.segs ++ [[]] }).pending
      exact hx.hpend
  | landWriteBack p =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x (.landWriteBack p) = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    obtain ⟨d', hd, hw'⟩ := wnext_lift_facts rfl hw
    subst hw'
    obtain ⟨hsegs, hpendf⟩ := dnext_landWriteBack_facts hd
    refine ⟨hx.hghost, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.dur.map proj = Durable.durableRecs d'
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = d'.pending
      rw [hx.hpend, hpendf]
  | writeBack p stamp =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x (.writeBack p stamp) = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_writeBack_facts hw
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
  | endCkpt bound =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    by_cases hlt : (hist x).length + 1 < 2 ^ 64
    · have hgeq : g = { x with
          dur := x.dur ++ x.pend ++ [ckptRecord (hist x)],
          pend := [],
          ckpts := x.ckpts ++ [(hist x).length] } := by
        have hgg : ghostOf x (.endCkpt bound)
            = some { x with
              dur := x.dur ++ x.pend ++ [ckptRecord (hist x)],
              pend := [],
              ckpts := x.ckpts ++ [(hist x).length] } := by
          simp [ghostOf, hlt]
        rw [hgg] at hg
        exact (Option.some.inj hg).symm
      subst hgeq
      have hw' : w' = { x.w with d := { x.w.d with
          segs := Durable.appendToLast x.w.d.segs
            (x.w.d.pending
              ++ [⟨Durable.RecKind.endCheckpoint, 0⟩]),
          pending := [] } } := by
        have h1 : Durable.dnext x.w.d
              (.appendRec ⟨Durable.RecKind.endCheckpoint, 0⟩)
            = some { x.w.d with
              pending := x.w.d.pending
                ++ [⟨Durable.RecKind.endCheckpoint, 0⟩] } := rfl
        have h2 : Durable.dnext { x.w.d with
              pending := x.w.d.pending
                ++ [⟨Durable.RecKind.endCheckpoint, 0⟩] }
            .flushLog
            = some { x.w.d with
              segs := Durable.appendToLast x.w.d.segs
                (x.w.d.pending
                  ++ [⟨Durable.RecKind.endCheckpoint, 0⟩]),
              pending := [] } := by
          simp [Durable.dnext]
        by_cases hinfl : x.w.inflight = none
        · have h3 : wnext x.w (.endCkpt bound)
              = some { x.w with d := { x.w.d with
                segs := Durable.appendToLast x.w.d.segs
                  (x.w.d.pending
                    ++ [⟨Durable.RecKind.endCheckpoint, 0⟩]),
                pending := [] } } := by
            simp only [wnext, hinfl, h1, h2, ite_true, ne_eq,
              eq_self_iff_true, not_true_eq_false, ite_false]
          have hw2 : wnext x.w (.endCkpt bound)
              = some w' := hw
          rw [h3] at hw2
          exact (Option.some.inj hw2).symm
        · exfalso
          have hnone : wnext x.w (.endCkpt bound) = none := by
            simp only [wnext, hinfl, ne_eq, not_false_eq_true,
              ite_true]
          have hw2 : wnext x.w (.endCkpt bound)
              = some w' := hw
          rw [hnone] at hw2
          cases hw2
      subst hw'
      have hhist : hist { { x with
              dur := x.dur ++ x.pend ++ [ckptRecord (hist x)],
              pend := [],
              ckpts := x.ckpts ++ [(hist x).length] }
            with w := { x.w with d := { x.w.d with
              segs := Durable.appendToLast x.w.d.segs
                (x.w.d.pending
                  ++ [⟨Durable.RecKind.endCheckpoint, 0⟩]),
              pending := [] } } }
          = hist x ++ [ckptRecord (hist x)] := by
        simp [hist, List.append_assoc]
      have hS : (hist x).length < 2 ^ 64 := by omega
      refine ⟨hx.hghost, ?_, ?_, ?_, ?_, ?_, by
        intro g hg2
        have hg' : g ∈ x.ckpts ++ [(hist x).length] := hg2
        rw [List.mem_append] at hg'
        cases hg' with
        | inl hg' =>
          have hb := hx.hckBelow g hg'
          show g < x.gone.length
            + (x.dur ++ x.pend ++ [ckptRecord (hist x)]).length
          simp only [List.length_append, List.length_cons,
            List.length_nil]
          omega
        | inr hg' =>
          have hg2 : g = (hist x).length := by
            simp at hg'
            exact hg'
          subst hg2
          show (hist x).length < x.gone.length
            + (x.dur ++ x.pend ++ [ckptRecord (hist x)]).length
          simp only [List.length_append, List.length_cons,
            List.length_nil, hist_length]
          omega⟩
      · show (x.dur ++ x.pend ++ [ckptRecord (hist x)]).map proj
            = Durable.durableRecs { x.w.d with
              segs := Durable.appendToLast x.w.d.segs
                (x.w.d.pending
                  ++ [⟨Durable.RecKind.endCheckpoint, 0⟩]),
              pending := [] }
        rw [List.map_append, List.map_append, hx.hdur,
          hx.hpend]
        simp only [List.map_cons, List.map_nil,
          proj_ckptRecord, Durable.durableRecs,
          appendToLast_flatten, List.append_nil,
          List.append_assoc]
      · show ([] : List LogRecord).map proj = []
        rfl
      · rw [hhist, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      · intro g hg2
        have hg' : g ∈ x.ckpts ++ [(hist x).length] := hg2
        rw [List.mem_append] at hg'
        cases hg' with
        | inl hg' =>
          obtain ⟨c, hget, ht, hB, hsnap⟩ := hx.hck g hg'
          have hgl : g < (hist x).length := by
            have hb := hx.hckBelow g hg'
            rw [hist_length]
            omega
          refine ⟨c, ?_, ht, hB, ?_⟩
          · rw [hhist, List.getElem?_append_left hgl]
            exact hget
          · apply snapCorrect_congr _ hsnap
            rw [hhist]
            refine (List.take_append_of_le_length ?_).symm
            rw [hB]
            omega
        | inr hg' =>
          have hg2 : g = (hist x).length := by
            simp at hg'
            exact hg'
          subst hg2
          refine ⟨ckptRecord (hist x), ?_, rfl,
            RedoHistory.lsn_ofNat_toNat _ hS, ?_⟩
          · rw [hhist]
            simp
          · rw [hhist]
            exact snapCorrect_ckptRecord (hist x) hS
      · intro i c hi ht
        rw [hhist] at hi
        by_cases hii : i < (hist x).length
        · rw [List.getElem?_append_left hii] at hi
          exact List.mem_append_left _ (hx.hckAll i c hi ht)
        · have hle : (hist x).length ≤ i := by omega
          rw [List.getElem?_append_right hle] at hi
          cases hcase : i - (hist x).length with
          | zero =>
            have hi2 : i = (hist x).length := by omega
            subst hi2
            apply List.mem_append_right
            simp
          | succ k =>
            rw [hcase] at hi
            simp at hi
    · exfalso
      have hgn : ghostOf x (.endCkpt bound) = none := by
        simp [ghostOf, hlt]
      rw [hgn] at hg
      cases hg
  | publish m role =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x (.publish m role) = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    have hw2 : wnext x.w (.publish m role) = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_publish_facts hw2
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
  | endPublish =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x .endPublish = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    have hw2 : wnext x.w .endPublish = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_endPublish_facts hw2
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
  | crash mr pr =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = { x with pend := [] } := by
      have hgg : ghostOf x (.crash mr pr)
          = some { x with pend := [] } := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    subst hgeq
    have hw2 : wnext x.w (.crash mr pr) = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_crash_facts hw2
    have hhist : hist { { x with pend := [] } with w := w' }
        = x.gone ++ x.dur := by
      simp [hist]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show ([] : List LogRecord).map proj = w'.d.pending
      rw [hpendf]
      rfl
    · rw [hhist]
      have h1 := hx.hlen
      rw [hist_length] at h1
      simp only [List.length_append]
      omega
    · intro g hg2
      obtain ⟨c, hget, ht, hB, hsnap⟩ := hx.hck g hg2
      have hb := hx.hckBelow g hg2
      refine ⟨c, ?_, ht, hB, ?_⟩
      · rw [hhist, ← getElem?_hist_dur hb]
        exact hget
      · apply snapCorrect_congr _ hsnap
        rw [hhist, take_hist_dur (by rw [hB]; omega)]
    · intro i c hi ht
      rw [hhist] at hi
      by_cases hii : i < x.gone.length + x.dur.length
      · rw [← getElem?_hist_dur hii] at hi
        exact hx.hckAll i c hi ht
      · exfalso
        have hnone : (x.gone ++ x.dur)[i]? = none := by
          rw [List.getElem?_eq_none_iff, List.length_append]
          omega
        rw [hnone] at hi
        cases hi
  | truncate =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hw2 : wnext x.w .truncate = some w' := hw
    obtain ⟨bound, e, hn, hsegs, hpendf, hdelf⟩ :=
      wnext_truncate_facts hw2
    have hgeq : g = { x with
        gone := x.gone ++ x.dur.take
          (droppedLen x.w.d.segs (bound - x.w.deleted)),
        dur := x.dur.drop
          (droppedLen x.w.d.segs (bound - x.w.deleted)) } := by
      have hgg : ghostOf x .truncate
          = some { x with
            gone := x.gone ++ x.dur.take
              (droppedLen x.w.d.segs (bound - x.w.deleted)),
            dur := x.dur.drop
              (droppedLen x.w.d.segs (bound - x.w.deleted)) } := by
        simp [ghostOf, hn]
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    subst hgeq
    have hm : droppedLen x.w.d.segs (bound - x.w.deleted)
        ≤ x.dur.length := by
      have h2 : (x.w.d.segs.flatten).length
          = x.dur.length := by
        have h3 : x.dur.map proj = x.w.d.segs.flatten :=
          hx.hdur
        rw [← h3]
        simp [List.length_map]
      have h1 := flatten_take_length_le x.w.d.segs
        (dropCount x.w.d.segs (bound - x.w.deleted))
      rw [← h2]
      exact h1
    have hhist : hist { { x with
          gone := x.gone ++ x.dur.take
            (droppedLen x.w.d.segs (bound - x.w.deleted)),
          dur := x.dur.drop
            (droppedLen x.w.d.segs (bound - x.w.deleted)) }
        with w := w' } = hist x := by
      have hmid : (x.gone ++ x.dur.take
            (droppedLen x.w.d.segs (bound - x.w.deleted)))
          ++ x.dur.drop
            (droppedLen x.w.d.segs (bound - x.w.deleted))
          = x.gone ++ x.dur := by
        rw [List.append_assoc, List.take_append_drop]
      simp only [hist]
      rw [hmid]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (x.gone ++ x.dur.take
          (droppedLen x.w.d.segs (bound - x.w.deleted))).length
        = w'.deleted
      rw [hdelf, List.length_append, List.length_take,
        hx.hghost]
      omega
    · show (x.dur.drop
          (droppedLen x.w.d.segs (bound - x.w.deleted))).map proj
        = Durable.durableRecs w'.d
      simp only [List.map_drop, hx.hdur,
        Durable.durableRecs, hsegs, flatten_drop, droppedLen]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
    · rw [hhist]
      exact hx.hlen
    · intro g hg2
      rw [hhist]
      exact hx.hck g hg2
    · intro i c hi ht
      rw [hhist] at hi
      exact hx.hckAll i c hi ht
    · intro g hg2
      have hg' : g ∈ x.ckpts := hg2
      have hb := hx.hckBelow g hg'
      show g < (x.gone ++ x.dur.take
          (droppedLen x.w.d.segs (bound - x.w.deleted))).length
        + (x.dur.drop
          (droppedLen x.w.d.segs (bound - x.w.deleted))).length
      rw [List.length_append, List.length_take,
        List.length_drop]
      omega
  | openRung1 =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x .openRung1 = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    have hw2 : wnext x.w .openRung1 = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_openRung1_facts hw2
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
  | openRung2 =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x .openRung2 = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    have hw2 : wnext x.w .openRung2 = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_openRung2_facts hw2
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]
  | republishRung2 =>
    obtain ⟨w', g, hw, hg, rfl⟩ := xnext_facts hs
    have hgeq : g = x := by
      have hgg : ghostOf x .republishRung2 = some x := rfl
      rw [hgg] at hg
      exact (Option.some.inj hg).symm
    rw [hgeq]
    have hw2 : wnext x.w .republishRung2 = some w' := hw
    obtain ⟨hsegs, hpendf, hdelf⟩ := wnext_republish_facts hw2
    refine ⟨?_, ?_, ?_, hx.hlen, hx.hck, hx.hckAll,
      hx.hckBelow⟩
    · show x.gone.length = w'.deleted
      rw [hdelf]
      exact hx.hghost
    · show x.dur.map proj = Durable.durableRecs w'.d
      simp only [hx.hdur, Durable.durableRecs, hsegs]
    · show x.pend.map proj = w'.d.pending
      rw [hx.hpend, hpendf]

/-- The invariant is preserved along any run from an
invariant state. -/
theorem xinv_of_run : ∀ {ls : List XLabel}
    {x₀ x : XState}, XInv x₀
    → xrunFrom x₀ ls = some x → XInv x := by
  intro ls
  induction ls with
  | nil =>
    intro x₀ x hx0 hrun
    simp only [xrunFrom] at hrun
    cases hrun
    exact hx0
  | cons l ls ih =>
    intro x₀ x hx0 hrun
    simp only [xrunFrom] at hrun
    cases hs : xnext x₀ l with
    | none =>
      rw [hs] at hrun
      cases hrun
    | some x₁ =>
      rw [hs] at hrun
      exact ih (xinv_step hx0 hs) hrun

/-- The invariant holds of every state an extended
execution reaches. -/
theorem xinv_of_execution {ls : List XLabel} {x : XState}
    (h : XExecution ls x) : XInv x :=
  xinv_of_run xinv_initial h

/-! ### The discharge

S4.3's analysis theorems are proved under the
lookup-level hypothesis that a checkpoint record's
stored snapshot equals the true tables at its Begin
position. The extended model discharges that hypothesis
for every checkpoint it publishes: the snapshot is
correct against the *global* stream (the durable part
of `hist`), because that is the index space the
record's LSN fields live in. -/

/-- Any EndCheckpoint record sitting in the durable
ghost stream is snapshot-correct against the global
durable stream `gone ++ dur`, and its Begin position
is its global position. -/
theorem snapCorrect_global {x : XState} (hx : XInv x)
    {i : Nat} {c : LogRecord}
    (hc : x.dur[i]? = some c) (ht : c.type = .endCheckpoint) :
    SnapCorrect (x.gone ++ x.dur) c
      ∧ c.beginCheckpointLsn.toNat = x.gone.length + i := by
  have hi : i < x.dur.length := by
    by_cases h : i < x.dur.length
    · exact h
    · exfalso
      have hnone : x.dur[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        omega
      rw [hnone] at hc
      cases hc
  have hget : (hist x)[x.gone.length + i]? = some c := by
    rw [getElem?_hist_dur (by omega),
      List.getElem?_append_right (Nat.le_add_right _ _)]
    have hsub : x.gone.length + i - x.gone.length = i := by
      omega
    rw [hsub]
    exact hc
  have hmem : x.gone.length + i ∈ x.ckpts :=
    hx.hckAll _ c hget ht
  obtain ⟨c', hg', ht', hB', hsnap'⟩ := hx.hck _ hmem
  have hcc : c = c' := by
    rw [hget] at hg'
    exact Option.some.inj hg'
  subst hcc
  refine ⟨?_, hB'⟩
  apply snapCorrect_congr _ hsnap'
  exact take_hist_dur (by rw [hB']; omega)

/-- **The discharge, in the form S4.1's meta model
names checkpoints.** If the selected meta of a state
reached by the extended model names index `idx`, and
the durable record at `idx` is an EndCheckpoint record
`c`, then `c`'s stored snapshot satisfies
snapshot-correctness against the global durable
stream. (The hypotheses `hsel`/`hname` are the naming
interface; the content comes from the invariant.) -/
theorem snapshot_correct_of_named {x : XState} (hx : XInv x)
    {m : Durable.Meta}
    (hsel : Durable.selectedMeta x.w.d = some m)
    {idx : Nat} (hname : m.ckpt = some idx)
    {c : LogRecord} (hc : x.dur[idx]? = some c)
    (ht : c.type = .endCheckpoint) :
    SnapCorrect (x.gone ++ x.dur) c
      ∧ c.beginCheckpointLsn.toNat
        = x.gone.length + idx :=
  snapCorrect_global hx hc ht

/-- The same discharge for a state reached by an
extended execution from the created database. -/
theorem snapshot_correct_of_execution {ls : List XLabel}
    {x : XState} (h : XExecution ls x)
    {m : Durable.Meta}
    (hsel : Durable.selectedMeta x.w.d = some m)
    {idx : Nat} (hname : m.ckpt = some idx)
    {c : LogRecord} (hc : x.dur[idx]? = some c)
    (ht : c.type = .endCheckpoint) :
    SnapCorrect (x.gone ++ x.dur) c
      ∧ c.beginCheckpointLsn.toNat
        = x.gone.length + idx :=
  snapshot_correct_of_named (xinv_of_execution h) hsel
    hname hc ht

/-- **The exact S4.3 hypothesis form.** When nothing
has been truncated away (`deleted = 0`), the global
durable stream IS the retained log `dur`, its indices
are the retained log's own indices, and the stored
snapshot satisfies S4.3's lookup-level hypothesis
verbatim — `SnapCorrect x.dur c` is, by definition,
the pair `hsnapAtt`/`hsnapDpt` of
`Analysis.seeded_scan_att_eq_true` with
`B := c.beginCheckpointLsn.toNat`. -/
theorem snapshot_correct_retained {x : XState} (hx : XInv x)
    (hdel : x.w.deleted = 0)
    {i : Nat} {c : LogRecord}
    (hc : x.dur[i]? = some c) (ht : c.type = .endCheckpoint) :
    SnapCorrect x.dur c
      ∧ c.beginCheckpointLsn.toNat = i := by
  have hgone : x.gone = [] := by
    have h1 : x.gone.length = 0 := by
      rw [hx.hghost, hdel]
    cases h2 : x.gone with
    | nil => rfl
    | cons a t =>
      rw [h2] at h1
      simp at h1
  obtain ⟨h1, h2⟩ := snapCorrect_global hx hc ht
  rw [hgone] at h1 h2
  simp only [List.nil_append] at h1
  simp only [List.length_nil, Nat.zero_add] at h2
  exact ⟨h1, h2⟩

/-- **Corollary (seeded scan, ATT).** Under the same
conditions, if the named checkpoint is the retained
log's last checkpoint, the seeded analysis scan of the
retained log yields the true ATT — S4.3's
`reconstruction_att_eq_true` with its snapshot
hypotheses discharged. (`NoWriteAfterAbort` is
S4.3's own standing hypothesis on the log, not part
of the snapshot discharge.) -/
theorem seeded_scan_att_of_named {x : XState} (hx : XInv x)
    (hdel : x.w.deleted = 0)
    {i : Nat} {c : LogRecord}
    (hc : x.dur[i]? = some c) (ht : c.type = .endCheckpoint)
    (hlast : lastCkpt (tagFrom 0 x.dur) = some (i, c))
    (hWF : NoWriteAfterAbort x.dur)
    {T : JomoDB.TxId} (hT : T ≠ 0) :
    alookup (analyzeFrom (adopt x.dur (snapAttOf c)
        (snapDptOf c)) c.beginCheckpointLsn.toNat
        (x.dur.drop c.beginCheckpointLsn.toNat)).att T
      = alookup (trueTables x.dur).att T := by
  obtain ⟨hsnap, hB⟩ :=
    snapshot_correct_retained hx hdel hc ht
  have hi : i < x.dur.length := by
    by_cases h : i < x.dur.length
    · exact h
    · exfalso
      have hnone : x.dur[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        omega
      rw [hnone] at hc
      cases hc
  exact reconstruction_att_eq_true x.dur hWF hlast
    (by rw [hB]; omega) hsnap.1 hsnap.2 hT

/-- **Corollary (seeded scan, DPT).** -/
theorem seeded_scan_dpt_of_named {x : XState} (hx : XInv x)
    (hdel : x.w.deleted = 0)
    {i : Nat} {c : LogRecord}
    (hc : x.dur[i]? = some c) (ht : c.type = .endCheckpoint)
    (hlast : lastCkpt (tagFrom 0 x.dur) = some (i, c))
    (hWF : NoWriteAfterAbort x.dur)
    (p : JomoDB.PageId) :
    alookup (analyzeFrom (adopt x.dur (snapAttOf c)
        (snapDptOf c)) c.beginCheckpointLsn.toNat
        (x.dur.drop c.beginCheckpointLsn.toNat)).dpt p
      = alookup (trueTables x.dur).dpt p := by
  obtain ⟨hsnap, hB⟩ :=
    snapshot_correct_retained hx hdel hc ht
  have hi : i < x.dur.length := by
    by_cases h : i < x.dur.length
    · exact h
    · exfalso
      have hnone : x.dur[i]? = none := by
        rw [List.getElem?_eq_none_iff]
        omega
      rw [hnone] at hc
      cases hc
  exact reconstruction_dpt_eq_true x.dur hWF hlast
    (by rw [hB]; omega) hsnap.1 hsnap.2 p

end SnapshotModel
