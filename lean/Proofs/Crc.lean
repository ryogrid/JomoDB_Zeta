import JomoDB.Crc32c
import Proofs.Bytes

namespace JomoDB.Proofs

/-!
Provenance (OD-P6): copied verbatim, apart from the imports, from
the original JomoDB Lean port, `lean/Proofs/Crc.lean` in
ryogrid/JomoDB (local clone `~/workspace/JomoDB-clone`, commit
353c84b80278d4dedc29a2b7c8d1f2fd1c13d4e7). This port's
`JomoDB.Crc32c` is identical to the original's except for a header
comment, so no proof changes were needed.
-/

/-!
CRC-32C facts: `Crc32c.updateRange` depends only on the bytes it
reads, and feeding a concatenation equals feeding the parts in
sequence. Proved by unfolding the range loop into a `List.foldl`
over `List.range` and inducting on the range. The numeric test
vector lives in `Proofs/CrcVector.lean` (proved symbolically:
`crc32c` does not kernel-reduce as a whole, but its table lookups
do after rewriting through the table's definition).
-/
/-- Loop characterization of `Crc32c.updateRange`: the state after
the loop is a `List.foldl` over `List.range len`. -/
theorem Crc32c.updateRange_eq_foldl (c : Crc32c) (d : ByteArray)
    (off len : Nat) :
    c.updateRange d off len =
      { state := List.foldl (fun st i => crc32cTable[((st ^^^ d[off + i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (st >>> 8)) c.state (List.range len) } := by
  unfold Crc32c.updateRange
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  have hr : List.range' 0 [:len].size = List.range len := by
    rw [List.range'_eq_map_range]
    simp
  rw [hr]
  rfl

/-- Two step functions that agree on every index below `n` give the
same fold over `List.range n`. -/
theorem foldl_range_congr {f g : UInt32 → Nat → UInt32} (s : UInt32) :
    ∀ n, (∀ i, i < n → ∀ st, f st i = g st i) →
      List.foldl f s (List.range n) = List.foldl g s (List.range n) := by
  intro n
  induction n generalizing s with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [List.range_succ, List.foldl_append, List.foldl_append,
      ih _ (fun i hi st => h i (by omega) st),
      List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil,
      h k (by omega)]

/-- A fold over a mapped range equals the fold over the plain range
when the step functions agree index-wise. -/
theorem foldl_range_map_add {f g : UInt32 → Nat → UInt32} (m : Nat)
    (h : ∀ st j, f st (m + j) = g st j) :
    ∀ (s : UInt32) (n : Nat),
      List.foldl f s ((List.range n).map (m + ·)) =
        List.foldl g s (List.range n) := by
  intro s n
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_append, ih,
      List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil,
      h]

theorem Crc32c.updateRange_congr_offsets (c : Crc32c) (d₁ d₂ : ByteArray)
    (off₁ off₂ len : Nat)
    (h : ∀ i, i < len → d₁[off₁ + i]! = d₂[off₂ + i]!) :
    c.updateRange d₁ off₁ len = c.updateRange d₂ off₂ len := by
  rw [Crc32c.updateRange_eq_foldl, Crc32c.updateRange_eq_foldl]
  congr 1
  apply foldl_range_congr
  intro i hi st
  rw [h i hi]

theorem Crc32c.updateRange_congr (c : Crc32c) (d₁ d₂ : ByteArray)
    (off len : Nat) (h : ∀ i, i < len → d₁[off + i]! = d₂[off + i]!) :
    c.updateRange d₁ off len = c.updateRange d₂ off len :=
  Crc32c.updateRange_congr_offsets c d₁ d₂ off off len h

theorem Crc32c.updateRange_zero (c : Crc32c) (d : ByteArray) (off : Nat) :
    c.updateRange d off 0 = c := by
  rw [Crc32c.updateRange_eq_foldl]
  rfl

theorem Crc32c.updateRange_split (c : Crc32c) (d : ByteArray)
    (off m n : Nat) :
    c.updateRange d off (m + n) =
      (c.updateRange d off m).updateRange d (off + m) n := by
  rw [Crc32c.updateRange_eq_foldl, Crc32c.updateRange_eq_foldl,
    Crc32c.updateRange_eq_foldl, List.range_add, List.foldl_append]
  congr 1
  exact foldl_range_map_add m (fun st j => by
    rw [show off + (m + j) = off + m + j by omega]) _ _

theorem Crc32c.update_append (c : Crc32c) (a b : ByteArray) :
    c.update (a ++ b) = (c.update a).update b := by
  have h2 : ∀ i, i < b.size → (a ++ b)[0 + a.size + i]! = b[0 + i]! := by
    intro i hi
    have e := getElem!_append_right a b (a.size + i) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    rwa [show (0 : Nat) + a.size + i = a.size + i by omega,
      show (0 : Nat) + i = i by omega]
  unfold Crc32c.update
  rw [ByteArray.size_append, Crc32c.updateRange_split,
    Crc32c.updateRange_congr_offsets c (a ++ b) a 0 0 a.size
      (fun i hi => by
        rw [show (0 : Nat) + i = i by omega]
        exact getElem!_append_left a b i hi),
    Crc32c.updateRange_congr_offsets (Crc32c.updateRange c a 0 a.size)
      (a ++ b) b (0 + a.size) 0 b.size h2]

theorem crc32c_append (a b : ByteArray) :
    (Crc32c.fresh.update (a ++ b)).value =
      ((Crc32c.fresh.update a).update b).value := by
  rw [Crc32c.update_append]

end JomoDB.Proofs
