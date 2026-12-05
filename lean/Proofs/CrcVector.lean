import JomoDB.Crc32c
import Proofs.Crc

namespace JomoDB.Proofs

/-!
Provenance (OD-P6): copied verbatim, apart from the imports, from
the original JomoDB Lean port, `lean/Proofs/CrcVector.lean` in
ryogrid/JomoDB (local clone `~/workspace/JomoDB-clone`, commit
353c84b80278d4dedc29a2b7c8d1f2fd1c13d4e7).
-/

/-!
CRC-32C test vector: `crc32c "123456789" = 0xE3069283`.

The whole computation does not kernel-reduce (the table is built by
`Array.map` over `Array.range`, and `Crc32c.updateRange` is a
`forIn` loop), so the proof decomposes it instead:

* the byte string is definitionally the append of its nine
  single-byte arrays, and `Crc32c.update_append` splits the feed
  into nine single-byte updates;
* a single-byte update is one table step (`Crc32c.update_single`,
  from the `List.foldl` characterization of `updateRange`);
* each table entry that occurs is evaluated symbolically: the
  `Array.map`/`Array.range` lookups are rewritten away with the
  `getElem?` lemmas, after which the entry generator (eight
  `crcStep` iterations) kernel-reduces;
* the remaining `UInt32` xor/shift arithmetic on literals closes
  by `rfl`.
-/
/-- One step of `Crc32c.updateRange` over a range of length 1. -/
theorem Crc32c.updateRange_one (c : Crc32c) (d : ByteArray) (off : Nat) :
    c.updateRange d off 1 =
      { state := crc32cTable[((c.state ^^^ d[off]!.toUInt32) &&& 0xFF).toNat]!
          ^^^ (c.state >>> 8) } := by
  rw [Crc32c.updateRange_eq_foldl]
  rfl

/-- Feeding a single byte is one table step. -/
theorem Crc32c.update_single (c : Crc32c) (b : UInt8) :
    c.update ⟨#[b]⟩ =
      { state := crc32cTable[((c.state ^^^ b.toUInt32) &&& 0xFF).toNat]!
          ^^^ (c.state >>> 8) } := by
  rw [Crc32c.update, show (⟨#[b]⟩ : ByteArray).size = 1 from rfl,
    Crc32c.updateRange_one]
  rfl

/-- The standard CRC-32C test vector: the CRC of the nine ASCII
bytes `"123456789"` is `0xE3069283`. -/
theorem crc32c_test_vector :
    crc32c "123456789".toByteArray = 0xE3069283 := by
  have ht206 : crc32cTable[206]! = 1878366691 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht46 : crc32cTable[46]! = 2361733625 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht172 : crc32cTable[172]! = 4010310262 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht121 : crc32cTable[121]! = 153784257 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht36 : crc32cTable[36]! = 3878099393 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht252 : crc32cTable[252]! = 3190661285 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht78 : crc32cTable[78]! = 3976438427 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht45 : crc32cTable[45]! = 2677391885 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have ht92 : crc32cTable[92]! = 476452099 := by
    simp only [JomoDB.crc32cTable, getElem!_def, Array.getElem?_map,
      Array.getElem?_range]
    rfl
  have u1 : Crc32c.fresh.update ⟨#[49]⟩ = { state := 1862952476 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[206]! ^^^ ((0xFFFFFFFF : UInt32) >>> 8) } :
      Crc32c) = { state := 1862952476 }
    rw [ht206]
    rfl
  have u2 : ({ state := 1862952476 } : Crc32c).update ⟨#[50]⟩ =
      { state := 2359966623 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[46]! ^^^ ((1862952476 : UInt32) >>> 8) } :
      Crc32c) = { state := 2359966623 }
    rw [ht46]
    rfl
  have u3 : ({ state := 2359966623 } : Crc32c).update ⟨#[51]⟩ =
      { state := 4018458701 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[172]! ^^^ ((2359966623 : UInt32) >>> 8) } :
      Crc32c) = { state := 4018458701 }
    rw [ht172]
    rfl
  have u4 : ({ state := 4018458701 } : Crc32c).update ⟨#[52]⟩ =
      { state := 163908369 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[121]! ^^^ ((4018458701 : UInt32) >>> 8) } :
      Crc32c) = { state := 163908369 }
    rw [ht121]
    rfl
  have u5 : ({ state := 163908369 } : Crc32c).update ⟨#[53]⟩ =
      { state := 3878608074 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[36]! ^^^ ((163908369 : UInt32) >>> 8) } :
      Crc32c) = { state := 3878608074 }
    rw [ht36]
    rfl
  have u6 : ({ state := 3878608074 } : Crc32c).update ⟨#[54]⟩ =
      { state := 3200945785 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[252]! ^^^ ((3878608074 : UInt32) >>> 8) } :
      Crc32c) = { state := 3200945785 }
    rw [ht252]
    rfl
  have u7 : ({ state := 3200945785 } : Crc32c).update ⟨#[55]⟩ =
      { state := 3988613141 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[78]! ^^^ ((3200945785 : UInt32) >>> 8) } :
      Crc32c) = { state := 3988613141 }
    rw [ht78]
    rfl
  have u8 : ({ state := 3988613141 } : Crc32c).update ⟨#[56]⟩ =
      { state := 2675474277 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[45]! ^^^ ((3988613141 : UInt32) >>> 8) } :
      Crc32c) = { state := 2675474277 }
    rw [ht45]
    rfl
  have u9 : ({ state := 2675474277 } : Crc32c).update ⟨#[57]⟩ =
      { state := 486108540 } := by
    rw [Crc32c.update_single]
    show ({ state := crc32cTable[92]! ^^^ ((2675474277 : UInt32) >>> 8) } :
      Crc32c) = { state := 486108540 }
    rw [ht92]
    rfl
  have hdata : "123456789".toByteArray =
      ⟨#[49]⟩ ++ (⟨#[50]⟩ ++ (⟨#[51]⟩ ++ (⟨#[52]⟩ ++ (⟨#[53]⟩ ++
        (⟨#[54]⟩ ++ (⟨#[55]⟩ ++ (⟨#[56]⟩ ++ ⟨#[57]⟩))))))) := rfl
  rw [hdata]
  show (Crc32c.fresh.update _).value = 0xE3069283
  simp only [Crc32c.update_append]
  rw [u1, u2, u3, u4, u5, u6, u7, u8, u9]
  rfl

end JomoDB.Proofs
