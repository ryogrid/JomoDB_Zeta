import JomoDB.Page
import JomoDB.LogRecord

namespace JomoDB.Proofs

/-!
Byte-level codec facts: UInt split/join identities, load/store round
trips on `ByteArray`, and the `putU*` builder facts used by the WAL
record codec. Everything is proved from Lean core lemmas only
(no `sorry`, no extra axioms).

Provenance (OD-P6): copied and adapted from the original JomoDB Lean
port, `lean/Proofs/Bytes.lean` in ryogrid/JomoDB (local clone
`~/workspace/JomoDB-clone`, commit 353c84b80278d4dedc29a2b7c8d1f2fd1c13d4e7).
Sections (a) and (b) and the append lemmas of section (d) are
verbatim (the `loadU*`/`storeU*` helpers they reason about are
definitionally identical in this port's `JomoDB.Page`). Sections
(c) and the readback half of (d) are adapted to this port's
ByteArray-native encoder: the original's `pushU*` builders over
`Array UInt8` are this port's `putU*` builders over `ByteArray`
(de-privatised at S1.1), so `push` becomes `put` and the `⟨a⟩`
ByteArray coercions disappear. The original's `pushBytes` and
`pushImage` lemmas have no counterpart here — this port's encoder
appends whole byte arrays with `++` (covered by the append lemmas
below) and has no image-builder helper — and are dropped.
-/

-- ------------------------------------------------------------------
-- Nat helpers (testBit route)
-- ------------------------------------------------------------------

/-- Join a low part `x` (below `2^k`) with a high part `y` shifted by
`k`: the bitwise or is the arithmetic sum. -/
theorem nat_join {k x y : Nat} (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + 2 ^ k * y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.add_comm x (2 ^ k * y), Nat.testBit_two_pow_mul_add _ hx]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp [hi, show ¬ (i ≥ k) by omega]
  · have hx2 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (by
        have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) (show k ≤ i by omega)
        omega)
    simp [hi, hx2, show i ≥ k by omega]

/-- Masking with `2^k - 1` is reduction mod `2^k`. -/
theorem nat_and_mask (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Bool.and_comm]

-- ------------------------------------------------------------------
-- (a) UInt split/join identities
-- ------------------------------------------------------------------

theorem u16_join_toNat (x y : UInt8) :
    (x.toUInt16 ||| (y.toUInt16 <<< 8)).toNat = x.toNat + 256 * y.toNat := by
  have h8 : (8 : UInt16).toNat = 8 := rfl
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have hmod : (y.toNat <<< 8) % 65536 = y.toNat <<< 8 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 8 = 256 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 from rfl, Nat.mul_comm]
    omega
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, h8]
  rw [show (2 ^ 16 : Nat) = 65536 from rfl, hmod]
  have hx : x.toNat < 2 ^ 8 := UInt8.toNat_lt x
  exact nat_join hx

theorem u16_join_lo (x y : UInt8) :
    (x.toUInt16 ||| (y.toUInt16 <<< 8)).toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, u16_join_toNat]
  have hx : x.toNat < 256 := UInt8.toNat_lt x
  omega

theorem u16_join_hi (x y : UInt8) :
    ((x.toUInt16 ||| (y.toUInt16 <<< 8)) >>> 8).toUInt8 = y := by
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, u16_join_toNat]
  have h8 : (8 : UInt16).toNat = 8 := rfl
  rw [h8]
  have hx : x.toNat < 256 := UInt8.toNat_lt x
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have e : (x.toNat + 256 * y.toNat) >>> 8 = (x.toNat + 256 * y.toNat) / 256 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u16_split_join (v : UInt16) :
    (v &&& 0xFF).toUInt8.toUInt16 |||
      (((v >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp
  have h255 : (255 : UInt16).toNat = 255 := rfl
  have h8 : (8 : UInt16).toNat = 8 := rfl
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight, h255, h8]
  rw [show (8 % 16 : Nat) = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
    show (2 ^ 16 : Nat) = 65536 from rfl]
  have hm1 : v.toNat &&& 255 = v.toNat % 256 := nat_and_mask v.toNat 8
  have hm2 : (v.toNat >>> 8) &&& 255 = (v.toNat >>> 8) % 256 :=
    nat_and_mask _ 8
  have hsr : v.toNat >>> 8 = v.toNat / 256 := Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 65536 := UInt16.toNat_lt v
  have hB : (v.toNat / 256) % 256 < 256 := Nat.mod_lt _ (by omega)
  have hmod : (((v.toNat / 256) % 256) <<< 8) % 65536 =
      ((v.toNat / 256) % 256) <<< 8 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 256) % 256) <<< 8 = 256 * ((v.toNat / 256) % 256) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 from rfl, Nat.mul_comm]
    omega
  rw [hmod]
  have hjoin : v.toNat % 256 ||| (((v.toNat / 256) % 256) <<< 8) =
      v.toNat % 256 + 256 * ((v.toNat / 256) % 256) :=
    nat_join (k := 8) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 256
  omega

theorem u32_join_toNat (x y : UInt16) :
    (x.toUInt32 ||| (y.toUInt32 <<< 16)).toNat = x.toNat + 65536 * y.toNat := by
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have hy : y.toNat < 65536 := UInt16.toNat_lt y
  have hmod : (y.toNat <<< 16) % 4294967296 = y.toNat <<< 16 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 16 = 65536 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 16 : Nat) = 65536 from rfl, Nat.mul_comm]
    omega
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32, h16]
  rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, hmod]
  have hx : x.toNat < 2 ^ 16 := UInt16.toNat_lt x
  exact nat_join hx

theorem u32_join_lo (x y : UInt16) :
    (x.toUInt32 ||| (y.toUInt32 <<< 16)).toUInt16 = x := by
  apply UInt16.toNat_inj.mp
  simp only [UInt32.toNat_toUInt16, u32_join_toNat]
  have hx : x.toNat < 65536 := UInt16.toNat_lt x
  omega

theorem u32_join_hi (x y : UInt16) :
    ((x.toUInt32 ||| (y.toUInt32 <<< 16)) >>> 16).toUInt16 = y := by
  apply UInt16.toNat_inj.mp
  simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, u32_join_toNat]
  have h16 : (16 : UInt32).toNat = 16 := rfl
  rw [h16]
  have hx : x.toNat < 65536 := UInt16.toNat_lt x
  have hy : y.toNat < 65536 := UInt16.toNat_lt y
  have e : (x.toNat + 65536 * y.toNat) >>> 16 =
      (x.toNat + 65536 * y.toNat) / 65536 := Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u32_split_join (v : UInt32) :
    (v &&& 0xFFFF).toUInt16.toUInt32 |||
      (((v >>> 16) &&& 0xFFFF).toUInt16.toUInt32 <<< 16) = v := by
  apply UInt32.toNat_inj.mp
  have hm : (65535 : UInt32).toNat = 65535 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32,
    UInt32.toNat_toUInt16, UInt32.toNat_and, UInt32.toNat_shiftRight, hm, h16]
  rw [show (16 % 32 : Nat) = 16 from rfl, show (2 ^ 16 : Nat) = 65536 from rfl,
    show (2 ^ 32 : Nat) = 4294967296 from rfl]
  have hm1 : v.toNat &&& 65535 = v.toNat % 65536 := nat_and_mask v.toNat 16
  have hm2 : (v.toNat >>> 16) &&& 65535 = (v.toNat >>> 16) % 65536 :=
    nat_and_mask _ 16
  have hsr : v.toNat >>> 16 = v.toNat / 65536 := Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 4294967296 := UInt32.toNat_lt v
  have hmod : (((v.toNat / 65536) % 65536) <<< 16) % 4294967296 =
      ((v.toNat / 65536) % 65536) <<< 16 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 65536) % 65536) <<< 16 =
        65536 * ((v.toNat / 65536) % 65536) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 16 : Nat) = 65536 from rfl, Nat.mul_comm]
    have hB : (v.toNat / 65536) % 65536 < 65536 := Nat.mod_lt _ (by omega)
    omega
  rw [hmod]
  have hjoin : v.toNat % 65536 ||| (((v.toNat / 65536) % 65536) <<< 16) =
      v.toNat % 65536 + 65536 * ((v.toNat / 65536) % 65536) :=
    nat_join (k := 16) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 65536 < 65536 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 65536
  omega

theorem u64_join_toNat (x y : UInt32) :
    (x.toUInt64 ||| (y.toUInt64 <<< 32)).toNat =
      x.toNat + 4294967296 * y.toNat := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hy : y.toNat < 4294967296 := UInt32.toNat_lt y
  have hmod : (y.toNat <<< 32) % 18446744073709551616 = y.toNat <<< 32 := by
    apply Nat.mod_eq_of_lt
    have e : y.toNat <<< 32 = 4294967296 * y.toNat := by
      rw [Nat.shiftLeft_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mul_comm]
    omega
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, h32]
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl, hmod]
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  exact nat_join hx

theorem u64_join_lo (x y : UInt32) :
    (x.toUInt64 ||| (y.toUInt64 <<< 32)).toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, u64_join_toNat]
  have hx : x.toNat < 4294967296 := UInt32.toNat_lt x
  omega

theorem u64_join_hi (x y : UInt32) :
    ((x.toUInt64 ||| (y.toUInt64 <<< 32)) >>> 32).toUInt32 = y := by
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, u64_join_toNat]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [h32]
  have hx : x.toNat < 4294967296 := UInt32.toNat_lt x
  have hy : y.toNat < 4294967296 := UInt32.toNat_lt y
  have e : (x.toNat + 4294967296 * y.toNat) >>> 32 =
      (x.toNat + 4294967296 * y.toNat) / 4294967296 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [e]; omega

theorem u64_split_join (v : UInt64) :
    (v &&& 0xFFFFFFFF).toUInt32.toUInt64 |||
      (((v >>> 32) &&& 0xFFFFFFFF).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toNat_inj.mp
  have hm : (4294967295 : UInt64).toNat = 4294967295 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight, hm, h32]
  rw [show (32 % 64 : Nat) = 32 from rfl, show (2 ^ 32 : Nat) = 4294967296 from rfl,
    show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
  have hm1 : v.toNat &&& 4294967295 = v.toNat % 4294967296 :=
    nat_and_mask v.toNat 32
  have hm2 : (v.toNat >>> 32) &&& 4294967295 =
      (v.toNat >>> 32) % 4294967296 := nat_and_mask _ 32
  have hsr : v.toNat >>> 32 = v.toNat / 4294967296 :=
    Nat.shiftRight_eq_div_pow _ _
  rw [hm1, hm2, hsr]
  simp only [Nat.mod_mod]
  have hv : v.toNat < 18446744073709551616 := UInt64.toNat_lt v
  have hmod : (((v.toNat / 4294967296) % 4294967296) <<< 32) %
        18446744073709551616 =
      ((v.toNat / 4294967296) % 4294967296) <<< 32 := by
    apply Nat.mod_eq_of_lt
    have e : ((v.toNat / 4294967296) % 4294967296) <<< 32 =
        4294967296 * ((v.toNat / 4294967296) % 4294967296) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mul_comm]
    have hB : (v.toNat / 4294967296) % 4294967296 < 4294967296 :=
      Nat.mod_lt _ (by omega)
    omega
  rw [hmod]
  have hjoin : v.toNat % 4294967296 |||
        (((v.toNat / 4294967296) % 4294967296) <<< 32) =
      v.toNat % 4294967296 + 4294967296 * ((v.toNat / 4294967296) % 4294967296) :=
    nat_join (k := 32) (Nat.mod_lt _ (by omega))
  rw [hjoin]
  have hdiv : v.toNat / 4294967296 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hd := Nat.div_add_mod v.toNat 4294967296
  omega


-- ------------------------------------------------------------------
-- (b) Load/store round trips on ByteArray
-- ------------------------------------------------------------------

theorem size_storeU16 (img : ByteArray) (off : Nat) (v : UInt16) :
    (storeU16 img off v).size = img.size := by
  simp only [storeU16, ByteArray.size_set!]

theorem size_storeU32 (img : ByteArray) (off : Nat) (v : UInt32) :
    (storeU32 img off v).size = img.size := by
  simp only [storeU32, storeU16, ByteArray.size_set!]

theorem size_storeU64 (img : ByteArray) (off : Nat) (v : UInt64) :
    (storeU64 img off v).size = img.size := by
  simp only [storeU64, storeU32, storeU16, ByteArray.size_set!]

theorem getElem!_storeU16_ne (img : ByteArray) (off : Nat) (v : UInt16)
    (j : Nat) (h1 : j ≠ off) (h2 : j ≠ off + 1) :
    (storeU16 img off v)[j]! = img[j]! := by
  have h1' : off ≠ j := Ne.symm h1
  have h2' : off + 1 ≠ j := Ne.symm h2
  show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
    ((v >>> 8) &&& 0xFF).toUInt8)[j]! = img[j]!
  rw [ByteArray.getElem!_set!_ne _ _ _ _ h2', ByteArray.getElem!_set!_ne _ _ _ _ h1']

theorem getElem!_storeU32_ne (img : ByteArray) (off : Nat) (v : UInt32)
    (j : Nat) (h : j < off ∨ off + 4 ≤ j) :
    (storeU32 img off v)[j]! = img[j]! := by
  have e1 : (storeU32 img off v)[j]! =
      (storeU16 img off (v &&& 0xFFFF).toUInt16)[j]! :=
    getElem!_storeU16_ne (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
      ((v >>> 16) &&& 0xFFFF).toUInt16 j (by omega) (by omega)
  rw [e1]
  exact getElem!_storeU16_ne img off _ j (by omega) (by omega)

theorem getElem!_storeU64_ne (img : ByteArray) (off : Nat) (v : UInt64)
    (j : Nat) (h : j < off ∨ off + 8 ≤ j) :
    (storeU64 img off v)[j]! = img[j]! := by
  have hunfold : storeU64 img off v =
      storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) (off + 4)
        ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := rfl
  rw [hunfold]
  have e1 : (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
        (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32)[j]! =
      (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)[j]! :=
    getElem!_storeU32_ne (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
      (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 j (by omega)
  rw [e1]
  exact getElem!_storeU32_ne img off _ j (by omega)

theorem loadU16_storeU16 (img : ByteArray) (off : Nat) (v : UInt16)
    (h : off + 2 ≤ img.size) : loadU16 (storeU16 img off v) off = v := by
  have h1 : off < img.size := by omega
  have h2 : off + 1 < img.size := by omega
  have hne : off + 1 ≠ off := by omega
  have b0 : (storeU16 img off v)[off]! = (v &&& 0xFF).toUInt8 := by
    show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
      ((v >>> 8) &&& 0xFF).toUInt8)[off]! = (v &&& 0xFF).toUInt8
    rw [ByteArray.getElem!_set!_ne _ _ _ _ hne,
      ByteArray.getElem!_set!_self _ _ _ h1]
  have b1 : (storeU16 img off v)[off + 1]! = ((v >>> 8) &&& 0xFF).toUInt8 := by
    show ((img.set! off (v &&& 0xFF).toUInt8).set! (off + 1)
      ((v >>> 8) &&& 0xFF).toUInt8)[off + 1]! = ((v >>> 8) &&& 0xFF).toUInt8
    exact ByteArray.getElem!_set!_self _ _ _
      (show off + 1 < (img.set! off (v &&& 0xFF).toUInt8).size by
        rw [ByteArray.size_set!]; omega)
  unfold loadU16
  rw [b0, b1]
  exact u16_split_join v

theorem loadU16_storeU16_ne (img : ByteArray) (off off₂ : Nat) (v : UInt16)
    (h : off + 2 ≤ off₂ ∨ off₂ + 2 ≤ off) :
    loadU16 (storeU16 img off₂ v) off = loadU16 img off := by
  have e0 : (storeU16 img off₂ v)[off]! = img[off]! :=
    getElem!_storeU16_ne img off₂ v off (by omega) (by omega)
  have e1 : (storeU16 img off₂ v)[off + 1]! = img[off + 1]! :=
    getElem!_storeU16_ne img off₂ v (off + 1) (by omega) (by omega)
  unfold loadU16
  rw [e0, e1]

theorem loadU16_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 2 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU16 (storeU32 img off₂ v) off = loadU16 img off := by
  have e0 : (storeU32 img off₂ v)[off]! = img[off]! :=
    getElem!_storeU32_ne img off₂ v off (by omega)
  have e1 : (storeU32 img off₂ v)[off + 1]! = img[off + 1]! :=
    getElem!_storeU32_ne img off₂ v (off + 1) (by omega)
  unfold loadU16
  rw [e0, e1]

theorem loadU16_storeU32_lo (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) :
    loadU16 (storeU32 img off v) off = (v &&& 0xFFFF).toUInt16 := by
  have step : loadU16 (storeU32 img off v) off =
      loadU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) off :=
    loadU16_storeU16_ne _ _ _ _ (by omega)
  rw [step]
  exact loadU16_storeU16 _ _ _ (by omega)

theorem loadU16_storeU32_hi (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) :
    loadU16 (storeU32 img off v) (off + 2) = ((v >>> 16) &&& 0xFFFF).toUInt16 := by
  have e : loadU16 (storeU32 img off v) (off + 2) =
      loadU16 (storeU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
        ((v >>> 16) &&& 0xFFFF).toUInt16) (off + 2) := rfl
  have hs1 : (storeU16 img off (v &&& 0xFFFF).toUInt16).size = img.size :=
    size_storeU16 _ _ _
  have hs2 : (storeU16 (storeU16 img off (v &&& 0xFFFF).toUInt16) (off + 2)
      ((v >>> 16) &&& 0xFFFF).toUInt16).size =
      (storeU16 img off (v &&& 0xFFFF).toUInt16).size := size_storeU16 _ _ _
  rw [e]
  exact loadU16_storeU16 _ _ _ (by omega)

theorem loadU32_storeU32 (img : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ img.size) : loadU32 (storeU32 img off v) off = v := by
  have e0 := loadU16_storeU32_lo img off v h
  have e2 := loadU16_storeU32_hi img off v h
  unfold loadU32
  rw [e0, e2]
  exact u32_split_join v

theorem loadU32_storeU32_ne (img : ByteArray) (off off₂ : Nat) (v : UInt32)
    (h : off + 4 ≤ off₂ ∨ off₂ + 4 ≤ off) :
    loadU32 (storeU32 img off₂ v) off = loadU32 img off := by
  have e0 : loadU16 (storeU32 img off₂ v) off = loadU16 img off :=
    loadU16_storeU32_ne img off off₂ v (by omega)
  have e2 : loadU16 (storeU32 img off₂ v) (off + 2) = loadU16 img (off + 2) :=
    loadU16_storeU32_ne img (off + 2) off₂ v (by omega)
  unfold loadU32
  rw [e0, e2]

theorem loadU32_storeU64_lo (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) :
    loadU32 (storeU64 img off v) off = (v &&& 0xFFFFFFFF).toUInt32 := by
  have step : loadU32 (storeU64 img off v) off =
      loadU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) off :=
    loadU32_storeU32_ne _ _ _ _ (by omega)
  rw [step]
  exact loadU32_storeU32 _ _ _ (by omega)

theorem loadU32_storeU64_hi (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) :
    loadU32 (storeU64 img off v) (off + 4) =
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := by
  have e : loadU32 (storeU64 img off v) (off + 4) =
      loadU32 (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32)
        (off + 4) ((v >>> 32) &&& 0xFFFFFFFF).toUInt32) (off + 4) := rfl
  have hs1 : (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32).size = img.size :=
    size_storeU32 _ _ _
  have hs2 : (storeU32 (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32) (off + 4)
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32).size =
      (storeU32 img off (v &&& 0xFFFFFFFF).toUInt32).size := size_storeU32 _ _ _
  rw [e]
  exact loadU32_storeU32 _ _ _ (by omega)

theorem loadU64_storeU64 (img : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ img.size) : loadU64 (storeU64 img off v) off = v := by
  have e0 := loadU32_storeU64_lo img off v h
  have e4 := loadU32_storeU64_hi img off v h
  unfold loadU64
  rw [e0, e4]
  exact u64_split_join v





-- ------------------------------------------------------------------
-- (c) Put-builder facts (ByteArray builders from LogRecord.lean)
-- ------------------------------------------------------------------

theorem putU16_eq (out : ByteArray) (v : UInt16) :
    putU16 out v = (out.push (v &&& 0xFF).toUInt8).push
      ((v >>> 8) &&& 0xFF).toUInt8 :=
  rfl

theorem putU32_eq (out : ByteArray) (v : UInt32) :
    putU32 out v = putU16 (putU16 out (v &&& 0xFFFF).toUInt16)
      ((v >>> 16) &&& 0xFFFF).toUInt16 :=
  rfl

theorem putU64_eq (out : ByteArray) (v : UInt64) :
    putU64 out v = putU32 (putU32 out (v &&& 0xFFFFFFFF).toUInt32)
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 :=
  rfl

theorem size_putU16 (out : ByteArray) (v : UInt16) :
    (putU16 out v).size = out.size + 2 := by
  rw [putU16_eq, ByteArray.size_push, ByteArray.size_push]

theorem size_putU32 (out : ByteArray) (v : UInt32) :
    (putU32 out v).size = out.size + 4 := by
  rw [putU32_eq, size_putU16, size_putU16]

theorem size_putU64 (out : ByteArray) (v : UInt64) :
    (putU64 out v).size = out.size + 8 := by
  rw [putU64_eq, size_putU32, size_putU32]

theorem getElem!_putU16_lt (out : ByteArray) (v : UInt16) (i : Nat)
    (hi : i < out.size) : (putU16 out v)[i]! = out[i]! := by
  rw [putU16_eq,
    ByteArray.getElem!_push_lt _ _ _
      (show i < (out.push (v &&& 0xFF).toUInt8).size by
        rw [ByteArray.size_push]; omega),
    ByteArray.getElem!_push_lt _ _ _ hi]

theorem getElem!_putU32_lt (out : ByteArray) (v : UInt32) (i : Nat)
    (hi : i < out.size) : (putU32 out v)[i]! = out[i]! := by
  rw [putU32_eq,
    getElem!_putU16_lt _ _ _
      (show i < (putU16 out (v &&& 0xFFFF).toUInt16).size by
        rw [size_putU16]; omega),
    getElem!_putU16_lt _ _ _ hi]

theorem getElem!_putU64_lt (out : ByteArray) (v : UInt64) (i : Nat)
    (hi : i < out.size) : (putU64 out v)[i]! = out[i]! := by
  rw [putU64_eq,
    getElem!_putU32_lt _ _ _
      (show i < (putU32 out (v &&& 0xFFFFFFFF).toUInt32).size by
        rw [size_putU32]; omega),
    getElem!_putU32_lt _ _ _ hi]

theorem getElem!_putU16_fst (out : ByteArray) (v : UInt16) :
    (putU16 out v)[out.size]! = (v &&& 0xFF).toUInt8 := by
  rw [putU16_eq,
    ByteArray.getElem!_push_lt _ _ _
      (show out.size < (out.push (v &&& 0xFF).toUInt8).size by
        rw [ByteArray.size_push]; omega),
    ByteArray.getElem!_push_eq]

theorem getElem!_putU16_snd (out : ByteArray) (v : UInt16) :
    (putU16 out v)[out.size + 1]! = ((v >>> 8) &&& 0xFF).toUInt8 := by
  rw [putU16_eq,
    show out.size + 1 = (out.push (v &&& 0xFF).toUInt8).size by
      rw [ByteArray.size_push],
    ByteArray.getElem!_push_eq]

-- ------------------------------------------------------------------
-- (d) ByteArray append bridges and load readback
-- ------------------------------------------------------------------

theorem loadU16_putU16 (out : ByteArray) (v : UInt16) :
    loadU16 (putU16 out v) out.size = v := by
  unfold loadU16
  rw [getElem!_putU16_fst, getElem!_putU16_snd]
  exact u16_split_join v

theorem loadU16_putU32_lo (out : ByteArray) (v : UInt32) :
    loadU16 (putU32 out v) out.size = (v &&& 0xFFFF).toUInt16 := by
  have step : ∀ i, i < out.size + 2 → (putU32 out v)[i]! =
      (putU16 out (v &&& 0xFFFF).toUInt16)[i]! := by
    intro i hi
    rw [putU32_eq]
    exact getElem!_putU16_lt _ _ _ (by rwa [size_putU16])
  have e0 := step out.size (by omega)
  have e1 := step (out.size + 1) (by omega)
  have key := loadU16_putU16 out (v &&& 0xFFFF).toUInt16
  unfold loadU16 at key ⊢
  rw [e0, e1]
  exact key

theorem loadU16_putU32_hi (out : ByteArray) (v : UInt32) :
    loadU16 (putU32 out v) (out.size + 2) =
      ((v >>> 16) &&& 0xFFFF).toUInt16 := by
  have hsz : (putU16 out (v &&& 0xFFFF).toUInt16).size = out.size + 2 :=
    size_putU16 _ _
  rw [← hsz, putU32_eq]
  exact loadU16_putU16 _ _

theorem loadU32_putU32 (out : ByteArray) (v : UInt32) :
    loadU32 (putU32 out v) out.size = v := by
  unfold loadU32
  rw [loadU16_putU32_lo, loadU16_putU32_hi]
  exact u32_split_join v

theorem loadU16_putU64_prefix (out : ByteArray) (v : UInt64) (off : Nat)
    (h : off + 2 ≤ out.size + 4) :
    loadU16 (putU64 out v) off =
      loadU16 (putU32 out (v &&& 0xFFFFFFFF).toUInt32) off := by
  unfold loadU16
  rw [putU64_eq,
    getElem!_putU32_lt _ _ _
      (show off < (putU32 out (v &&& 0xFFFFFFFF).toUInt32).size by
        rw [size_putU32]; omega),
    getElem!_putU32_lt _ _ _
      (show off + 1 < (putU32 out (v &&& 0xFFFFFFFF).toUInt32).size by
        rw [size_putU32]; omega)]

theorem loadU32_putU64_lo (out : ByteArray) (v : UInt64) :
    loadU32 (putU64 out v) out.size = (v &&& 0xFFFFFFFF).toUInt32 := by
  unfold loadU32
  rw [loadU16_putU64_prefix out v out.size (by omega),
    loadU16_putU64_prefix out v (out.size + 2) (by omega)]
  exact loadU32_putU32 _ _

theorem loadU32_putU64_hi (out : ByteArray) (v : UInt64) :
    loadU32 (putU64 out v) (out.size + 4) =
      ((v >>> 32) &&& 0xFFFFFFFF).toUInt32 := by
  have hsz : (putU32 out (v &&& 0xFFFFFFFF).toUInt32).size = out.size + 4 :=
    size_putU32 _ _
  rw [← hsz, putU64_eq]
  exact loadU32_putU32 _ _

theorem loadU64_putU64 (out : ByteArray) (v : UInt64) :
    loadU64 (putU64 out v) out.size = v := by
  unfold loadU64
  rw [loadU32_putU64_lo, loadU32_putU64_hi]
  exact u64_split_join v
theorem getElem!_append_left (b₁ b₂ : ByteArray) (i : Nat) (hi : i < b₁.size) :
    (b₁ ++ b₂)[i]! = b₁[i]! := by
  have hlt : i < (b₁ ++ b₂).size := by
    rw [ByteArray.size_append]; omega
  rw [getElem!_pos (b₁ ++ b₂) i hlt, getElem!_pos b₁ i hi]
  exact ByteArray.getElem_append_left hi

theorem getElem!_append_right (b₁ b₂ : ByteArray) (j : Nat)
    (hj : b₁.size ≤ j) (hj2 : j - b₁.size < b₂.size) :
    (b₁ ++ b₂)[j]! = b₂[j - b₁.size]! := by
  have hlt : j < (b₁ ++ b₂).size := by
    rw [ByteArray.size_append]; omega
  rw [getElem!_pos (b₁ ++ b₂) j hlt, getElem!_pos b₂ (j - b₁.size) hj2,
    ByteArray.getElem_append_right hj]

theorem loadU16_append_left (b₁ b₂ : ByteArray) (off : Nat)
    (h : off + 2 ≤ b₁.size) :
    loadU16 (b₁ ++ b₂) off = loadU16 b₁ off := by
  unfold loadU16
  rw [getElem!_append_left _ _ _ (by omega), getElem!_append_left _ _ _ (by omega)]

theorem loadU16_append_right (b₁ b₂ : ByteArray) (i : Nat)
    (hi : i + 2 ≤ b₂.size) :
    loadU16 (b₁ ++ b₂) (b₁.size + i) = loadU16 b₂ i := by
  unfold loadU16
  rw [getElem!_append_right _ _ _ (by omega) (by omega),
    getElem!_append_right _ _ _ (by omega) (by omega),
    show b₁.size + i + 1 - b₁.size = i + 1 by omega]
  simp only [Nat.add_sub_cancel_left]

theorem loadU32_append_right_gen (b₁ b₂ : ByteArray) (i : Nat)
    (hi : i + 4 ≤ b₂.size) :
    loadU32 (b₁ ++ b₂) (b₁.size + i) = loadU32 b₂ i := by
  unfold loadU32
  rw [show b₁.size + i + 2 = b₁.size + (i + 2) from rfl,
    loadU16_append_right b₁ b₂ i (by omega),
    loadU16_append_right b₁ b₂ (i + 2) (by omega)]

theorem loadU32_append_right (b₁ b₂ : ByteArray) (h : 4 ≤ b₂.size) :
    loadU32 (b₁ ++ b₂) b₁.size = loadU32 b₂ 0 := by
  have e := loadU32_append_right_gen b₁ b₂ 0 h
  simpa using e



end JomoDB.Proofs
