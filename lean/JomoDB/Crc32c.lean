/-
CRC-32C (Castagnoli) — port of `src/common/crc32c.hpp`.

Reflected polynomial 0x82F63B78, table-driven, the table generated
by the same algorithm as the C++ `constexpr` builder. Results are
byte-identical to the C++: test vector CRC-32C of "123456789" is
0xE3069283.
-/

namespace JomoDB

private def crcStep (c : UInt32) : UInt32 :=
  if c &&& 1 != 0 then (0x82F63B78 : UInt32) ^^^ (c >>> 1) else c >>> 1

private def buildEntry (i : Nat) : UInt32 :=
  let rec loop : UInt32 → Nat → UInt32
    | c, 0 => c
    | c, k + 1 => loop (crcStep c) k
  loop i.toUInt32 8

/-- The 256-entry CRC-32C table (C++ `kCrc32cTable`). -/
def crc32cTable : Array UInt32 := (Array.range 256).map buildEntry

/-- Incremental CRC-32C state (C++ class `Crc32c`): feed byte ranges
in order, read the finalized value. Used by the page checksum, which
covers the page in three spans (the checksum field itself
contributes four zero bytes). -/
structure Crc32c where
  state : UInt32 := 0xFFFFFFFF

namespace Crc32c

/-- A fresh CRC state (initial value 0xFFFFFFFF). -/
def fresh : Crc32c := {}

/-- Feed `data[off, off + len)` into the running CRC. -/
def updateRange (crc : Crc32c) (data : ByteArray) (off len : Nat) :
    Crc32c := Id.run do
  let mut st := crc.state
  for i in [0:len] do
    let b := data[off + i]!
    let idx := ((st ^^^ b.toUInt32) &&& 0xFF).toNat
    st := crc32cTable[idx]! ^^^ (st >>> 8)
  return { state := st }

/-- Feed a whole byte array into the running CRC. -/
def update (crc : Crc32c) (data : ByteArray) : Crc32c :=
  crc.updateRange data 0 data.size

/-- The finalized CRC value. -/
def value (crc : Crc32c) : UInt32 := crc.state ^^^ 0xFFFFFFFF

end Crc32c

/-- One-shot CRC-32C of a byte array (C++ `crc32c(span)`). -/
def crc32c (data : ByteArray) : UInt32 := Crc32c.fresh.update data |>.value

end JomoDB
