import Std.Data.HashMap.Lemmas
import Semantics.Specs.Lemmas

/-!
# Equiv.Mem — the abstract memory of the symbolic executor

Physical memory as a function `M : PAddr → UInt8` (a byte never written reads 0, as `State.physMem`
through `getD 0`), and the translation as the two bits it depends on, Kernel Mode `km` and
`Status.ERL` `erl` (the Fixed Mapping MMU, `State.lean`, `translate`). The abstract reads and writes
are the model's `readMem*`/`writeMem*` with the `HashMap` replaced by `M`; `MemRel` relates the two
and the lemmas below prove that the model's functions compute the abstract ones.
-/

namespace Equiv

/-- `translate`, as a function of Kernel Mode and `Status.ERL`. -/
def aTrans (km erl : Bool) (va : W32) : Option W32 :=
  if km || isUseg va then some (fixedMappingPA erl va) else none

/-- The physical address of a byte / an aligned halfword / an aligned word access. -/
def aBytePA (km erl : Bool) (va : W32) : Option W32 := aTrans km erl va
def aHalfPA (km erl : Bool) (va : W32) : Option W32 :=
  if va.toNat % 2 ≠ 0 then none else aTrans km erl va
def aWordPA (km erl : Bool) (va : W32) : Option W32 :=
  if va.toNat % 4 ≠ 0 then none else aTrans km erl va

def aReadByte (M : W32 → UInt8) (km erl : Bool) (va : W32) : Option UInt8 :=
  (aBytePA km erl va).map M
def aReadHalf (M : W32 → UInt8) (km erl : Bool) (va : W32) : Option W32 :=
  (aHalfPA km erl va).map fun pa => join2 profile.bigEndianMem (M pa) (M (pa + 1#32))
def aReadWord (M : W32 → UInt8) (km erl : Bool) (va : W32) : Option W32 :=
  (aWordPA km erl va).map fun pa =>
    join4 profile.bigEndianMem (M pa) (M (pa + 1#32)) (M (pa + 2#32)) (M (pa + 3#32))

/-- One byte written at `pa`. -/
def aPut (M : W32 → UInt8) (pa : W32) (b : UInt8) : W32 → UInt8 :=
  fun q => if pa = q then b else M q
def aWriteByte (M : W32 → UInt8) (pa : W32) (b : UInt8) : W32 → UInt8 := aPut M pa b
def aWriteHalf (M : W32 → UInt8) (pa : W32) (v : W32) : W32 → UInt8 :=
  aPut (aPut M pa (byteOfValue profile.bigEndianMem 2 v 0)) (pa + 1#32) (byteOfValue profile.bigEndianMem 2 v 1)
def aWriteWord (M : W32 → UInt8) (pa : W32) (v : W32) : W32 → UInt8 :=
  aPut (aPut (aPut (aPut M pa (byteOfValue profile.bigEndianMem 4 v 0)) (pa + 1#32)
    (byteOfValue profile.bigEndianMem 4 v 1)) (pa + 2#32) (byteOfValue profile.bigEndianMem 4 v 2))
    (pa + 3#32) (byteOfValue profile.bigEndianMem 4 v 3)

/-- `M`, `km`, `erl` describe the memory and the translation of `s`. -/
structure MemRel (s : State) (M : W32 → UInt8) (km erl : Bool) : Prop where
  mem : ∀ pa, (s.physMem.get? pa).getD 0 = M pa
  km : kernelMode s = km
  erl : erlSet s = erl

theorem MemRel.mem' {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (pa : W32) : (s.physMem[pa]?).getD 0 = M pa := by
  have := h.mem pa; simpa using this

theorem MemRel.trans {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va : W32) : translate s va = aTrans km erl va := by
  unfold _root_.translate accessAllowed aTrans; rw [h.km, h.erl]

theorem MemRel.of_eq {s t : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (hm : t.physMem = s.physMem) (hs : t.cp0Status = s.cp0Status) : MemRel t M km erl where
  mem pa := by rw [hm]; exact h.mem pa
  km := by unfold kernelMode; rw [hs]; exact h.km
  erl := by unfold erlSet; rw [hs]; exact h.erl

theorem MemRel.readByte {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va : W32) : readMemByte s va = aReadByte M km erl va := by
  unfold readMemByte aReadByte aBytePA
  rw [h.trans]
  cases aTrans km erl va <;> simp [h.mem']

theorem MemRel.readHalf {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va : W32) : readMemHalf s va = aReadHalf M km erl va := by
  unfold readMemHalf aReadHalf aHalfPA
  split
  · rfl
  · rw [h.trans]; cases aTrans km erl va <;> simp [h.mem']

theorem MemRel.readWord {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va : W32) : readMemWord s va = aReadWord M km erl va := by
  unfold readMemWord aReadWord aWordPA
  split
  · rfl
  · rw [h.trans]; cases aTrans km erl va <;> simp [h.mem']

theorem MemRel.writeByte {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va : W32) (b : UInt8) :
    writeMemByte s va b = (aBytePA km erl va).map fun pa => { s with physMem := s.physMem.insert pa b } := by
  unfold writeMemByte aBytePA; rw [h.trans]; cases aTrans km erl va <;> rfl

/-- The bytes `writeMemHalf` / `writeMemWord` insert. -/
def ins2 (m : Std.HashMap W32 UInt8) (pa v : W32) : Std.HashMap W32 UInt8 :=
  (m.insert pa (byteOfValue profile.bigEndianMem 2 v 0)).insert (pa + 1#32)
    (byteOfValue profile.bigEndianMem 2 v 1)
def ins4 (m : Std.HashMap W32 UInt8) (pa v : W32) : Std.HashMap W32 UInt8 :=
  (((m.insert pa (byteOfValue profile.bigEndianMem 4 v 0)).insert (pa + 1#32)
    (byteOfValue profile.bigEndianMem 4 v 1)).insert (pa + 2#32)
    (byteOfValue profile.bigEndianMem 4 v 2)).insert (pa + 3#32) (byteOfValue profile.bigEndianMem 4 v 3)

theorem MemRel.writeHalf {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va v : W32) :
    writeMemHalf s va v = (aHalfPA km erl va).map fun pa =>
      { s with physMem := ins2 s.physMem pa v } := by
  unfold writeMemHalf aHalfPA; split
  · rfl
  · rw [h.trans]; cases aTrans km erl va <;> rfl

theorem MemRel.writeWord {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (va v : W32) :
    writeMemWord s va v = (aWordPA km erl va).map fun pa =>
      { s with physMem := ins4 s.physMem pa v } := by
  unfold writeMemWord aWordPA; split
  · rfl
  · rw [h.trans]; cases aTrans km erl va <;> rfl

theorem getD_insert (m : Std.HashMap W32 UInt8) (pa q : W32) (b : UInt8) :
    ((m.insert pa b).get? q).getD 0 = if pa = q then b else (m.get? q).getD 0 := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]
  split <;> simp

/-- The memory relation after a store of the bytes the model inserts. -/
theorem MemRel.put {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (pa : W32) (b : UInt8) :
    MemRel { s with physMem := s.physMem.insert pa b } (aPut M pa b) km erl where
  mem q := by
    show ((s.physMem.insert pa b).get? q).getD 0 = aPut M pa b q
    rw [getD_insert]; unfold aPut; rw [h.mem q]
  km := h.km
  erl := h.erl

theorem MemRel.put2 {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (pa v : W32) : MemRel { s with physMem := ins2 s.physMem pa v } (aWriteHalf M pa v) km erl :=
  (h.put pa _).put (pa + 1#32) _

theorem MemRel.put4 {s : State} {M : W32 → UInt8} {km erl : Bool} (h : MemRel s M km erl)
    (pa v : W32) : MemRel { s with physMem := ins4 s.physMem pa v } (aWriteWord M pa v) km erl :=
  (((h.put pa _).put (pa + 1#32) _).put (pa + 2#32) _).put (pa + 3#32) _

end Equiv
