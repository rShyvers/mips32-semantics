import Semantics.Specs.Loader
import Semantics.Equiv.Spec

/-!
# Equiv.Loader — loaded states exist; refutations

`Loaded.exists`: for a program that the hosted loader can place (`Code.loadable`, checked by
`decide`) and **any** register values `x`, the state the hosted loader produces (`Env.load` of the
program's image) with the registers set to `x` satisfies `Loaded`. So `Loaded` is not vacuous — and it
is exactly the start state of `MipsRun`/`EquivHarness`/`EquivCheck` (`load`, then `writeReg` of the
inputs).

`refuted_of_ends`: a concrete input on which the abstract runs end with different outcomes refutes
the spec (`Refuted`), using those loaded states as the witnesses.
-/

namespace Equiv

/-- The program's (address, word) pairs. -/
def Code.pairs (c : Code) : List (W32 × W32) :=
  (List.range c.words.length).map fun k => (c.addr k, c.words.getD k 0#32)

/-- A loader image from (address, word) pairs. -/
def imageOf (l : List (W32 × W32)) : Program := Std.HashMap.ofList l

/-- The hosted loader can place words at these addresses: word-aligned, pairwise distinct, and
distinct physical (`loadAddr`) addresses. Checked by `decide`. -/
def loadableAddrs (l : List W32) : Bool :=
  l.all (fun a => a.toNat % 4 == 0) && decide l.Nodup && decide (l.map loadAddr).Nodup

/-- The program alone can be placed. -/
def Code.loadable (c : Code) : Bool := c.base == textBase && loadableAddrs (c.pairs.map Prod.fst)

/-- Set every register but `$zero` to `x`. -/
def setRegs (s : State) (x : Reg → W32) : State :=
  (List.finRange 32).foldl (fun s j => writeReg s j (x j)) s

private theorem foldl_writeReg_fields (l : List Reg) (x : Reg → W32) (s : State) :
    let t := l.foldl (fun s j => writeReg s j (x j)) s
    t.physMem = s.physMem ∧ t.cp0Status = s.cp0Status ∧ t.standby = s.standby ∧ t.pc = s.pc ∧
      t.pendingBranch = s.pendingBranch := by
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (writeReg s j (x j))
    exact ⟨h1.trans (writeReg_proj_mem _ _ _), h2.trans (writeReg_proj_cp0Status _ _ _),
      h3.trans (writeReg_proj_standby _ _ _), h4.trans (writeReg_proj_pc _ _ _),
      h5.trans (writeReg_proj_pendingBranch _ _ _)⟩

private theorem foldl_writeReg_regs (l : List Reg) (x : Reg → W32) (s : State)
    (hs : s.regs.size = 32) :
    (l.foldl (fun s j => writeReg s j (x j)) s).regs.size = 32 ∧
    ∀ j, readReg (l.foldl (fun s j => writeReg s j (x j)) s) j =
      if j ≠ 0 ∧ j ∈ l then x j else readReg s j := by
  induction l generalizing s with
  | nil => simp [hs]
  | cons i l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (writeReg s i (x i)) (writeReg_size s i (x i) hs)
    refine ⟨h1, fun j => ?_⟩
    rw [h2 j, readReg_writeReg_wr s i (x i) hs j]
    unfold wr
    by_cases hj : j = 0
    · subst hj; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      split
      · rename_i h; exact absurd h.2.symm h.1
      · rfl
    · by_cases hji : j = i
      · subst hji; simp [hj]
      · by_cases hl : j ∈ l
        · simp [hj, hl]
        · simp [hj, hl, hji]

theorem imageOf_get {l : List (W32 × W32)} (hnd : (l.map Prod.fst).Nodup) {a w : W32}
    (hmem : (a, w) ∈ l) : (imageOf l).get? a = some w := by
  unfold imageOf
  rw [Std.HashMap.get?_eq_getElem?]
  refine Std.HashMap.getElem?_ofList_of_mem (k := a) (beq_self_eq_true _) ?_ hmem
  rw [List.Nodup, List.pairwise_map] at hnd
  exact hnd.imp fun h => by simpa using h

theorem imageOf_key {l : List (W32 × W32)} {b v : W32} (h : (imageOf l).get? b = some v) :
    b ∈ l.map Prod.fst := by
  unfold imageOf at h
  rw [Std.HashMap.get?_eq_getElem?] at h
  by_cases hc : (l.map Prod.fst).contains b = true
  · simpa using hc
  · rw [Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using hc)] at h
    cases h

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem ha') h.1
    · exact inj_of_nodup_map h.2 ha' hb' hf

private theorem ofNat_0' (p : W32) : p + BitVec.ofNat 32 0 = p := by simp

/-- `loadAddr` of an aligned address plus `k < 4` is `loadAddr` of the address plus `k` (an aligned
word does not cross a segment). -/
theorem loadAddr_add_small (va : W32) (k : Nat) (hal : va.toNat % 4 = 0) (hk : k < 4) :
    loadAddr (va + BitVec.ofNat 32 k) = loadAddr va + BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  have hlt := va.isLt
  have hsum : (va + BitVec.ofNat 32 k).toNat = va.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
    rw [this]; apply Nat.mod_eq_of_lt; omega
  have hk' : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [loadAddr_toNat, hsum, BitVec.toNat_add, loadAddr_toNat, BitVec.toNat_ofNat, hk']
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- **Loaded states exist**, for every value of the registers and every set of data words at
loadable addresses: the hosted loader's state with the program and the data words loaded and the
registers set. It is in Kernel Mode with `ERL = 0`, and each data word's bytes are at its address. -/
theorem Loaded.exists {c : Code} (data : List (W32 × W32)) (hbase : c.base = textBase)
    (hl : loadableAddrs (c.pairs.map Prod.fst ++ data.map Prod.fst) = true) (x : Reg → W32) :
    let s := setRegs (load (imageOf (c.pairs ++ data))) x
    Loaded c s ∧ (∀ j, j ≠ 0 → readReg s j = x j) ∧ kernelMode s = true ∧ erlSet s = false ∧
      ∀ p ∈ data, ∀ k ∈ [0, 1, 2, 3],
        readMemByte s (p.1 + BitVec.ofNat 32 k) = some (byteOfValue profile.bigEndianMem 4 p.2 k) := by
  intro s
  simp only [loadableAddrs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  obtain ⟨⟨halign, hnd⟩, hndl⟩ := hl
  have hmapfst : (c.pairs ++ data).map Prod.fst = c.pairs.map Prod.fst ++ data.map Prod.fst := by
    simp
  have hnd' : ((c.pairs ++ data).map Prod.fst).Nodup := by rw [hmapfst]; exact hnd
  -- facts about the image
  have hal : ∀ b v, (imageOf (c.pairs ++ data)).get? b = some v → b.toNat % 4 = 0 := by
    intro b v hb
    have := imageOf_key hb; rw [hmapfst] at this
    exact halign b this
  have hdisj : ∀ b v, (imageOf (c.pairs ++ data)).get? b = some v → ∀ a ∈ (c.pairs ++ data).map Prod.fst,
      b ≠ a → loadAddr b ≠ loadAddr a := by
    intro b v hb a ha hne heq
    have hbm := imageOf_key hb
    rw [hmapfst] at hbm ha
    exact hne (inj_of_nodup_map hndl hbm ha heq)
  obtain ⟨hm, hst, hsb, hpc, hpb⟩ := foldl_writeReg_fields (List.finRange 32) x
    (load (imageOf (c.pairs ++ data)))
  have hsize : (load (imageOf (c.pairs ++ data))).regs.size = 32 := by
    show hostedStart.regs.size = 32; decide
  obtain ⟨hsz, hrd⟩ := foldl_writeReg_regs (List.finRange 32) x _ hsize
  have hst0 : (load (imageOf (c.pairs ++ data))).cp0Status = statusCu1Mask := rfl
  have hkm : kernelMode s = true := by
    unfold kernelMode; show _ = true; simp only [s, setRegs]; rw [hst, hst0]; decide
  have herl : erlSet s = false := by
    unfold erlSet; simp only [s, setRegs]; rw [hst, hst0]; decide
  -- the bytes of an image word
  have hbytes : ∀ a w, (a, w) ∈ c.pairs ++ data → ∀ k ∈ [0, 1, 2, 3],
      readMemByte s (a + BitVec.ofNat 32 k) = some (byteOfValue profile.bigEndianMem 4 w k) := by
    intro a w hmem k hk
    have hk4 : k < 4 := by simp at hk; omega
    have ha : a ∈ (c.pairs ++ data).map Prod.fst := List.mem_map.2 ⟨_, hmem, rfl⟩
    have hala : a.toNat % 4 = 0 := by rw [hmapfst] at ha; exact halign a ha
    have hw := imageOf_get hnd' hmem
    have hpal : (loadAddr a).toNat % 4 = 0 := by rw [loadAddr_mod4]; exact hala
    let p := imageOf (c.pairs ++ data)
    have hmemL : (a, w) ∈ p.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]; simpa using hw
    have hlL : ∀ y ∈ p.toList, y.1 ≠ a → (loadAddr y.1).toNat % 4 = 0 ∧ loadAddr y.1 ≠ loadAddr a := by
      intro y hy hne
      have hy' : p.get? y.1 = some y.2 := by
        have := (Std.HashMap.mem_toList_iff_getElem?_eq_some (m := p) (k := y.1) (v := y.2)).mp hy
        simpa using this
      exact ⟨by rw [loadAddr_mod4]; exact hal _ _ hy', hdisj _ _ hy' a ha hne⟩
    have key := foldl_loadWord_mem p.toList hostedStart.physMem a w hmemL
      Std.HashMap.distinct_keys_toList hpal hlL k hk4
    have hs0 := get?_loadWord_bytes (∅ : Std.HashMap W32 UInt8) (loadAddr a) w
    have htr : translate s (a + BitVec.ofNat 32 k) = some (loadAddr (a + BitVec.ofNat 32 k)) := by
      unfold _root_.translate accessAllowed
      rw [hkm]; simp only [Bool.true_or, ↓reduceIte]; rw [herl]; rfl
    unfold readMemByte
    rw [htr, loadAddr_add_small a k hala hk4]
    simp only [s, setRegs]; rw [hm]
    unfold load loadImage
    simp only [Std.HashMap.fold_eq_foldl_toList]
    rw [key]
    simp at hk
    rcases hk with h | h | h | h <;> subst h
    · rw [ofNat_0', hs0.1]; rfl
    · rw [show BitVec.ofNat 32 1 = (1#32 : W32) from rfl, hs0.2.1]; rfl
    · rw [show BitVec.ofNat 32 2 = (2#32 : W32) from rfl, hs0.2.2.1]; rfl
    · rw [show BitVec.ofNat 32 3 = (3#32 : W32) from rfl, hs0.2.2.2]; rfl
  refine ⟨⟨⟨fun k hk => ?_, ?_, ?_, hsz, ?_, ?_⟩, ?_, ?_⟩, fun j hj => ?_, hkm, herl,
    fun p hp => hbytes p.1 p.2 (List.mem_append_right _ hp)⟩
  · simp only [s, setRegs]
    rw [readMemWord_congr hm hst]
    refine load_readMemWord _ _ _ (imageOf_get hnd' (List.mem_append_left _ ?_)) hal ?_
    · exact List.mem_map.2 ⟨k, List.mem_range.2 hk, by simp [List.getD_eq_getElem?_getD, hk]⟩
    · intro b v hb hne
      have hcm : c.addr k ∈ c.pairs.map Prod.fst :=
        List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, rfl⟩
      have hcm' : c.addr k ∈ (c.pairs ++ data).map Prod.fst := by
        rw [hmapfst]; exact List.mem_append_left _ hcm
      exact hdisj b v hb _ hcm' hne
  · simp only [s, setRegs]; rw [hsb]; rfl
  · simp only [s, setRegs]; unfold interruptsEnabled; rw [hst, hst0]; decide
  · simp only [s, setRegs]; rw [hrd 0]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    show readReg hostedStart 0 = 0#32
    decide
  · simp only [s, setRegs]; rw [hst, hst0]; decide
  · simp only [s, setRegs]; rw [hpc, hbase]; rfl
  · simp only [s, setRegs]; rw [hpb]; rfl
  · simp only [s, setRegs]; rw [hrd j]; simp [hj, List.mem_finRange]

namespace EquivSpec

/-- The obligation of `refuted_of_ends`: the abstract runs end with different outcomes. -/
def AbsDiffer (spec : EquivSpec) (x RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool) :
    Prop :=
  Ends spec.progA.code (fun eA' => Ends spec.progB.code
      (fun eB' => eA'.observe spec.outputs spec.memOut ≠ eB'.observe spec.outputs spec.memOut)
      (start spec.progB.code spec.inputs x RB MB kB eB))
    (start spec.progA.code spec.inputs x RA MA kA eA)

/-- The data words of the input memory regions for the contents `xm`. -/
def dataOf (spec : EquivSpec) (xm : W32 → W32) : List (W32 × W32) :=
  spec.memWords.map fun p => (p.1, xm p.1)

/-- **A concrete counterexample refutes the spec**: if on the register values `x` (inputs and all
other registers) and the memory contents `xm` the abstract runs of A and B end with different
outcomes (for every memory consistent with `xm`), then `Refuted` — witnessed by the hosted loader's
states with the programs and the input words loaded and the registers set (the start states
`EquivCheck` tests). -/
theorem refuted_of_ends (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true) (hbA : spec.progA.code.base = textBase)
    (hbB : spec.progB.code.base = textBase)
    (hlA : loadableAddrs (spec.progA.code.pairs.map Prod.fst ++ spec.memWords.map Prod.fst) = true)
    (hlB : loadableAddrs (spec.progB.code.pairs.map Prod.fst ++ spec.memWords.map Prod.fst) = true)
    (x : Reg → W32) (xm : W32 → W32) (hx : spec.Admissible x xm)
    (hin : ∀ p ∈ spec.inputs, p.1 ≠ 0)
    (h : ∀ MA MB : W32 → UInt8, spec.MemOK xm MA true false → spec.MemOK xm MB true false →
      spec.AbsDiffer x x x MA MB true false true false) :
    spec.Refuted := by
  have hdm : (spec.dataOf xm).map Prod.fst = spec.memWords.map Prod.fst := by
    simp [dataOf]
  obtain ⟨hA, hxA, hkA, heA, hdA⟩ := Loaded.exists (spec.dataOf xm) hbA (by rw [hdm]; exact hlA) x
  obtain ⟨hB, hxB, hkB, heB, hdB⟩ := Loaded.exists (spec.dataOf xm) hbB (by rw [hdm]; exact hlB) x
  have holds : ∀ (s : State), (∀ j, j ≠ 0 → readReg s j = x j) → kernelMode s = true →
      erlSet s = false →
      (∀ p ∈ spec.dataOf xm, ∀ k ∈ [0, 1, 2, 3],
        readMemByte s (p.1 + BitVec.ofNat 32 k) = some (byteOfValue profile.bigEndianMem 4 p.2 k)) →
      spec.HoldsInput x xm s := by
    intro s hx' hk he hd
    refine ⟨fun p hp => hx' p.1 (hin p hp), fun _ => ⟨hk, he⟩, fun p hp k hk' => ?_⟩
    exact hd (p.1, xm p.1) (List.mem_map.2 ⟨p, hp, rfl⟩) k hk'
  have hiA := holds _ hxA hkA heA hdA
  have hiB := holds _ hxB hkB heB hdB
  have hsame : ∀ (c : Code) (s : State), (∀ j, j ≠ 0 → readReg s j = x j) →
      start c spec.inputs x x = start c spec.inputs x (readReg s) := by
    intro c s hs
    have : withInputs spec.inputs x x = withInputs spec.inputs x (readReg s) := by
      funext j
      unfold withInputs
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte, hs j hj]
    funext M km erl
    simp only [start, this]
  have mA := memOK_of_holdsInput hiA
  have mB := memOK_of_holdsInput hiB
  rw [hkA, heA] at mA
  rw [hkB, heB] at mB
  have hd := h _ _ mA mB
  unfold AbsDiffer at hd
  rw [hsame _ _ hxA, hsame _ _ hxB] at hd
  obtain ⟨tA, eA, hfA, hPA, hobsA⟩ := Ends.sound hvA hd hA.frame
    (by have := abs_start hA hiA.1; rwa [hkA, heA] at this)
  obtain ⟨tB, eB, hfB, hPB, hobsB⟩ := Ends.sound hvB hPA hB.frame
    (by have := abs_start hB hiB.1; rwa [hkB, heB] at this)
  exact ⟨x, xm, hx, _, _, hA, hB, hiA, hiB, tA, tB, hfA, hfB, by rw [hobsA, hobsB]; exact hPB⟩

end EquivSpec
end Equiv
