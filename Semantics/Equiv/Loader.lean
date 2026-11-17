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

/-- The program image as a loader `Program`: word `k` at `addr k`. -/
def Code.image (c : Code) : Program :=
  Std.HashMap.ofList ((List.range c.words.length).map fun k => (c.addr k, c.words.getD k 0#32))

/-- The hosted loader can place `c`: it starts at `textBase`, every address is word-aligned, and
distinct words have distinct addresses and distinct physical (`loadAddr`) addresses. -/
def Code.loadable (c : Code) : Bool :=
  c.base == textBase &&
  (List.range c.words.length).all (fun k => (c.addr k).toNat % 4 == 0) &&
  (List.range c.words.length).all fun k => (List.range c.words.length).all fun k' =>
    k == k' || (c.addr k != c.addr k' && loadAddr (c.addr k) != loadAddr (c.addr k'))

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

theorem Code.image_get {c : Code} (hl : c.loadable = true) {k : Nat} (hk : k < c.words.length) :
    c.image.get? (c.addr k) = some c.words[k] := by
  simp only [Code.loadable, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hl
  unfold Code.image
  rw [Std.HashMap.get?_eq_getElem?]
  refine Std.HashMap.getElem?_ofList_of_mem (k := c.addr k) (beq_self_eq_true _) ?_ ?_
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab
    rw [List.mem_range] at ha hb
    have := hl.2 a ha b hb
    rcases this with h | h
    · omega
    · simpa using h.1
  · rw [List.mem_map]
    exact ⟨k, List.mem_range.2 hk, by simp [List.getD_eq_getElem?_getD, hk]⟩

theorem Code.image_key {c : Code} {b v : W32} (h : c.image.get? b = some v) :
    ∃ k, k < c.words.length ∧ b = c.addr k := by
  unfold Code.image at h
  rw [Std.HashMap.get?_eq_getElem?] at h
  by_cases hc : ((List.map Prod.fst ((List.range c.words.length).map fun k =>
      (c.addr k, c.words.getD k 0#32)))).contains b = true
  · simp only [List.map_map, List.contains_iff_mem, List.mem_map, List.mem_range,
      Function.comp_apply] at hc
    obtain ⟨k, hk, he⟩ := hc
    exact ⟨k, hk, he.symm⟩
  · rw [Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using hc)] at h
    cases h

/-- **Loaded states exist**, for every value of the registers: the hosted loader's state with the
registers set. -/
theorem Loaded.exists {c : Code} (hl : c.loadable = true) (x : Reg → W32) :
    Loaded c (setRegs (load c.image) x) ∧ ∀ j, j ≠ 0 → readReg (setRegs (load c.image) x) j = x j := by
  have hl' := hl
  simp only [Code.loadable, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hl'
  obtain ⟨⟨hbase, halign⟩, hdist⟩ := hl'
  obtain ⟨hm, hst, hsb, hpc, hpb⟩ := foldl_writeReg_fields (List.finRange 32) x (load c.image)
  have hsize : (load c.image).regs.size = 32 := by
    show hostedStart.regs.size = 32; decide
  obtain ⟨hsz, hrd⟩ := foldl_writeReg_regs (List.finRange 32) x (load c.image) hsize
  have hst0 : (load c.image).cp0Status = statusCu1Mask := rfl
  refine ⟨⟨⟨fun k hk => ?_, ?_, ?_, hsz, ?_, ?_⟩, ?_, ?_⟩, fun j hj => ?_⟩
  · unfold setRegs
    rw [readMemWord_congr hm hst]
    refine load_readMemWord _ _ _ (Code.image_get hl hk) ?_ ?_
    · intro b v hb
      obtain ⟨k', hk', rfl⟩ := Code.image_key hb
      exact halign k' hk'
    · intro b v hb hne
      obtain ⟨k', hk', rfl⟩ := Code.image_key hb
      rcases hdist k' hk' k hk with h | h
      · subst h; exact absurd rfl hne
      · exact h.2
  · unfold setRegs; rw [hsb]; rfl
  · unfold setRegs interruptsEnabled; rw [hst, hst0]; decide
  · unfold setRegs; rw [hrd 0]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    show readReg hostedStart 0 = 0#32
    decide
  · unfold setRegs; rw [hst, hst0]; decide
  · unfold setRegs; rw [hpc, hbase]; rfl
  · unfold setRegs; rw [hpb]; rfl
  · unfold setRegs; rw [hrd j]; simp [hj, List.mem_finRange]

namespace EquivSpec

/-- The obligation of `refuted_of_ends`: the abstract runs end with different outcomes. -/
def AbsDiffer (spec : EquivSpec) (x RA RB : Reg → W32) : Prop :=
  Ends spec.progA.code (fun eA => Ends spec.progB.code
      (fun eB => eA.observe spec.outputs ≠ eB.observe spec.outputs)
      (start spec.progB.code spec.inputs x RB))
    (start spec.progA.code spec.inputs x RA)

/-- **A concrete counterexample refutes the spec**: if on the register values `x` (inputs and all
other registers) the abstract runs of A and B end with different outcomes, then `Refuted` — witnessed
by the hosted loader's states with the registers set to `x` (the start states `EquivCheck` tests). -/
theorem refuted_of_ends (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true) (hlA : spec.progA.code.loadable = true)
    (hlB : spec.progB.code.loadable = true) (x : Reg → W32) (hx : spec.Admissible x)
    (hin : ∀ p ∈ spec.inputs, p.1 ≠ 0) (h : spec.AbsDiffer x x x) :
    spec.Refuted := by
  obtain ⟨hA, hxA⟩ := Loaded.exists hlA x
  obtain ⟨hB, hxB⟩ := Loaded.exists hlB x
  have hiA : spec.HoldsInput x (setRegs (load spec.progA.code.image) x) :=
    fun p hp => hxA p.1 (hin p hp)
  have hiB : spec.HoldsInput x (setRegs (load spec.progB.code.image) x) :=
    fun p hp => hxB p.1 (hin p hp)
  have hsame : ∀ (s : State), (∀ j, j ≠ 0 → readReg s j = x j) →
      start spec.progA.code spec.inputs x x = start spec.progA.code spec.inputs x (readReg s) ∧
      start spec.progB.code spec.inputs x x = start spec.progB.code spec.inputs x (readReg s) := by
    intro s hs
    have : withInputs spec.inputs x x = withInputs spec.inputs x (readReg s) := by
      funext j
      unfold withInputs
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte, hs j hj]
    simp only [start, this, and_self]
  have hdA : spec.AbsDiffer x (readReg (setRegs (load spec.progA.code.image) x)) x := by
    unfold AbsDiffer; rw [← (hsame _ hxA).1]; exact h
  obtain ⟨tA, eA, hfA, hPA, hobsA⟩ := Ends.sound hvA hdA hA.frame (abs_start hA hiA)
  have hPA' : Ends spec.progB.code (fun eB => eA.observe spec.outputs ≠ eB.observe spec.outputs)
      (start spec.progB.code spec.inputs x (readReg (setRegs (load spec.progB.code.image) x))) := by
    rw [← (hsame _ hxB).2]; exact hPA
  obtain ⟨tB, eB, hfB, hPB, hobsB⟩ := Ends.sound hvB hPA' hB.frame (abs_start hB hiB)
  exact ⟨x, hx, _, _, hA, hB, hiA, hiB, tA, tB, hfA, hfB, by rw [hobsA, hobsB]; exact hPB⟩

end EquivSpec
end Equiv
