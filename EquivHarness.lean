import Std.Data.HashMap.Basic
import Semantics.Word
import Semantics.Types
import Semantics.State
import Semantics.Instruction
import Semantics.Asm
import Semantics.Step
import Semantics.Env
import Semantics.Refine.Abs
import Semantics.Equiv.Examples
import Semantics.Equiv.Check

/-!
# EquivHarness — arithmetic equivalence corpus (thin interpreter, no MARS)

This replaces the originally-planned "unseal a real MIPS program (CS47) and
find its bug" step: that program needs assembler macros, which
`docs/spec/SPEC-NOTES.md` §9 puts explicitly out of scope, so it can't be
assembled by `Asm.lean` at all. Instead, this harness validates the
semantics against a small corpus we wrote ourselves: for several arithmetic
operations, a "base" program (the Release 6 `mul`/`div`/`mod`, `subu`) and a "variant" program
computing the same function with different bit-shifting/bitwise instructions — the kind of strength-reduction a
compiler or a hand-optimizing assembly programmer would do. Two of the
pairs are *deliberately wrong* (the classic "replace division/mod by a
power of two with a raw shift/mask" bug, which breaks on negative
dividends), so this harness actually has to detect a real divergence, not
just confirm agreement everywhere — the same spirit as the sealed-program
bug hunt, on a corpus we control end to end.

**Why no MARS here, unlike `DiffHarness`:** `DiffHarness` differentially
validates the whole semantics against real MARS 4.5 by spawning a `java`
process per program — the right tool for "is this semantics the same
language as the real simulator?". That's unnecessary (and, per program,
hundreds of times slower) for "do these two *already-validated* programs
compute the same function?": the question is internal to the semantics,
so running both programs directly through our own `step`/`run` — a "thin
interpreter", pure Lean, no subprocess, no JVM, no per-case compilation —
is both sufficient and far faster. `assemble` + `run` IS the full execution
pipeline this project cares about; MARS is only needed as an external
oracle, and there is no external oracle question being asked here.

## Corpus layout (`tests/equiv/`)

Every program takes its input(s) in `$a0` (register 4) and, for the one
two-input pair, also `$a1` (register 5); every program leaves its result in
`$t9` (register 25) and halts cleanly via `syscall 10`.

## Tested here, proved in `Semantics/Equiv/Examples.lean`

Every pair is also a theorem about **all** inputs (`Equiv.EquivSpec.Holds`, or `Refuted` with a
concrete counterexample for the two deliberate bugs), kernel-checked by `lake check`. This harness is
the executable twin: it checks that each `tests/equiv` file is the text the theorem is about (and
that the assembler still produces the same image), then runs both programs with the
`lake exe EquivCheck` engine (`Semantics/Equiv/Check.lean`) on edge values and random inputs, from the
same start states, to the same end and with the same observation as the theorems, and prints the
theorem next to the test result.
-/

/-- One equivalence claim, with its machine-checked proof (`Semantics/Equiv/Examples.lean`): the
spec whose programs are the embedded copies of `basePath`/`variantPath`, and the theorem — `spec.Holds`
(equivalent for every input) when `expectEquivalent`, else `spec.Refuted` (a concrete input where the
outcomes differ). The `proof` field makes this table fail to compile if a theorem is missing or proves
something else. -/
structure EquivCase where
  name : String
  basePath : String
  variantPath : String
  expectEquivalent : Bool
  note : String
  spec : Equiv.EquivSpec
  theorem_ : String
  proof : if expectEquivalent then spec.Holds else spec.Refuted
  /-- The inputs the harness runs, when they differ from the theorem's: a loop that runs up to 2^32
  times is tested on a bounded range of its counter, with a fuel of 20000 steps (every test run must
  finish); the theorem still covers every input of `spec`. -/
  testInputs : Option (List (Equiv.Reg × Equiv.InputType)) := none

open Equiv.Examples in
def corpus : List EquivCase :=
  [ { name := "mul_pow2", basePath := "tests/equiv/mul_pow2_base.asm"
    , variantPath := "tests/equiv/mul_pow2_shift.asm", expectEquivalent := true
    , note := "x*8 via the Release 6 mul vs sll by 3"
    , spec := mulPow2, theorem_ := "Equiv.Examples.mul_pow2_equiv : mulPow2.Holds"
    , proof := mul_pow2_equiv }
  , { name := "mul_const5", basePath := "tests/equiv/mul_const5_base.asm"
    , variantPath := "tests/equiv/mul_const5_shiftadd.asm", expectEquivalent := true
    , note := "x*5 via the Release 6 mul vs (x<<2)+x (addu, non-trapping)"
    , spec := mulConst5, theorem_ := "Equiv.Examples.mul_const5_equiv : mulConst5.Holds"
    , proof := mul_const5_equiv }
  , { name := "div_pow2_buggy", basePath := "tests/equiv/div_pow2_base.asm"
    , variantPath := "tests/equiv/div_pow2_shift_buggy.asm", expectEquivalent := false
    , note := "x/4 via the Release 6 div vs plain sra (WRONG: rounds toward -inf, not zero)"
    , spec := divPow2Buggy, theorem_ := "Equiv.Examples.div_pow2_buggy_refuted : divPow2Buggy.Refuted"
    , proof := div_pow2_buggy_refuted }
  , { name := "div_pow2_correct", basePath := "tests/equiv/div_pow2_base.asm"
    , variantPath := "tests/equiv/div_pow2_shift_correct.asm", expectEquivalent := true
    , note := "x/4 via the Release 6 div vs branching bias-corrected sra"
    , spec := divPow2Correct, theorem_ := "Equiv.Examples.div_pow2_correct_equiv : divPow2Correct.Holds"
    , proof := div_pow2_correct_equiv }
  , { name := "mod_pow2_buggy", basePath := "tests/equiv/mod_pow2_base.asm"
    , variantPath := "tests/equiv/mod_pow2_mask_buggy.asm", expectEquivalent := false
    , note := "x%4 via the Release 6 mod vs plain andi mask (WRONG: always non-negative)"
    , spec := modPow2Buggy, theorem_ := "Equiv.Examples.mod_pow2_buggy_refuted : modPow2Buggy.Refuted"
    , proof := mod_pow2_buggy_refuted }
  , { name := "mod_pow2_correct", basePath := "tests/equiv/mod_pow2_base.asm"
    , variantPath := "tests/equiv/mod_pow2_mask_correct.asm", expectEquivalent := true
    , note := "x%4 via the Release 6 mod vs a0 - (bias-corrected quotient)*4"
    , spec := modPow2Correct, theorem_ := "Equiv.Examples.mod_pow2_correct_equiv : modPow2Correct.Holds"
    , proof := mod_pow2_correct_equiv }
  , { name := "mul_loop", basePath := "tests/equiv/mul_loop.asm"
    , variantPath := "tests/equiv/mul_direct.asm", expectEquivalent := true
    , note := "x*y by repeated addition (a loop) vs the Release 6 mul; tested with $a1 in [0,5]; also proved for all inputs: Equiv.Examples.mul_loop_equiv : mulLoopAll.Holds"
    , spec := mulLoopSmall, theorem_ := "Equiv.Examples.mul_loop_small_equiv : mulLoopSmall.Holds"
    , proof := mul_loop_small_equiv }
  , { name := "abs", basePath := "tests/equiv/abs_branch.asm"
    , variantPath := "tests/equiv/abs_branchless.asm", expectEquivalent := true
    , note := "|x| via a branch vs the branchless sign-mask idiom"
    , spec := absPair, theorem_ := "Equiv.Examples.abs_equiv : absPair.Holds", proof := abs_equiv }
  , { name := "max", basePath := "tests/equiv/max_branch.asm"
    , variantPath := "tests/equiv/max_branchless.asm", expectEquivalent := true
    , note := "signed max via a branch vs the branchless slt/subu/and/xor idiom"
    , spec := maxPair, theorem_ := "Equiv.Examples.max_equiv : maxPair.Holds", proof := max_equiv }
  , { name := "sign", basePath := "tests/equiv/sign_branch.asm"
    , variantPath := "tests/equiv/sign_branchless.asm", expectEquivalent := true
    , note := "sign(x) via branches vs the branchless sra/srl idiom"
    , spec := signPair, theorem_ := "Equiv.Examples.sign_equiv : signPair.Holds", proof := sign_equiv }
  , { name := "sum4", basePath := "tests/equiv/sum4_loop.asm"
    , variantPath := "tests/equiv/sum4_unrolled.asm", expectEquivalent := true
    , note := "sum of a 4-word input array: loop vs unrolled (input memory region)"
    , spec := sum4, theorem_ := "Equiv.Examples.sum4_equiv : sum4.Holds", proof := sum4_equiv }
  , { name := "memcpy4", basePath := "tests/equiv/memcpy4_loop.asm"
    , variantPath := "tests/equiv/memcpy4_unrolled.asm", expectEquivalent := true
    , note := "4-word copy: loop vs unrolled (output memory region)"
    , spec := memcpy4, theorem_ := "Equiv.Examples.memcpy4_equiv : memcpy4.Holds"
    , proof := memcpy4_equiv }
  , { name := "memcpy4_offbyone", basePath := "tests/equiv/memcpy4_loop.asm"
    , variantPath := "tests/equiv/memcpy4_offbyone.asm", expectEquivalent := false
    , note := "4-word copy vs an off-by-one loop that copies 3 words (WRONG)"
    , spec := memcpy4Bug, theorem_ := "Equiv.Examples.memcpy4_offbyone_refuted : memcpy4Bug.Refuted"
    , proof := memcpy4_offbyone_refuted }
  , { name := "load_misaligned", basePath := "tests/equiv/load_aligned.asm"
    , variantPath := "tests/equiv/load_misaligned.asm", expectEquivalent := false
    , note := "aligned load vs misaligned load (Address Error outcome)"
    , spec := loadAlign, theorem_ := "Equiv.Examples.load_misaligned_refuted : loadAlign.Refuted"
    , proof := load_misaligned_refuted }
  , { name := "sub_twos_complement", basePath := "tests/equiv/sub_base.asm"
    , variantPath := "tests/equiv/sub_twos_complement.asm", expectEquivalent := true
    , note := "a0-a1 via subu vs nor+addiu+addu (two's-complement negate-and-add)"
    , spec := subTwos, theorem_ := "Equiv.Examples.sub_twos_complement_equiv : subTwos.Holds"
    , proof := sub_twos_complement_equiv }
  , { name := "strength", basePath := "tests/equiv/strength_index.asm"
    , variantPath := "tests/equiv/strength_pointer.asm", expectEquivalent := true
    , note := "a0 + (i<<2) index loop vs pointer += 4 (a loop on each side; invariants inferred by EquivCheck)"
    , spec := strength, theorem_ := "Equiv.Examples.strength_equiv : strength.Holds"
    , proof := strength_equiv, testInputs := some [(4, .any), (5, .unsigned 0 300)] }
  , { name := "count", basePath := "tests/equiv/count_loop.asm"
    , variantPath := "tests/equiv/count_closed.asm", expectEquivalent := true
    , note := "counting loop (slt) vs closed form a0 + 7*a1, a1 in [0, 2^31-1] (invariant inferred)"
    , spec := countPair, theorem_ := "Equiv.Examples.count_equiv : countPair.Holds"
    , proof := count_equiv, testInputs := some [(4, .any), (5, .signed 0 300)] }
  , { name := "count_any", basePath := "tests/equiv/count_loop.asm"
    , variantPath := "tests/equiv/count_closed.asm", expectEquivalent := false
    , note := "the same pair with a1 any word (WRONG for a1 < 0)"
    , spec := countAny, theorem_ := "Equiv.Examples.count_any_refuted : countAny.Refuted"
    , proof := count_any_refuted, testInputs := some [(4, .any), (5, .signed (-300) 300)] }
  , { name := "shl4", basePath := "tests/equiv/shl4_loop.asm"
    , variantPath := "tests/equiv/shl4_unrolled.asm", expectEquivalent := true
    , note := "doubling loop with a constant trip count vs unrolled"
    , spec := shl4, theorem_ := "Equiv.Examples.shl4_equiv : shl4.Holds", proof := shl4_equiv }
  , { name := "mul_offbyone", basePath := "tests/equiv/mul_loop_offbyone.asm"
    , variantPath := "tests/equiv/mul_direct.asm", expectEquivalent := false
    , note := "repeated-addition loop that runs a1+1 times vs mul (WRONG)"
    , spec := mulOffByOne, theorem_ := "Equiv.Examples.mul_offbyone_refuted : mulOffByOne.Refuted"
    , proof := mul_offbyone_refuted, testInputs := some [(4, .any), (5, .unsigned 0 300)] }
  , { name := "call", basePath := "tests/equiv/call_helper.asm"
    , variantPath := "tests/equiv/call_inlined.asm", expectEquivalent := true
    , note := "a helper called with jal/jr vs inlined"
    , spec := callPair, theorem_ := "Equiv.Examples.call_equiv : callPair.Holds", proof := call_equiv }
  ]

structure CaseResult where
  ok : Bool
  lines : List String

/-- Test one case with the `EquivCheck` engine (edge values and random inputs, the same start states,
end and observation as the theorems), after checking that the files are the embedded programs. -/
def runCase (c : EquivCase) (nRandom : Nat) : IO CaseResult := do
  let mut lines : List String := []
  let mut ok := true
  -- the proved programs are the files (an empty path: the program exists only embedded): same
  -- text, and the assembler gives the same image
  let files := [(c.basePath, c.spec.progA), (c.variantPath, c.spec.progB)].filter (·.1 != "")
  for (path, embedded) in files do
    let src ← IO.FS.readFile path
    if src != embedded.text then
      ok := false; lines := lines ++ [s!"FAIL  {path} differs from the text embedded in Semantics/Equiv/Examples.lean"]
    match Equiv.codeOf src with
    | .ok code =>
      if !(decide (code = embedded.code)) then
        ok := false; lines := lines ++ [s!"FAIL  {path}: the assembler's image differs from the embedded one"]
    | .error e => ok := false; lines := lines ++ [s!"FAIL  {path}: {e}"]
  -- the embedded text assembles to the embedded image
  for embedded in [c.spec.progA, c.spec.progB] do
    match Equiv.codeOf embedded.text with
    | .ok code =>
      if !(decide (code = embedded.code)) then
        ok := false; lines := lines ++ ["FAIL  an embedded program's text no longer assembles to its image"]
    | .error e => ok := false; lines := lines ++ [s!"FAIL  embedded program: {e}"]
  let tspec := match c.testInputs with
    | some ins => { c.spec with inputs := ins, fuel := 20000 }
    | none => c.spec
  if c.testInputs.isSome then
    lines := lines ++ [s!"   tested on a bounded counter range: {tspec.inputs.map fun (r, t) => s!"${r.val}: {t.describe}"}"]
  let r := Equiv.Check.check tspec c.basePath c.variantPath nRandom 0x5EED
  let diffs := r.tested.differences ++ r.statistical.differences
  let n := r.tested.inputs + r.statistical.inputs
  if diffs.isEmpty then
    lines := lines ++ [s!"   tested: no difference in {n} inputs ({r.tested.inputs} edge, {r.statistical.inputs} random)"]
  else
    lines := lines ++ [s!"   tested: {diffs.length} difference(s) in {n} inputs, e.g.:"]
    for d in diffs.take 4 do
      lines := lines ++ [s!"     {Equiv.Check.showInput d.input}: base {d.a.describe}; variant {d.b.describe}"]
  if r.tested.unfinished + r.statistical.unfinished > 0 then
    ok := false; lines := lines ++ ["FAIL  a run did not finish"]
  if diffs.isEmpty != c.expectEquivalent then ok := false
  lines := lines ++ [s!"   proved in Lean (kernel-checked, all inputs): {c.theorem_}"]
  pure { ok, lines }

/-! ## Expected-output programs (`tests/asm/*.asm`)

Programs that MARS cannot run (FCSR, exceptions with a `.ktext` handler,
Release 2 instructions, …) carry their expectation in a comment:

```
# Expected output: "<exact text the program prints>"
# Expected halt: exit | unhandledException <ExcCode> | noInstruction      (optional; default exit)
```

Everything between the first and the last `"` on the `Expected output` line
is the expected text. Each such program is assembled, loaded (`Env.load`) and run hosted
(`Env.runProgram`); the accumulated output and the stop reason must match. A program without an `Expected output` line is not
checked (and is reported as such). -/

/-- The text after `prefix` on the first source line that starts with it. -/
def expectationLine (src pfx : String) : Option String :=
  (src.splitOn "\n").findSome? fun l =>
    if l.startsWith pfx then some ((l.drop pfx.length).toString) else none

/-- The text between the first and the last double quote of `s`. -/
def quoted (s : String) : Option String :=
  match s.splitOn "\"" with
  | _ :: rest@(_ :: _) => some (String.intercalate "\"" rest.dropLast)
  | _ => none

/-- Run one expected-output program; `none` if it has no expectation,
otherwise `some (ok, description)`. -/
def checkAsmProgram (path : String) : IO (Option (Bool × String)) := do
  let src ← IO.FS.readFile path
  match (expectationLine src "# Expected output:").bind quoted with
  | none => pure none
  | some expected =>
    let expectedHalt :=
      ((expectationLine src "# Expected halt:").map (·.trimAscii.toString)).getD "exit"
    match assemble src with
    | .error e => pure (some (false, s!"assemble failed: {repr e}"))
    | .ok prog =>
      let (halt, out) :=
        match runProgram prog 1000000 with
        | .halted .exit h _ => ("exit", h.out)
        | .halted (.unhandledException code _ _) h _ => (s!"unhandledException {code.toNat}", h.out)
        | .halted (.noInstruction _) h _ => ("noInstruction", h.out)
        | .limitReached h _ => ("limitReached", h.out)
      if out == expected && halt == expectedHalt then pure (some (true, s!"output {repr out}, halt {halt}"))
      else pure (some (false,
        s!"expected output {repr expected} halt {expectedHalt}; got output {repr out} halt {halt}"))

/-! ## The manual spec against `step` (`docs/MANUAL-SPEC.md`, "Validate before proving")

On every state of the hosted run of every program in `tests/corpus` and `tests/oracle`, the
independent spec's instruction time `Manual.InstructionTime modelImpl modelOracle decode (abs s)` is
compared with `abs (step s)`, field by field (memory: the bytes the model wrote in this step and the
aligned word around the effective address of a load or store). Every constructor has a transcribed
Operation, so `Manual.InstructionTime` is never `none` (and `Refine.step_eq_manual` proves the
equality on every state of the invariant); a state where it would be `none` is still counted as
skipped, and the count is expected to be 0. Every mismatch is a FAIL. -/

open Manual Refine in
/-- The fields where two architectural states differ, on the given physical addresses. -/
def archDiff (x y : Arch) (addrs : List PAddr) : List String := Id.run do
  let mut d : List String := []
  if x.PC != y.PC then d := d ++ [s!"PC {x.PC} vs {y.PC}"]
  for k in List.finRange 32 do
    if x.GPR k != y.GPR k then d := d ++ [s!"GPR[{k}] {x.GPR k} vs {y.GPR k}"]
    if x.FPR k != y.FPR k then d := d ++ [s!"FPR[{k}] {x.FPR k} vs {y.FPR k}"]
  if x.FCSR != y.FCSR then d := d ++ [s!"FCSR {x.FCSR} vs {y.FCSR}"]
  for p in addrs do
    if x.Mem p != y.Mem p then d := d ++ [s!"Mem[{p}] {x.Mem p} vs {y.Mem p}"]
  if x.LLbit != y.LLbit then d := d ++ ["LLbit"]
  if x.LLAddr != y.LLAddr then d := d ++ ["LLAddr"]
  if x.Status != y.Status then d := d ++ [s!"Status {x.Status} vs {y.Status}"]
  if x.Cause != y.Cause then d := d ++ [s!"Cause {x.Cause} vs {y.Cause}"]
  if x.EPC != y.EPC then d := d ++ [s!"EPC {x.EPC} vs {y.EPC}"]
  if x.BadVAddr != y.BadVAddr then d := d ++ ["BadVAddr"]
  if x.ErrorEPC != y.ErrorEPC then d := d ++ ["ErrorEPC"]
  if x.EBase != y.EBase then d := d ++ ["EBase"]
  if x.ConfigK0 != y.ConfigK0 || x.ConfigK23 != y.ConfigK23 || x.ConfigKU != y.ConfigKU then
    d := d ++ ["Config"]
  if x.Count != y.Count then d := d ++ [s!"Count {x.Count} vs {y.Count}"]
  if x.Compare != y.Compare then d := d ++ ["Compare"]
  if x.CauseTI != y.CauseTI then d := d ++ ["CauseTI"]
  if x.HWREna != y.HWREna then d := d ++ ["HWREna"]
  if x.HW != y.HW then d := d ++ ["HW"]
  if x.LowPower != y.LowPower then d := d ++ ["LowPower"]
  if x.BranchDelay != y.BranchDelay then d := d ++ [s!"BranchDelay {x.BranchDelay} vs {y.BranchDelay}"]
  return d

/-- The physical bytes to compare after the step from `s` to `s'`: the keys the model added, and the
aligned word around the effective address of a pilot load or store at `pc`. -/
def memCheckAddrs (s s' : State) : List PAddr :=
  let added := s'.physMem.keys.filter (fun k => !s.physMem.contains k)
  let ea : List PAddr :=
    match readMemWord s s.pc |>.bind decode with
    | some (.lw b _ o) | some (.sw b _ o)
    -- every other load/store of the memory family
    | some (.lb b _ o) | some (.lbu b _ o) | some (.lh b _ o) | some (.lhu b _ o) | some (.sb b _ o)
    | some (.sh b _ o) =>
      let va := readReg s (regIdx b) + signExt16 o
      let pa := fixedMappingPA (erlSet s) va &&& ~~~3#32
      [pa, pa + 1#32, pa + 2#32, pa + 3#32]
    -- LL/SC: the Release 6 9-bit offset
    | some (.ll b _ o) | some (.sc b _ o) =>
      let va := readReg s (regIdx b) + signExt9 o
      let pa := fixedMappingPA (erlSet s) va &&& ~~~3#32
      [pa, pa + 1#32, pa + 2#32, pa + 3#32]
    -- FPU: the bytes an FP store may write (aligned word, or the doubleword)
    | some (.swc1 b _ o) | some (.sdc1 b _ o) =>
      let va := readReg s (regIdx b) + signExt16 o
      let pa := fixedMappingPA (erlSet s) va &&& ~~~7#32
      (List.range 8).map fun k => pa + BitVec.ofNat 32 k
    | _ => []
  added ++ ea

/-- The mnemonic (constructor name) of the instruction at `pc`, for the skip counts. -/
def ctorAt (s : State) : String :=
  match readMemWord s s.pc |>.bind decode with
  | some i => ((toString (repr i)).splitOn " ").head!.replace "Instruction." ""
  | none => "<undecodable>"

structure ManualStats where
  compared : Nat := 0
  skipped : Nat := 0
  mismatches : Nat := 0
  skippedBy : Std.HashMap String Nat := {}

/-- Run one program hosted and compare the spec with `step` on every state. -/
def manualCheckProgram (path : String) (stats : ManualStats) (fuel : Nat) :
    IO (ManualStats × List String) := do
  let src ← IO.FS.readFile path
  match assemble src with
  | .error _ => pure (stats, [])   -- not assemblable (the other harnesses report that)
  | .ok prog =>
    let services := !(src.splitOn "# oracle: bare").length > 1
    let env : HostEnv := { image := prog, services := services }
    let mut h : Hosted := { machine := load prog }
    let mut st := stats
    let mut msgs : List String := []
    for _ in [0:fuel] do
      let s := h.machine
      match Manual.InstructionTime Manual.modelImpl Manual.modelOracle decode (Refine.abs s) with
      | none =>
        let c := ctorAt s
        st := { st with skipped := st.skipped + 1,
                        skippedBy := st.skippedBy.insert c ((st.skippedBy.getD c 0) + 1) }
      | some a' =>
        let s' := step s
        let d := archDiff a' (Refine.abs s') (memCheckAddrs s s')
        st := { st with compared := st.compared + 1 }
        if !d.isEmpty then
          st := { st with mismatches := st.mismatches + 1 }
          if msgs.length < 5 then
            msgs := msgs ++ [s!"{path}: pc={s.pc} {ctorAt s}: {String.intercalate "; " (d.take 6)}"]
      match hostStep env h with
      | .next h' => h := h'
      | .halt _ => break
    pure (st, msgs)

/-- The manual-spec check over `tests/corpus` and `tests/oracle`; `true` iff no mismatch. -/
def manualCheck : IO Bool := do
  let mut st : ManualStats := {}
  let mut allMsgs : List String := []
  let mut programs := 0
  for dir in ["tests/corpus", "tests/oracle"] do
    let entries ← System.FilePath.readDir dir
    let paths := (entries.map (·.path.toString)).filter (·.endsWith ".asm") |>.qsort (· < ·)
    for path in paths do
      programs := programs + 1
      let (st', msgs) ← manualCheckProgram path st 20000
      st := st'
      allMsgs := allMsgs ++ msgs
  for m in allMsgs do IO.println s!"FAIL  manual: {m}"
  let skips := st.skippedBy.toList.mergeSort (fun a b => a.2 ≥ b.2)
  IO.println s!"manual spec vs step: {programs} programs, {st.compared} states compared, {st.mismatches} mismatches, {st.skipped} skipped (InstructionTime = none; expected 0)"
  IO.println s!"  skipped by instruction: {String.intercalate ", " (skips.map fun (c, n) => s!"{c} {n}")}"
  pure (st.mismatches == 0)

def main : IO UInt32 := do
  let mut allOk := true
  for c in corpus do
    let r ← runCase c 2000
    allOk := allOk && r.ok
    let kind := if c.expectEquivalent then "claimed equivalent" else "claimed DIFFERENT (deliberate bug)"
    IO.println s!"== {c.name} ({kind}) =="
    IO.println s!"   {c.note}"
    if c.basePath != "" then
      IO.println s!"   base={c.basePath}"
      IO.println s!"   variant={c.variantPath}"
    for l in r.lines do IO.println l
    IO.println s!"   verdict: {if r.ok then "PASS" else "FAIL (unexpected!)"}"
  IO.println ""
  -- expected-output programs
  let entries ← System.FilePath.readDir "tests/asm"
  let paths := (entries.map (·.path.toString)).filter (·.endsWith ".asm") |>.qsort (· < ·)
  let mut checked := 0
  for path in paths do
    match ← checkAsmProgram path with
    | none => IO.println s!"SKIP  {path} (no '# Expected output:' line)"
    | some (ok, msg) =>
      checked := checked + 1
      allOk := allOk && ok
      IO.println s!"{if ok then "PASS" else "FAIL"}  {path}: {msg}"
  IO.println s!"expected-output programs checked: {checked} of {paths.size}"
  if checked == 0 then
    IO.println "FAIL  no expected-output program found under tests/asm"
    allOk := false
  IO.println ""
  -- the manual spec against `step`
  let manualOk ← manualCheck
  allOk := allOk && manualOk
  IO.println ""
  if allOk then
    IO.println s!"SUMMARY: all {corpus.length} equivalence cases behaved as claimed"
    pure 0
  else
    IO.println "SUMMARY: at least one case did NOT behave as claimed — see FAIL lines above"
    pure 1
