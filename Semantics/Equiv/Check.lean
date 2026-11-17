import Lean.Data.Json
import Semantics.Env
import Semantics.Equiv.Source
import Semantics.Equiv.Loader

/-!
# Equiv.Check — the executable side: test two programs, report, emit a proof file

The engine of `lake exe EquivCheck` and of `EquivHarness`. It runs both programs with the model's
own `step` from the **same start states the theorems quantify over** (the hosted loader's state with
the program and the input memory words loaded and the registers set, which `Loaded.exists` proves
`Loaded`) to the **same end** (`Finishes`: the exit, or the first step
that takes an exception) and compares the **same observation** (`observe`). It never decides
anything by itself about all inputs: the levels of the report are kept apart.

* **Tested**: edge values of each declared input type (and their combinations).
* **Statistical**: random inputs drawn from the declared input types (xorshift64 with a seed),
  with the other registers random too.
* **Rule coverage**: which instructions (constructors) each program executed in those runs, and which
  instructions of the program never ran.
* **Proved**: the Lean theorem the tool writes (`equiv_prove`, or `equiv_refute` with the first
  difference found) and, when asked, the result of checking it with `lake env lean`.
-/

namespace Equiv.Check

open Lean

/-! ## Running one program -/

/-- The result of one concrete run. -/
inductive RunResult where
  | finished (o : Outcome) (steps : Nat)
  | didNotFinish (fuel : Nat)
  deriving Repr, BEq

/-- The observed outcome (`none`: the run did not finish within the fuel). Step counts are not
observed. -/
def RunResult.outcome? : RunResult → Option Outcome
  | .finished o _ => some o
  | .didNotFinish _ => none

def RunResult.describe : RunResult → String
  | .finished (.exit vs ms) n =>
    s!"exit after {n} steps, outputs {vs.map (fun v => s!"0x{(v.toHex)}")}" ++
      (if ms.isEmpty then "" else
        s!", memory {ms.map fun (b : Option UInt8) => match b with | some b => s!"{b.toNat}" | none => "AdEL"}")
  | .finished (.exception c) n => s!"exception ExcCode {c.toNat} after {n} steps"
  | .didNotFinish f => s!"did not finish within {f} steps"

/-- The constructor name of an instruction. -/
def ctorName (i : Instruction) : String :=
  ((toString (repr i)).splitOn " ").head!.replace "Instruction." ""

/-- Step from `s` until `pc` reaches the exit (first time) or a step takes an exception
(`Finishes`), collecting the constructors executed. -/
def runToEnd (c : Code) (outs : List Reg) (memOut : List (W32 × Nat)) :
    Nat → Nat → State → List String → RunResult × List String
  | 0, n, _, cov => (.didNotFinish n, cov)
  | fuel + 1, n, s, cov =>
    if s.pc = c.exit then (.finished (observe outs memOut s) n, cov)
    else
      let cov := match readMemWord s s.pc |>.bind decode with
        | some i => let k := ctorName i; if cov.contains k then cov else k :: cov
        | none => cov
      let s' := step s
      if s'.cp0Status &&& statusExlMask ≠ 0#32 then (.finished (observe outs memOut s') (n + 1), cov)
      else runToEnd c outs memOut fuel (n + 1) s' cov

/-- The start state for the input `x`, `xm`: the hosted loader's state of `c` with the input memory
words loaded and every register but `$zero` set from `x` (`Loaded.exists`). -/
def startState (spec : EquivSpec) (c : Code) (x : Reg → W32) (xm : W32 → W32) : State :=
  setRegs (load (imageOf (c.pairs ++ spec.dataOf xm))) x

/-! ## Inputs -/

/-- A register assignment from a list (0 elsewhere unless `others` is given). -/
def assign (vals : List (Reg × W32)) (others : Reg → W32 := fun _ => 0#32) : Reg → W32 :=
  fun j => (vals.lookup j).getD (others j)

def ofInt (i : Int) : W32 := BitVec.ofInt 32 i

/-- Edge values of an input type. -/
def _root_.Equiv.InputType.edges : InputType → List W32
  | .any => ([0, 1, 2, 3, 4, 5, 7, 8, 100, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 2147483646, 2147483647,
      -1, -2, -3, -4, -5, -7, -8, -100, -2147483647, -2147483648] : List Int).map ofInt
  | .signed lo hi => (([lo, lo + 1, lo + 2, hi - 2, hi - 1, hi, 0, 1, -1, (lo + hi) / 2] : List Int).filter
      (fun v => lo ≤ v ∧ v ≤ hi)).eraseDups.map ofInt
  | .unsigned lo hi => (([lo, lo + 1, lo + 2, hi - 2, hi - 1, hi, (lo + hi) / 2] : List Nat).filter
      (fun v => lo ≤ v ∧ v ≤ hi)).eraseDups.map (BitVec.ofNat 32)
  | .nonzero => ([1, 2, 3, 4, 7, 8, 2147483647, -1, -2, -3, -4, -2147483648] : List Int).map ofInt

/-- Cartesian product of the edge values of the inputs, at most `cap` combinations. -/
def edgeInputs (ins : List (Reg × InputType)) (cap : Nat) : List (List (Reg × W32)) :=
  (ins.foldr (fun (r, ty) acc =>
    (ty.edges.flatMap fun v => acc.map fun rest => (r, v) :: rest).take cap) [[]])

/-- xorshift64. -/
def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- A random value of an input type, and the next seed. -/
def _root_.Equiv.InputType.random (ty : InputType) (seed : UInt64) : W32 × UInt64 :=
  let s := xorshift seed
  let r := s.toNat
  match ty with
  | .any => (BitVec.ofNat 32 r, s)
  | .signed lo hi => (ofInt (lo + Int.ofNat (r % (hi - lo + 1).toNat)), s)
  | .unsigned lo hi => (BitVec.ofNat 32 (lo + r % (hi - lo + 1)), s)
  | .nonzero => (BitVec.ofNat 32 (r % 4294967295 + 1), s)

/-! ## The report -/

/-- One difference: the input and both results. -/
structure Difference where
  input : List (Reg × W32)
  /-- the input memory words (address, value) -/
  mem : List (W32 × W32)
  /-- the values of the other registers in that run (non-zero ones only) -/
  others : List (Reg × W32)
  a : RunResult
  b : RunResult

structure Level where
  name : String
  scope : String
  inputs : Nat
  differences : List Difference
  /-- inputs on which a run did not finish within the fuel (not compared; kept visible) -/
  unfinished : Nat

structure Report where
  nameA : String
  nameB : String
  spec : EquivSpec
  tested : Level
  statistical : Level
  coverageA : List String
  coverageB : List String
  programA : List String
  programB : List String
  proved : String
  theorem_ : String
  axioms : String
  /-- the goals the proof attempt left open (pretty-printed by Lean), if any -/
  openGoals : List String := []

def showInput (l : List (Reg × W32)) : String :=
  ", ".intercalate (l.map fun (r, v) => s!"${r.val}=0x{v.toHex} ({v.toInt})")

def _root_.Equiv.InputType.describe : InputType → String
  | .any => "any 32-bit word"
  | .signed lo hi => s!"signed [{lo}, {hi}]"
  | .unsigned lo hi => s!"unsigned [{lo}, {hi}]"
  | .nonzero => "any non-zero word"

/-- Run both programs on the inputs; collect differences and coverage. -/
def runLevel (spec : EquivSpec) (name scope : String)
    (inputs : List (List (Reg × W32) × List (W32 × W32)))
    (others : List (Reg → W32)) (covA covB : List String) : Level × List String × List String :=
  Id.run do
    let mut diffs : List Difference := []
    let mut unfinished := 0
    let mut cA := covA
    let mut cB := covB
    let mut k := 0
    for (inp, mem) in inputs do
      let oth := others.getD k (fun _ => 0#32)
      k := k + 1
      let x := assign inp oth
      let xm := memOf mem
      let (ra, ca) := runToEnd spec.progA.code spec.outputs spec.memOut spec.fuel 0
        (startState spec spec.progA.code x xm) cA
      let (rb, cb) := runToEnd spec.progB.code spec.outputs spec.memOut spec.fuel 0
        (startState spec spec.progB.code x xm) cB
      cA := ca
      cB := cb
      match ra.outcome?, rb.outcome? with
      | some oa, some ob =>
        if oa != ob then
          let others := (List.finRange 32).filterMap fun j =>
            if j = 0 || inp.any (·.1 == j) || oth j == 0#32 then none else some (j, oth j)
          diffs := diffs ++ [{ input := inp, mem, others, a := ra, b := rb }]
      | _, _ => unfinished := unfinished + 1
    return ({ name, scope, inputs := inputs.length, differences := diffs, unfinished }, cA, cB)

/-- Memory patterns for the edge level: for each `i`, every input word takes the `i`-th edge value
of its type; and the words `1, 2, 3, …`. -/
def memPatterns (spec : EquivSpec) : List (List (W32 × W32)) :=
  if spec.memWords.isEmpty then [[]] else
    let n := (spec.memWords.map fun p => p.2.edges.length).foldl max 1
    ((List.range n).map fun i => spec.memWords.map fun p =>
        (p.1, p.2.edges.getD (i % p.2.edges.length) 0#32)) ++
      [(spec.memWords.zipIdx.map fun (p, k) => (p.1, BitVec.ofNat 32 (k + 1)))]

/-- Random inputs and random other registers. -/
def randomInputs (ins : List (Reg × InputType)) (memWords : List (W32 × InputType)) (n : Nat)
    (seed : UInt64) : List (List (Reg × W32) × List (W32 × W32)) × List (Reg → W32) := Id.run do
  let mut s := if seed = 0 then 0x9E3779B97F4A7C15 else seed
  let mut res : List (List (Reg × W32) × List (W32 × W32)) := []
  let mut oth : List (Reg → W32) := []
  for _ in [0:n] do
    let mut one : List (Reg × W32) := []
    for (r, ty) in ins do
      let (v, s') := ty.random s
      s := s'
      one := one ++ [(r, v)]
    let mut regs : Array W32 := #[]
    for _ in [0:32] do
      s := xorshift s
      regs := regs.push (BitVec.ofNat 32 s.toNat)
    let regsF : Reg → W32 := fun j => regs.getD j.val 0#32
    let mut mem : List (W32 × W32) := []
    for (va, ty) in memWords do
      let (v, s') := ty.random s
      s := s'
      mem := mem ++ [(va, v)]
    res := res ++ [(one, mem)]
    oth := oth ++ [regsF]
  return (res, oth)

/-- The program has a backward branch or jump (a loop). -/
def hasBackwardBranch (c : Code) : Bool :=
  (List.range c.instrs.length).any fun k =>
    let pc := c.addr k
    match c.instrs[k]? with
    | some i => match branchOp pc (fun _ => 0#32) i with
      | some _ =>
        let back (off : W32) := (signExt16 off).msb
        match i with
        | .beq _ _ off | .bne _ _ off | .blez _ off | .bgtz _ off | .bltz _ off | .bgez _ off => back off
        | .j t => decide ((((pc + 4#32) &&& 0xf0000000#32) ||| ((t &&& 0x3FFFFFF#32) <<< 2)).toNat ≤ pc.toNat)
        | _ => false
      | none => false
    | none => false

/-- The proof attempt the tool writes: `equiv_refute` with a difference; otherwise `equiv_prove` for
loop-free programs, `equiv_prove_enum` when a program loops and an input has a declared unsigned range
of at most 64 values; otherwise none (a loop needs an invariant: `equiv_prove_loop`). -/
def proofTactic (spec : EquivSpec) : Option String :=
  if !(hasBackwardBranch spec.progA.code || hasBackwardBranch spec.progB.code) then some "equiv_prove"
  else
    match spec.inputs.find? (fun p => match p.2 with
        | .unsigned lo hi => hi - lo ≤ 64 | _ => false) with
    | some (r, .unsigned lo hi) => some s!"equiv_prove_enum {r.val} {lo} {hi}"
    | _ => if spec.inputs.isEmpty then some "equiv_prove" else none

/-- The Lean text of a spec with the proof attempt (`equiv_prove`, or `equiv_refute` with `cex`). -/
def leanFile (srcA srcB : String) (spec : EquivSpec) (thm : String)
    (cex : Option (List (Reg × W32) × List (W32 × W32))) : String :=
  let raw (t : String) : String :=
    let hashes := (List.range 8).find? (fun n => !(t.splitOn ("\"" ++ "".pushn '#' (n + 1))).length > 1)
    let h := "".pushn '#' ((hashes.getD 8) + 1)
    s!"asm! r{h}\"{t}\"{h}"
  let ty : InputType → String
    | .any => ".any"
    | .signed lo hi => s!"(.signed ({lo}) ({hi}))"
    | .unsigned lo hi => s!"(.unsigned {lo} {hi})"
    | .nonzero => ".nonzero"
  let ins := ", ".intercalate (spec.inputs.map fun (r, t) => s!"({r.val}, {ty t})")
  let outs := ", ".intercalate (spec.outputs.map fun r => s!"{r.val}")
  let memIn := ", ".intercalate (spec.memIn.map fun r =>
    s!"\{ base := 0x{r.base.toHex}, words := {r.words}, ty := {ty r.ty} }")
  let memOut := ", ".intercalate (spec.memOut.map fun (b, n) => s!"(0x{b.toHex}, {n})")
  let goal := match cex with
    | none => match proofTactic spec with
      | some tac => s!"theorem {thm} : spec.Holds := by
  {tac}
  -- ===== YOUR CLOSING PROOF GOES HERE =====
  -- If `{tac}` leaves goals (the EquivCheck report lists them under \"Proved\"), they are facts
  -- about the input values `x r` (and the case hypotheses): close them here, e.g. `all_goals bv_omega`.
  -- ========================================"
      | none => s!"-- A program loops and no input has a small declared range: supply a loop invariant, e.g.
-- theorem {thm} : spec.Holds := by
--   equiv_prove_loop (head := <loop head address>) (inv := fun x R => …) (measure := fun x R => …)
theorem {thm} : True := trivial"
    | some (l, m) =>
      let vs := ", ".intercalate (l.map fun (p : Reg × W32) => s!"({p.1.val}, 0x{p.2.toHex})")
      let ms := ", ".intercalate (m.map fun (p : W32 × W32) => s!"(0x{p.1.toHex}, 0x{p.2.toHex})")
      s!"theorem {thm} : spec.Refuted := by equiv_refute [{vs}] mem [{ms}]"
  s!"import Semantics.Equiv.Tactic
import Semantics.Equiv.Source
open Equiv

/-- Written by EquivCheck. -/
def spec : EquivSpec where
  progA := {raw srcA}
  progB := {raw srcB}
  inputs := [{ins}]
  outputs := [{outs}]
  memIn := [{memIn}]
  memOut := [{memOut}]
  fuel := {spec.fuel}

{goal}
#print axioms {thm}
"

def Level.text (l : Level) : String :=
  let head := s!"{l.name}: {l.inputs} inputs ({l.scope}): " ++
    (if l.differences.isEmpty then s!"no difference in {l.inputs - l.unfinished} compared inputs"
     else s!"{l.differences.length} DIFFERENCE(S)") ++
    (if l.unfinished > 0 then s!"; {l.unfinished} input(s) NOT COMPARED (a run did not finish within the fuel)" else "")
  let ds := l.differences.take 10 |>.map fun d =>
    s!"    input {if d.input.isEmpty then "-" else showInput d.input}{if d.mem.isEmpty then "" else ", memory " ++ ", ".intercalate (d.mem.map fun (a, v) => s!"[0x{a.toHex}]=0x{v.toHex}")}\n      A: {d.a.describe}\n      B: {d.b.describe}"
  "\n".intercalate (head :: ds)

def goalsText (gs : List String) : String :=
  if gs.isEmpty then "" else
    s!"\n    open goals ({gs.length}), what is left to prove:" ++
      String.join (gs.map fun g => "\n" ++ "\n".intercalate ((g.splitOn "\n").map ("      " ++ ·)))

def Report.text (r : Report) : String :=
  let ins := ", ".intercalate ((r.spec.inputs.map fun (reg, t) => s!"${reg.val}: {t.describe}") ++
    r.spec.memIn.map fun m => s!"memory {m.words} words at 0x{m.base.toHex}: {m.ty.describe}")
  let outs := ", ".intercalate ((r.spec.outputs.map fun reg => s!"${reg.val}") ++
    r.spec.memOut.map fun (b, n) => s!"memory {n} bytes at 0x{b.toHex}")
  let notRun (prog cov : List String) := prog.filter (fun k => !cov.contains k)
  s!"EquivCheck report: A = {r.nameA}, B = {r.nameB}
SCOPE
  semantics: the Lean model `step` of MIPS32 Release 6 (little-endian, Fixed Mapping MMU)
  start: the hosted loader's state with the program at 0x00400000 and the registers set (Loaded:
         words in memory, pc at entry, not in a delay slot, Status.EXL = 0, no interrupt, not in standby)
  inputs: {ins}
  observables: normal exit at the last instruction with outputs [{outs}], or the first exception
         taken (Cause.ExcCode); memory outside the declared output regions is not observed
  fuel: {r.spec.fuel} steps per run
LEVELS (each with its own scope; none implies another)
  {r.tested.text}
  {r.statistical.text}
  Rule coverage (the exit instruction itself is never executed: the run stops there):
                 A executed {r.coverageA.length} instruction kinds {r.coverageA.reverse}; not executed: {notRun r.programA r.coverageA}
                 B executed {r.coverageB.length} instruction kinds {r.coverageB.reverse}; not executed: {notRun r.programB r.coverageB}
  Proved: {r.theorem_}: {r.proved}{if r.axioms.isEmpty then "" else "\n    axioms: " ++ r.axioms}{goalsText r.openGoals}
"

def Difference.json (d : Difference) : Json :=
  Json.mkObj [("input", Json.mkObj (d.input.map fun (p : Reg × W32) =>
      (s!"${p.1.val}", Json.str s!"0x{p.2.toHex}"))),
    ("A", Json.str d.a.describe), ("B", Json.str d.b.describe)]

def Level.json (l : Level) : Json :=
  Json.mkObj [("level", Json.str l.name), ("scope", Json.str l.scope), ("inputs", Json.num l.inputs),
    ("unfinished", Json.num l.unfinished),
    ("differences", Json.arr (l.differences.map Difference.json).toArray)]

def Report.json (r : Report) : Json :=
  Json.mkObj [
    ("programA", Json.str r.nameA), ("programB", Json.str r.nameB),
    ("scope", Json.mkObj [
      ("semantics", Json.str "Lean model step, MIPS32 Release 6, little-endian, Fixed Mapping MMU"),
      ("precondition", Json.str "Loaded: program words at 0x00400000, pc at entry, no delay slot, Status.EXL = 0, no interrupt, not in standby"),
      ("inputs", Json.arr (r.spec.inputs.map fun (reg, t) =>
        Json.mkObj [("register", Json.num reg.val), ("type", Json.str t.describe)]).toArray),
      ("outputs", Json.arr (r.spec.outputs.map fun reg => Json.num reg.val).toArray),
      ("observables", Json.str "exit with output registers, or the first exception (ExcCode)"),
      ("fuel", Json.num r.spec.fuel)]),
    ("tested", r.tested.json), ("statistical", r.statistical.json),
    ("coverage", Json.mkObj [
      ("A", Json.arr (r.coverageA.reverse.map Json.str).toArray),
      ("B", Json.arr (r.coverageB.reverse.map Json.str).toArray),
      ("A_not_executed", Json.arr ((r.programA.filter (!r.coverageA.contains ·)).map Json.str).toArray),
      ("B_not_executed", Json.arr ((r.programB.filter (!r.coverageB.contains ·)).map Json.str).toArray)]),
    ("proved", Json.mkObj [("theorem", Json.str r.theorem_), ("status", Json.str r.proved),
      ("axioms", Json.str r.axioms),
      ("open_goals", Json.arr (r.openGoals.map Json.str).toArray)])]

/-- Test a spec (Tested + Statistical + coverage); the Proved level is filled by the caller. -/
def check (spec : EquivSpec) (nameA nameB : String) (nRandom : Nat) (seed : UInt64) : Report :=
  let edges := (edgeInputs spec.inputs 4096).flatMap (fun r => (memPatterns spec).map (r, ·)) |>.take 4096
  let (lt, cA, cB) := runLevel spec "Tested" "edge values of the declared input types" edges [] [] []
  let (rnd, oth) := randomInputs spec.inputs spec.memWords nRandom seed
  let (ls, cA, cB) := runLevel spec "Statistical"
    s!"uniform random inputs under the declared types, other registers random, seed {seed}" rnd oth cA cB
  let prog (c : Code) := c.instrs.dropLast.foldl (fun acc i => let k := ctorName i
    if acc.contains k then acc else acc ++ [k]) []
  { nameA, nameB, spec, tested := lt, statistical := ls, coverageA := cA, coverageB := cB,
    programA := prog spec.progA.code, programB := prog spec.progB.code,
    proved := "not attempted", theorem_ := "-", axioms := "" }

/-- The first difference found, if any. -/
def Report.firstDifference (r : Report) : Option (List (Reg × W32) × List (W32 × W32)) :=
  (r.tested.differences ++ r.statistical.differences).head?.map (fun d => (d.input ++ d.others, d.mem))

/-! ## The command line -/

/-- The O32 register names. -/
def regNames : List String :=
  ["zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7",
   "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp", "ra"]

/-- A decimal or `0x` hexadecimal number. -/
def parseNum (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let ds := ((s.drop 2).toString).toList
    if ds.isEmpty then none else
    ds.foldlM (fun acc ch =>
      if '0' ≤ ch && ch ≤ '9' then some (acc * 16 + (ch.toNat - '0'.toNat))
      else if 'a' ≤ ch && ch ≤ 'f' then some (acc * 16 + (ch.toNat - 'a'.toNat + 10))
      else if 'A' ≤ ch && ch ≤ 'F' then some (acc * 16 + (ch.toNat - 'A'.toNat + 10))
      else none) 0
  else s.toNat?

def parseReg (s : String) : Option Reg :=
  let s := if s.startsWith "$" then (s.drop 1).toString else s
  match regNames.idxOf? s with
  | some i => if h : i < 32 then some ⟨i, h⟩ else none
  | none => match s.toNat? with
    | some n => if h : n < 32 then some ⟨n, h⟩ else none
    | none => none

/-- `i32`, `i32[lo,hi]`, `u32[lo,hi]`, `nz`. -/
def parseType (s : String) : Option InputType :=
  let bounds (t : String) : Option (String × String) :=
    if t.startsWith "[" && t.endsWith "]" then
      match (((t.drop 1).dropEnd 1).toString.splitOn ",") with
      | [a, b] => some (a.trimAscii.toString, b.trimAscii.toString)
      | _ => none
    else none
  if s == "i32" || s == "any" then some .any
  else if s == "nz" || s == "nonzero" then some .nonzero
  else if s.startsWith "i32[" then
    (bounds (s.drop 3).toString).bind fun (a, b) => do
      let lo ← a.toInt?; let hi ← b.toInt?
      if lo ≤ hi then some (.signed lo hi) else none
  else if s.startsWith "u32[" then
    (bounds (s.drop 3).toString).bind fun (a, b) => do
      let lo ← a.toNat?; let hi ← b.toNat?
      if lo ≤ hi then some (.unsigned lo hi) else none
  else none

def usage : String :=
  "usage: lake exe EquivCheck A.asm B.asm --in REG:TYPE [--in ...] --out REG [--out ...]
         [--mem-in BASE:WORDS[:TYPE]] [--mem-out BASE:BYTES]
         [--n N] [--seed S] [--fuel F] [--emit FILE.lean] [--prove] [--json FILE]
  TYPE: i32 (any word) | i32[lo,hi] (signed range) | u32[lo,hi] (unsigned range) | nz (non-zero)
  --mem-in: an input memory region of WORDS words at BASE (contents of type TYPE, default i32);
  --mem-out: an output memory region of BYTES bytes at BASE, compared at the exit.
  --prove writes the Lean file (default EquivCheckProof.lean) and checks it with `lake env lean`.
  --help prints this text.
  Exit code: 0 no difference found, 1 a difference found, 2 usage or assembly error."

structure Opts where
  files : List String := []
  ins : List (Reg × InputType) := []
  outs : List Reg := []
  n : Nat := 10000
  seed : UInt64 := 1
  fuel : Nat := 100000
  memIn : List MemRegion := []
  memOut : List (W32 × Nat) := []
  emit : Option String := none
  prove : Bool := false
  json : Option String := none

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--in" :: a :: rest, o =>
    match a.splitOn ":" with
    | [r, t] => match parseReg r, parseType t with
      | some r, some t => parseArgs rest { o with ins := o.ins ++ [(r, t)] }
      | _, _ => .error s!"bad --in {a}"
    | _ => .error s!"bad --in {a}"
  | "--out" :: r :: rest, o => match parseReg r with
    | some r => parseArgs rest { o with outs := o.outs ++ [r] }
    | none => .error s!"bad --out {r}"
  | "--n" :: v :: rest, o => match v.toNat? with
    | some n => parseArgs rest { o with n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: rest, o => match v.toNat? with
    | some n => parseArgs rest { o with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--fuel" :: v :: rest, o => match v.toNat? with
    | some n => parseArgs rest { o with fuel := n }
    | none => .error s!"bad --fuel {v}"
  | "--mem-in" :: a :: rest, o =>
    match a.splitOn ":" with
    | b :: w :: tyl =>
      match parseNum b, w.toNat? with
      | some base, some words =>
        let ty := match tyl with | [t] => parseType t | _ => some .any
        match ty with
        | some ty => parseArgs rest { o with memIn := o.memIn ++ [{ base := BitVec.ofNat 32 base, words, ty }] }
        | none => .error s!"bad --mem-in {a}"
      | _, _ => .error s!"bad --mem-in {a}"
    | _ => .error s!"bad --mem-in {a}"
  | "--mem-out" :: a :: rest, o =>
    match a.splitOn ":" with
    | [b, n] =>
      match parseNum b, n.toNat? with
      | some base, some bytes => parseArgs rest { o with memOut := o.memOut ++ [(BitVec.ofNat 32 base, bytes)] }
      | _, _ => .error s!"bad --mem-out {a}"
    | _ => .error s!"bad --mem-out {a}"
  | "--emit" :: f :: rest, o => parseArgs rest { o with emit := some f }
  | "--prove" :: rest, o => parseArgs rest { o with prove := true }
  | "--json" :: f :: rest, o => parseArgs rest { o with json := some f }
  | a :: rest, o =>
    if a.startsWith "--" then .error s!"unknown option {a}" else parseArgs rest { o with files := o.files ++ [a] }

/-- The goals of the `unsolved goals` errors in Lean's output, one string per goal. -/
def openGoalsOf (text : String) : List String := Id.run do
  let mut goals : List String := []
  let mut cur : List String := []
  let mut inside := false
  for l in text.splitOn "\n" do
    if (l.splitOn "error: unsolved goals").length > 1 then
      if !cur.isEmpty then goals := goals ++ ["\n".intercalate cur]
      cur := []; inside := true
    else if inside then
      if (l.splitOn ": error").length > 1 || (l.splitOn ": warning").length > 1 ||
          (l.splitOn "depends on axioms").length > 1 then
        if !cur.isEmpty then goals := goals ++ ["\n".intercalate cur]
        cur := []; inside := false
      else if l.trimAscii.isEmpty then
        if !cur.isEmpty then goals := goals ++ ["\n".intercalate cur]
        cur := []
      else cur := cur ++ [l]
  if !cur.isEmpty then goals := goals ++ ["\n".intercalate cur]
  return goals

/-- Check the emitted Lean file with `lake env lean`: the status line, the `#print axioms` output and
the goals left open. -/
def runLean (file thm : String) : IO (String × String × List String) := do
  let out ← IO.Process.output { cmd := "timeout", args := #["900", "lake", "env", "lean", file] }
  let text := out.stdout ++ out.stderr
  let axLine := ((text.splitOn "\n").find? (fun l => (l.splitOn "depends on axioms").length > 1)).getD ""
  let errs := (text.splitOn "\n").filter (fun l => (l.splitOn "error").length > 1)
  let okAxioms := axLine.length > 0 && (axLine.splitOn "sorryAx").length == 1
  let goals := openGoalsOf text
  if out.exitCode == 0 && errs.isEmpty && okAxioms then
    pure (s!"checked by `lake env lean {file}`: no error", axLine.trimAscii.toString, [])
  else if !goals.isEmpty then
    pure (s!"NOT proved: `{thm}` left {goals.length} goal(s) open (listed below); close them at the marked place in {file}",
      axLine.trimAscii.toString, goals)
  else
    pure (s!"NOT proved: `lake env lean {file}` failed (exit {out.exitCode}): " ++
      ((errs.take 3).foldl (· ++ " | " ++ ·) ""), axLine.trimAscii.toString, [])

def cli (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println usage; return 0
  match parseArgs args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; pure 2
  | .ok o =>
    match o.files with
    | [fa, fb] =>
      if (o.ins.isEmpty && o.memIn.isEmpty) || (o.outs.isEmpty && o.memOut.isEmpty) then
        IO.eprintln usage; return 2
      let srcA ← IO.FS.readFile fa
      let srcB ← IO.FS.readFile fb
      match codeOf srcA, codeOf srcB with
      | .error e, _ => IO.eprintln s!"{fa}: {e}"; pure 2
      | _, .error e => IO.eprintln s!"{fb}: {e}"; pure 2
      | .ok ca, .ok cb =>
        let spec : EquivSpec := { progA := ⟨srcA, ca⟩, progB := ⟨srcB, cb⟩, inputs := o.ins,
                                  outputs := o.outs, memIn := o.memIn, memOut := o.memOut, fuel := o.fuel }
        let addrs := spec.memWords.map Prod.fst
        if !(loadableAddrs (ca.pairs.map Prod.fst ++ addrs) && loadableAddrs (cb.pairs.map Prod.fst ++ addrs)) then
          IO.eprintln "the input memory regions overlap a program, or are not word-aligned"; return 2
        let mut r := check spec fa fb o.n o.seed
        let cex := r.firstDifference
        let thm := if cex.isSome then "programs_refuted" else "programs_equivalent"
        let file := o.emit.getD "EquivCheckProof.lean"
        if o.prove || o.emit.isSome then
          IO.FS.writeFile file (leanFile srcA srcB spec thm cex)
          r := { r with theorem_ := s!"{thm} : spec.{if cex.isSome then "Refuted" else "Holds"} ({file})",
                        proved := "not attempted (Lean file written; check it with `lake env lean " ++ file ++ "`)" }
        if o.prove then
          if cex.isNone && (proofTactic spec).isNone then
            r := { r with proved := "not attempted: a program loops and no input has a small declared range; a loop needs an invariant (`equiv_prove_loop`, see the template in " ++ file ++ ")" }
          else
            let (st, ax, gs) ← runLean file thm
            r := { r with proved := st, axioms := ax, openGoals := gs }
        IO.println r.text
        if let some j := o.json then IO.FS.writeFile j (r.json.pretty ++ "\n")
        pure (if cex.isSome then 1 else 0)
    | _ => IO.eprintln usage; pure 2

end Equiv.Check
