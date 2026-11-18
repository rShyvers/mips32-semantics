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
* **Proved**: filled by the command line (`Cli.lean`): the Lean theorem the tool writes and, when
  asked, the result of checking it with `lake env lean`.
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
  /-- the proof method of the written file (`equiv_prove`, `equiv_prove_loops`, …) -/
  method : String := "-"
  /-- the proof attempts made, in order: (method, result) -/
  attempts : List (String × String) := []
  /-- what the proof does with each program (no loop / unrolled / inferred invariant / why not) -/
  plans : List (String × String) := []
  /-- the inferred loop invariants: (program, head, invariant, measure) -/
  invariants : List (String × String × String × String) := []
  /-- the overall verdict (see `Report.json`) -/
  verdict : String := "no_difference_found"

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

def plansText (ps : List (String × String)) : String :=
  String.join (ps.map fun (n, d) => s!"\n    program {n}: {d}")

def attemptsText (as : List (String × String)) : String :=
  if as.length ≤ 1 then "" else
    "\n    attempts:" ++ String.join (as.map fun (m, st) => s!"\n      {m}: {st}")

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
  Proved: {r.theorem_}: {r.proved}{if r.axioms.isEmpty then "" else "\n    axioms: " ++ r.axioms}{goalsText r.openGoals}{plansText r.plans}{attemptsText r.attempts}
VERDICT: {r.verdict}
"

def Difference.json (d : Difference) : Json :=
  Json.mkObj [("input", Json.mkObj (d.input.map fun (p : Reg × W32) =>
      (s!"${p.1.val}", Json.str s!"0x{p.2.toHex}"))),
    ("A", Json.str d.a.describe), ("B", Json.str d.b.describe)]

def Level.json (l : Level) : Json :=
  Json.mkObj [("level", Json.str l.name), ("scope", Json.str l.scope), ("inputs", Json.num l.inputs),
    ("unfinished", Json.num l.unfinished),
    ("differences", Json.arr (l.differences.map Difference.json).toArray)]

/-- **The JSON report** (`--json FILE`). Stable fields, for a caller that is not Lean:
* `schema` (1), `verdict`: `proved_equivalent` (the `Holds` theorem was checked by Lean),
  `proved_refuted` (the `Refuted` theorem was checked), `difference_found` (a test found a difference;
  no checked proof), `no_difference_found` (no test found one; no checked proof);
* `programA`, `programB`, `scope` (inputs, outputs, fuel), `tested` and `statistical` (each with
  `inputs`, `unfinished`, `differences` = list of {input, A, B}), `coverage`;
* `proved`: `theorem`, `status`, `axioms`, `open_goals` (strings), `method`, `attempts` (list of
  {method, status}), `plans` ({program, plan}), `invariants` ({program, head, invariant, measure}).
Other fields may be added; these keep their names and meaning. -/
def Report.json (r : Report) : Json :=
  Json.mkObj [
    ("schema", Json.num 1), ("verdict", Json.str r.verdict),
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
      ("open_goals", Json.arr (r.openGoals.map Json.str).toArray),
      ("method", Json.str r.method),
      ("attempts", Json.arr (r.attempts.map fun (m, st) =>
        Json.mkObj [("method", Json.str m), ("status", Json.str st)]).toArray),
      ("plans", Json.arr (r.plans.map fun (n, d) =>
        Json.mkObj [("program", Json.str n), ("plan", Json.str d)]).toArray),
      ("invariants", Json.arr (r.invariants.map fun (n, h, i, m) =>
        Json.mkObj [("program", Json.str n), ("head", Json.str h), ("invariant", Json.str i),
          ("measure", Json.str m)]).toArray)])]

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

/-- The steps a run took (a run that did not finish counts as its fuel). -/
def RunResult.steps : RunResult → Nat
  | .finished _ n => n
  | .didNotFinish f => f

/-- The difference whose two runs are the shortest (the first such in the report's order): the
counterexample the refutation proof evaluates, so the cheapest one for the kernel. -/
def Report.shortestDifference (r : Report) : Option (List (Reg × W32) × List (W32 × W32)) :=
  let ds := r.tested.differences ++ r.statistical.differences
  let cost (d : Difference) := d.a.steps + d.b.steps
  (ds.foldl (fun best d => match best with
    | none => some d
    | some b => if cost d < cost b then some d else some b) none).map
    fun d => (d.input ++ d.others, d.mem)

end Equiv.Check
