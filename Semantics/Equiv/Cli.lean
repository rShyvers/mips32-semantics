import Semantics.Equiv.Infer

/-!
# Equiv.Cli — `lake exe EquivCheck`: test, choose a proof, write it, let Lean check it

The command line of the equivalence checker. `Check.lean` tests the two programs (the Tested,
Statistical and coverage levels); this file chooses the **proof attempts** and, under `--prove`, runs
`lake env lean` on each until one is accepted:

* a difference was found: `equiv_refute` on the difference with the shortest runs;
* no program has a loop, or every loop has a constant trip count: `equiv_prove`;
* a loop with an input-dependent trip count: `equiv_prove_loops` with the invariant and measure
  **inferred** from concrete runs (`Infer.lean`; nothing typed by a human), then, if Lean leaves
  goals open, the same with one conjunct of an invariant less (Houdini on the kernel's verdict);
* an input with a small declared unsigned range: `equiv_prove_enum`;
* otherwise a template for a hand-written `equiv_prove_loops`, with the reason inference failed.

Only the kernel's check of the written file counts; the inference is an untrusted guesser.
-/

namespace Equiv.Check

open Lean Equiv.Infer

/-! ## The Lean file -/

/-- The Lean text of a spec followed by `goal` (the theorem and its proof). -/
def leanFile (srcA srcB : String) (spec : EquivSpec) (goal thm : String) : String :=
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

/-- One proof attempt: the method's name and the theorem text. -/
structure Attempt where
  method : String
  goal : String

def marker (tac : String) : String := s!"
  -- ===== YOUR CLOSING PROOF GOES HERE =====
  -- If `{tac}` leaves goals (the EquivCheck report lists them under \"Proved\"), they are facts
  -- about the input values `x r` (and, for loops, the register values `R r` at the loop head):
  -- close them here, e.g. `all_goals bv_omega`.
  -- ========================================"

/-- The `equiv_prove_loops` attempt for the two plans (`none` if a plan failed). -/
def loopsAttempt (thm : String) (pA pB : Plan) : Option Attempt := do
  let part (which : String) : Plan → Option String
    | .loop lp => some ("\n    " ++ lp.tactic which)
    | .fail _ => none
    | _ => some ""
  let a ← part "loopA" pA
  let b ← part "loopB" pB
  pure ⟨"equiv_prove_loops (inferred invariants)",
    s!"theorem {thm} : spec.Holds := by\n  equiv_prove_loops{a}{b}{marker "equiv_prove_loops"}"⟩

/-- The plan with conjunct `i` of its invariant dropped (Houdini on Lean's verdict). -/
def _root_.Equiv.Infer.Plan.drop (i : Nat) : Plan → Plan
  | .loop lp => .loop { lp with facts := lp.facts.eraseIdx i }
  | p => p

/-- The proof attempts, in order (see the module docstring). -/
def attempts (spec : EquivSpec) (thm : String) (cex : Option (List (Reg × W32) × List (W32 × W32)))
    (pA pB : Plan) : List Attempt :=
  match cex with
  | some (l, m) =>
    let vs := ", ".intercalate (l.map fun (p : Reg × W32) => s!"({p.1.val}, 0x{p.2.toHex})")
    let ms := ", ".intercalate (m.map fun (p : W32 × W32) => s!"(0x{p.1.toHex}, 0x{p.2.toHex})")
    [⟨"equiv_refute", s!"theorem {thm} : spec.Refuted := by equiv_refute [{vs}] mem [{ms}]"⟩]
  | none =>
    let plain : Plan → Bool | .straight | .unroll _ => true | _ => false
    let prove : Attempt := ⟨"equiv_prove", s!"theorem {thm} : spec.Holds := by\n  equiv_prove{marker "equiv_prove"}"⟩
    let loops : List Attempt := if plain pA && plain pB then [prove] else
      match loopsAttempt thm pA pB with
      | none => []
      | some a =>
        -- Houdini on Lean's verdict: one conjunct less, the order facts first
        let drops (p : Plan) : List Nat := match p with
          | .loop lp =>
            let key (i : Nat) := ((lp.facts[i]?.map (·.kind)).getD 0) * 1000 + i
            ((List.range lp.facts.length).toArray.qsort (fun i j => key i < key j)).toList
          | _ => []
        let variants := ((drops pA).map fun i => loopsAttempt thm (pA.drop i) pB) ++
          ((drops pB).map fun i => loopsAttempt thm pA (pB.drop i))
        a :: ((variants.filterMap id).take 3).map fun v =>
          { v with method := v.method ++ " (one conjunct dropped)" }
    let enum : List Attempt := match spec.inputs.find? (fun p => match p.2 with
        | .unsigned lo hi => hi - lo ≤ 64 | _ => false) with
      | some (r, .unsigned lo hi) =>
        [⟨"equiv_prove_enum", s!"theorem {thm} : spec.Holds := by\n  equiv_prove_enum {r.val} {lo} {hi}{marker "equiv_prove_enum"}"⟩]
      | _ => []
    loops ++ enum

/-- The file written when no attempt applies: a template for a hand-written loop proof. -/
def templateGoal (thm : String) (pA pB : Plan) : String :=
  s!"-- No proof could be inferred (program A: {pA.describe}; program B: {pB.describe}).
-- Supply a loop invariant and a measure for each loop, e.g.
-- theorem {thm} : spec.Holds := by
--   equiv_prove_loops loopA (head := <loop head address>) (inv := fun x R => …) (measure := fun x R => …)
theorem {thm} : True := trivial"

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
        let cex := r.shortestDifference
        let thm := if cex.isSome then "programs_refuted" else "programs_equivalent"
        let kind := if cex.isSome then "Refuted" else "Holds"
        let file := o.emit.getD "EquivCheckProof.lean"
        r := { r with verdict := if cex.isSome then "difference_found" else "no_difference_found" }
        if o.prove || o.emit.isSome then
          let (pA, pB) := if cex.isSome then (Plan.straight, Plan.straight)
            else (analyze spec ca o.seed, analyze spec cb o.seed)
          let notes := [("A", ca), ("B", cb)].filterMap fun (n, c) =>
            (jumpNote spec c o.seed).map fun m => (n, m)
          let plans := (if cex.isSome then [] else [("A", pA.describe), ("B", pB.describe)]) ++ notes
          let invs := [("A", pA), ("B", pB)].filterMap fun (n, p) => match p with
            | .loop lp => some (n, s!"0x{lp.head.toHex}", lp.inv, lp.measure.text)
            | _ => none
          let atts := attempts spec thm cex pA pB
          r := { r with theorem_ := s!"{thm} : spec.{kind} ({file})", plans, invariants := invs }
          match atts with
          | [] =>
            IO.FS.writeFile file (leanFile srcA srcB spec (templateGoal thm pA pB) thm)
            let msg := s!"not attempted: no proof could be inferred; a loop needs an invariant (`equiv_prove_loops`, see the template in {file})"
            r := { r with method := "none", proved := msg }
          | a0 :: _ =>
            IO.FS.writeFile file (leanFile srcA srcB spec a0.goal thm)
            let msg := "not attempted (Lean file written; check it with `lake env lean " ++ file ++ "`)"
            r := { r with method := a0.method, proved := msg }
            if o.prove then
              let mut done := false
              let mut tried : List (String × String) := []
              let mut firstFail : Option (String × String × List String) := none
              for att in atts do
                if done then break
                IO.FS.writeFile file (leanFile srcA srcB spec att.goal thm)
                let (st, ax, gs) ← runLean file thm
                tried := tried ++ [(att.method, st)]
                if gs.isEmpty && (st.splitOn "NOT proved").length == 1 then
                  done := true
                  let v := if cex.isSome then "proved_refuted" else "proved_equivalent"
                  r := { r with method := att.method, proved := st, axioms := ax, openGoals := [], verdict := v }
                else if firstFail.isNone then firstFail := some (st, ax, gs)
              if !done then
                -- leave the first attempt in the file, with its open goals in the report
                IO.FS.writeFile file (leanFile srcA srcB spec a0.goal thm)
                let (st, ax, gs) := firstFail.getD ("NOT proved", "", [])
                r := { r with method := a0.method, proved := st, axioms := ax, openGoals := gs }
              r := { r with attempts := tried }
        IO.println r.text
        if let some j := o.json then IO.FS.writeFile j (r.json.pretty ++ "\n")
        pure (if cex.isSome then 1 else 0)
    | _ => IO.eprintln usage; pure 2

end Equiv.Check
