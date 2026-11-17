import Lean.Elab.Term
import Semantics.Asm
import Semantics.Equiv.Spec

/-!
# Equiv.Source — programs from assembly text: `asm! "…"`

`asm! "<assembly text>"` is a `Source`: the text, and the `Code` the project assembler (`assemble`,
`Semantics/Asm.lean`) produces for it, computed **when the term is elaborated** (by running
`assemble`, as `#eval` would) and written into the term as literal word and instruction lists.

Why at elaboration time and not in the kernel: the assembler builds `Std.HashMap`s (the label table,
the `Program` image), whose hash functions are opaque to the kernel, so `decide`/`rfl` cannot run it.
The kernel does check everything after that: `Code.valid` (each word decodes to the listed
instruction) is proved by `decide` in every proof, and the theorems are about those words in memory.
The text → words step is the assembler's, re-run by `EquivHarness`/`EquivCheck` on the `.asm` files
(which also compare the file text with the embedded text).

Only `.text` programs are accepted: the image must be exactly the words at `textBase`,
`textBase + 4`, … (no data segment).
-/

namespace Equiv

/-- The program image of assembly text, if it is a plain `.text` program whose words all decode. -/
def codeOf (src : String) : Except String Code := do
  let p ← match assemble src with
    | .ok p => pure p
    | .error e => throw s!"assemble failed: {repr e}"
  let n := p.size
  if n = 0 then throw "empty program"
  let words ← (List.range n).mapM fun k =>
    match p.get? (textBase + BitVec.ofNat 32 (4 * k)) with
    | some w => pure w
    | none => throw s!"the image is not {n} consecutive words at textBase (no word at index {k})"
  let instrs ← words.mapM fun w =>
    match decode w with
    | some i => pure i
    | none => throw s!"word {w} does not decode"
  pure { base := textBase, words, instrs }

open Lean Elab Term Meta in
/-- `asm! "<text>"`: the `Source` of the text, assembled by the project assembler at elaboration
time. -/
elab "asm! " s:str : term => do
  let src := s.getString
  match codeOf src with
  | .error e => throwErrorAt s "asm!: {e}"
  | .ok c =>
    let ws := ", ".intercalate (c.words.map fun w => s!"{w}")
    let is := ", ".intercalate (c.instrs.map fun i => toString (repr i))
    let code := s!"(\{ base := _root_.textBase, words := [{ws}], instrs := [{is}] } : Equiv.Code)"
    let env ← getEnv
    match Parser.runParserCategory env `term code with
    | .error e => throwError "asm!: internal error parsing the image: {e}"
    | .ok stx =>
      let codeE ← elabTerm stx (some (mkConst ``Equiv.Code))
      return mkApp2 (mkConst ``Equiv.Source.mk) (mkStrLit src) codeE

end Equiv
