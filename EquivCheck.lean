import Semantics.Equiv.Check

/-! `lake exe EquivCheck A.asm B.asm --in a0:i32 --out t9 …`: test two programs for equivalence on the
model, report by level, and write (and with `--prove` check) a Lean proof file. The engine is
`Semantics/Equiv/Check.lean`. -/

def main (args : List String) : IO UInt32 := Equiv.Check.cli args
