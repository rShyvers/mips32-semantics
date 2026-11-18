# fslot.asm — if a0 == 0 then t9 = a1 else t9 = a2, with a branch followed by an unconditional
# branch (a compact conditional branch here needs a nop in its forbidden slot).
# equiv: --in a0:i32 --in a1:i32 --in a2:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    beq   $a0, $zero, iszero
    nop
    b     other
    nop
iszero:
    move  $t9, $a1
    b     done
    nop
other:
    move  $t9, $a2
done:
    li    $v0, 10
    syscall
