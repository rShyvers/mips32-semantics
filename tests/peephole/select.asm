# select.asm — $t9 = ($a2 == 0) ? $a0 : $a1, with a branch.
# equiv: --in a0:i32 --in a1:i32 --in a2:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    move  $t9, $a0
    beq   $a2, $zero, done
    nop
    move  $t9, $a1
done:
    li    $v0, 10
    syscall
