# clamp.asm — $t9 = clamp($a0, 0, 255) (signed), R2-style branches with nop delay slots.
# equiv: --in a0:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    move  $t9, $a0
    bgez  $a0, notneg
    nop
    move  $t9, $zero
notneg:
    slti  $t0, $t9, 256
    bne   $t0, $zero, done
    nop
    li    $t9, 255
done:
    li    $v0, 10
    syscall
