# consts.asm — $t9 = a0 ^ 0x12340000 ^ 0x00000042 + 12, constant materialisation and folding.
# equiv: --in a0:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    lui   $t0, 0x1234
    ori   $t0, $t0, 0
    lui   $t1, 0
    ori   $t1, $t1, 0x42
    xor   $t9, $a0, $t0
    xor   $t9, $t9, $t1
    addiu $t9, $t9, 4
    addiu $t9, $t9, 8
    move  $t9, $t9
    nop
    li    $v0, 10
    syscall
