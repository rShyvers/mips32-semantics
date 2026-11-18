# mulconst.asm — $t9 = 5*a0 + 9*a1 + 8*a2, with mul by materialised constants.
# equiv: --in a0:i32 --in a1:i32 --in a2:i32 --out t9
# scratch: t0 t1 t2 t3 t4 at
.text
main:
    li    $t0, 5
    mul   $t1, $a0, $t0
    li    $t0, 9
    mul   $t2, $a1, $t0
    li    $t0, 8
    mul   $t3, $a2, $t0
    addu  $t9, $t1, $t2
    addu  $t9, $t9, $t3
    li    $v0, 10
    syscall
