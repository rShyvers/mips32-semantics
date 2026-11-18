# index.asm — $t9 = &base[a1] + &base2[a2] style address arithmetic: a0 + (a1 << 2) and a3 + (a2 << 3).
# equiv: --in a0:i32 --in a1:i32 --in a2:i32 --in a3:i32 --out t9 --out t8
# scratch: t0 t1 t2 t3 at
.text
main:
    sll   $t0, $a1, 2
    addu  $t9, $a0, $t0
    sll   $t1, $a2, 3
    addu  $t8, $t1, $a3
    li    $v0, 10
    syscall
