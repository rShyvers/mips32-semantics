# sext.asm — $t9 = (int8)a0 + (int16)a1, by shift pairs.
# equiv: --in a0:i32 --in a1:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    sll   $t0, $a0, 24
    sra   $t0, $t0, 24
    sll   $t1, $a1, 16
    sra   $t1, $t1, 16
    addu  $t9, $t0, $t1
    li    $v0, 10
    syscall
