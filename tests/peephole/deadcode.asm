# deadcode.asm — $t9 = a0 + a1 (wrapping); contains dead writes, one of them a trapping add
# whose result is unused (it still raises Integer Overflow when a0 + a1 overflows).
# equiv: --in a0:i32 --in a1:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    addu  $t1, $a0, $a0
    add   $t0, $a0, $a1
    addu  $t9, $a0, $a1
    move  $t1, $t9
    li    $v0, 10
    syscall
