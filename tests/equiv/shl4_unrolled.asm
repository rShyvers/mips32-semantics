# shl4_unrolled.asm — $t9 = $a0 * 16 (mod 2^32): the loop of shl4_loop.asm unrolled.
.text
main:
    addu  $t9, $a0, $a0
    addu  $t9, $t9, $t9
    addu  $t9, $t9, $t9
    addu  $t9, $t9, $t9
    li    $v0, 10
    syscall
