# sum4_unrolled.asm — $t9 = the sum (mod 2^32) of the 4 words at 0x10010000, unrolled.
.text
main:
    lui   $t0, 0x1001
    lw    $t2, 0($t0)
    lw    $t3, 4($t0)
    lw    $t4, 8($t0)
    lw    $t5, 12($t0)
    addu  $t9, $t2, $t3
    addu  $t9, $t9, $t4
    addu  $t9, $t9, $t5
    li    $v0, 10
    syscall
