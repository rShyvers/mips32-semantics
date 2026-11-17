# memcpy4_unrolled.asm — copy the 4 words at 0x10010000 to 0x10010020, unrolled.
# Equivalent to memcpy4_loop.asm.
.text
main:
    lui   $t0, 0x1001
    lw    $t2, 0($t0)
    sw    $t2, 32($t0)
    lw    $t2, 4($t0)
    sw    $t2, 36($t0)
    lw    $t2, 8($t0)
    sw    $t2, 40($t0)
    lw    $t2, 12($t0)
    sw    $t2, 44($t0)
    li    $v0, 10
    syscall
