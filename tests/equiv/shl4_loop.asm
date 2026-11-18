# shl4_loop.asm — $t9 = $a0 * 16 (mod 2^32) by doubling 4 times in a loop (a constant trip count).
# Equivalent to shl4_unrolled.asm.
.text
main:
    addu  $t9, $a0, $zero        # t9 = a0
    addiu $t0, $zero, 4          # 4 iterations
loop:
    addu  $t9, $t9, $t9          # t9 = 2 * t9
    addiu $t0, $t0, -1
    bne   $t0, $zero, loop
    sll   $zero, $zero, 0
    li    $v0, 10
    syscall
