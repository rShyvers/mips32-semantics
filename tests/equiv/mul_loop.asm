# mul_loop.asm — $t9 = $a0 * $a1 (mod 2^32) by repeated addition: add $a0 to $t9, $a1 times
# ($a1 read as unsigned, so up to 2^32 - 1 iterations). Equivalent to mul_direct.asm.
.text
main:
    addu  $t9, $zero, $zero      # t9 = 0
    addu  $t0, $a1, $zero        # t0 = a1, the counter
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $t9, $a0          # t9 = t9 + a0
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
