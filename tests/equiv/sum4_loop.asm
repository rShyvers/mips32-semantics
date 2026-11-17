# sum4_loop.asm — $t9 = the sum (mod 2^32) of the 4 words at 0x10010000, with a loop.
# Input: the array (an input memory region). Output: $t9. Equivalent to sum4_unrolled.asm.
.text
main:
    lui   $t0, 0x1001            # t0 = 0x10010000, the array
    addiu $t1, $zero, 4          # t1 = 4 words left
    addu  $t9, $zero, $zero      # t9 = 0
loop:
    beq   $t1, $zero, done
    sll   $zero, $zero, 0
    lw    $t2, 0($t0)
    addu  $t9, $t9, $t2
    addiu $t0, $t0, 4
    addiu $t1, $t1, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
