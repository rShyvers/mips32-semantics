# count_loop.asm — $t9 = $a0 + 7 * $a1 by a counting loop: for (i = 0; i < $a1; i++) t9 += 7,
# with a signed comparison (slt). Equivalent to count_closed.asm for $a1 >= 0 (for a negative $a1
# the loop does not run).
.text
main:
    addu  $t9, $a0, $zero        # acc = a0
    addu  $t0, $zero, $zero      # i = 0
loop:
    slt   $t1, $t0, $a1          # i < a1 ?
    beq   $t1, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $t9, 7            # acc = acc + 7
    addiu $t0, $t0, 1            # i = i + 1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
