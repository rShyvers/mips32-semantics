# mul_loop_offbyone.asm — a WRONG repeated-addition multiplication: the counter starts at $a1 + 1,
# so it adds $a0 one time too many ($t9 = $a0 * ($a1 + 1)). Not equivalent to mul_direct.asm.
.text
main:
    addu  $t9, $zero, $zero      # t9 = 0
    addiu $t0, $a1, 1            # t0 = a1 + 1 (the bug)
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
