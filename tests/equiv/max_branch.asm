# max_branch.asm — $t9 = max($a0, $a1) (signed), with a branch.
.text
main:
    addu  $t9, $a0, $zero
    slt   $t0, $a0, $a1
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $a1, $zero
done:
    li    $v0, 10
    syscall
