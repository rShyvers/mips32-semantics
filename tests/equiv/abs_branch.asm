# abs_branch.asm — $t9 = |$a0| (wrapping: |INT_MIN| = INT_MIN), with a branch.
.text
main:
    addu  $t9, $a0, $zero
    bgez  $a0, done
    sll   $zero, $zero, 0
    subu  $t9, $zero, $a0
done:
    li    $v0, 10
    syscall
