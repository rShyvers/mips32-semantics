# call_inlined.asm — $t9 = 3 * $a0 + $a1 with the helper of call_helper.asm inlined.
.text
main:
    addu  $v1, $a0, $a0
    addu  $v1, $v1, $a0
    addu  $t9, $v1, $a1
    li    $v0, 10
    syscall
