# count_closed.asm — $t9 = $a0 + 7 * $a1 (mod 2^32) in closed form: (a1 << 3) - a1 + a0.
.text
main:
    sll   $t1, $a1, 3            # 8 * a1
    subu  $t1, $t1, $a1          # 7 * a1
    addu  $t9, $a0, $t1
    li    $v0, 10
    syscall
