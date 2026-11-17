# mul_direct.asm — $t9 = $a0 * $a1 (mod 2^32) with the Release 6 MUL (MD00086 Vol II-A Rev 6.06,
# MUL MUH MULU MUHU, p.300-301).
.text
main:
    mul   $t9, $a0, $a1
    li    $v0, 10
    syscall
