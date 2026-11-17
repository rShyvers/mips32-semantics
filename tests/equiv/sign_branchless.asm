# sign_branchless.asm — $t9 = sign($a0) without a branch: (a0 >> 31) | (-a0 >>> 31)
# (arithmetic shift gives -1 for negative; the logical shift of -a0 gives 1 for positive).
.text
main:
    sra   $t0, $a0, 31
    subu  $t1, $zero, $a0
    srl   $t1, $t1, 31
    or    $t9, $t0, $t1
    li    $v0, 10
    syscall
