#!/usr/bin/env python3
"""superopt.py -- a tiny superoptimizer with translation validation (UNTRUSTED search, checked result).

Given a straight-line function A with ONE output register (header `# equiv: --in ... --out r`, or
--flags), enumerate every single R6 instruction `op r, X, Y[, k]` over the input registers and
`$zero` (ALU, lsa, shifts/rotates by every amount, seb/seh/clz/bitswap, immediates taken from A's
text and 0/1/-1), then
  1. filter: `EquivCheck A B` without --prove (edge values + N random inputs, on the real `step`);
  2. prove: the survivors, in order, with `EquivCheck --prove`; the first `proved_equivalent` wins.
Strict observation (all non-scratch registers) is used for the proof when --strict is given.

Usage: superopt.py A.asm --work DIR [--flags "..."] [--n 300] [--strict] [--max-prove 5]
"""
import argparse
import itertools
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import peephole  # noqa: E402
import validate  # noqa: E402

R3 = ["addu", "subu", "and", "or", "xor", "nor", "slt", "sltu", "mul", "muh", "mulu", "muhu",
      "seleqz", "selnez"]
SH = ["sll", "srl", "sra", "rotr"]
UN = ["seb", "seh", "clz", "bitswap"]
IMM = ["addiu", "andi", "ori", "xori", "slti", "sltiu"]


def candidates(out, regs, consts):
    rs = [f"${r}" for r in regs] + ["$zero"]
    for op in R3:
        for x, y in itertools.product(rs, rs):
            yield f"{op} ${out}, {x}, {y}"
    for x, y in itertools.product(rs, rs):
        for k in range(1, 5):
            yield f"lsa ${out}, {x}, {y}, {k}"
    for op in SH:
        for x in rs[:-1]:
            for k in range(1, 32):
                yield f"{op} ${out}, {x}, {k}"
    for op in UN:
        for x in rs[:-1]:
            yield f"{op} ${out}, {x}"
    for op in IMM:
        for x in rs:
            for c in consts:
                if op in ("andi", "ori", "xori") and not 0 <= c <= 0xFFFF:
                    continue
                if op not in ("andi", "ori", "xori") and not -32768 <= c <= 32767:
                    continue
                yield f"{op} ${out}, {x}, {c}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("--work", required=True)
    ap.add_argument("--flags")
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--max-prove", type=int, default=5)
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    src = open(a.src).read()
    flags, scratch = validate.header_flags(src)
    if a.flags:
        flags = a.flags.split()
    outs = re.findall(r"--out\s+\$?(\w+)", " ".join(flags))
    ins = [peephole.reg(r) for r in re.findall(r"--in\s+\$?(\w+):", " ".join(flags))]
    assert len(outs) == 1, "one output register"
    _, body = peephole.parse(src)
    n_orig = sum(1 for i in body if i.op is not None) - 2      # without `li $v0, 10; syscall`
    consts = sorted({0, 1, -1} | {int(c, 0) for c in re.findall(r"(?<![\w$])(-?(?:0x[0-9a-fA-F]+|\d+))\b",
                                                                  "\n".join(l.split("#")[0] for l in src.splitlines()))
                                  if abs(int(c, 0)) < 65536})
    t0 = time.time()
    tried, survivors = 0, []
    bpath = os.path.join(a.work, "cand.asm")
    for ins_text in candidates(outs[0], ins, consts):
        tried += 1
        open(bpath, "w").write(f".text\nmain:\n    {ins_text}\n    li $v0, 10\n    syscall\n")
        p = subprocess.run([os.path.join(validate.BIN, "EquivCheck"), a.src, bpath, *flags, "--n", str(a.n)],
                           cwd=validate.ROOT, capture_output=True, text=True)
        if p.returncode == 0:
            survivors.append(ins_text)
    t_filter = time.time() - t0
    result = {"src": a.src, "orig_instrs": n_orig, "tried": tried, "survivors": survivors,
              "filter_s": round(t_filter, 1), "proved": None}
    pf = validate.strict_flags(flags, scratch) if a.strict else flags
    for k, s in enumerate(survivors[:a.max_prove]):
        bp = os.path.join(a.work, f"best{k}.asm")
        open(bp, "w").write(f"# superopt candidate for {os.path.basename(a.src)}\n.text\nmain:\n    {s}\n"
                            "    li $v0, 10\n    syscall\n")
        rep, dt, _ = validate.equivcheck(a.src, bp, pf, a.work, f"best{k}")
        result.setdefault("attempts", []).append({"cand": s, "verdict": rep.get("verdict"), "s": round(dt, 1)})
        if rep.get("verdict") == "proved_equivalent":
            result["proved"] = s
            break
    print(json.dumps(result, indent=1))


if __name__ == "__main__":
    main()
