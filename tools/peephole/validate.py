#!/usr/bin/env python3
"""validate.py -- translation validation and measurement for tools/peephole/peephole.py.

For each benchmark A (tests/peephole/*.asm): B = peephole(A); then
  1. EquivCheck A B <interface flags> --prove --json   (the gatekeeper: B is ACCEPTED only when the
     verdict is `proved_equivalent`, i.e. a kernel-checked `spec.Holds`; otherwise A is kept);
  2. steps executed by `step` (MipsRun) on sample inputs, before and after, and code size in words;
  3. a dynamic whole-state comparison (all 31 registers except the declared scratch, all data
     memory, the halt reason incl. EPC), on the same samples -- a test, not a proof.

Observation modes for step 1:
  default : the interface flags as written (EquivCheck's observation: declared outputs + ExcCode).
  strict  : every register that is not declared scratch is made both an input (shared value) and an
            output, so a clobbered callee-saved register is a difference.

Usage: validate.py [--mode strict|lax] [--observe default|strict] [--only NAME] [--samples N]
                   [--opt-flags "..."] [--json OUT]
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BIN = os.path.join(ROOT, ".lake", "build", "bin")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import peephole  # noqa: E402

REGS = peephole.REGS


def header_flags(text):
    flags = " ".join(l.split("equiv:", 1)[1] for l in text.splitlines() if "# equiv:" in l).split()
    sc = " ".join(l.split("scratch:", 1)[1] for l in text.splitlines() if "# scratch:" in l).split()
    return flags, [peephole.reg(r) for r in sc]


def strict_flags(flags, scratch):
    ins = set(re.findall(r"--in\s+\$?(\w+):", " ".join(flags)))
    outs = set(re.findall(r"--out\s+\$?(\w+)", " ".join(flags)))
    extra = []
    for r in REGS[1:]:
        if r in scratch:
            continue
        if r not in ins:
            extra += ["--in", f"{r}:i32"]
        if r not in outs:
            extra += ["--out", r]
    return flags + extra


def equivcheck(a, b, flags, work, name):
    js = os.path.join(work, name + ".json")
    lean = os.path.join(work, name + ".proof.lean")
    t0 = time.time()
    p = subprocess.run([os.path.join(BIN, "EquivCheck"), a, b, *flags, "--prove", "--emit", lean,
                        "--json", js], cwd=ROOT, capture_output=True, text=True)
    dt = time.time() - t0
    try:
        rep = json.load(open(js))
    except Exception:
        rep = {"verdict": "error", "stderr": p.stderr[-2000:], "stdout": p.stdout[-2000:]}
    return rep, dt, p


def run(path):
    p = subprocess.run([os.path.join(BIN, "MipsRun"), path], capture_output=True, text=True)
    return json.loads(p.stdout)


def sample_inputs(flags, n, rng):
    ins = re.findall(r"--in\s+\$?(\w+):(\S+)", " ".join(flags))
    mem = re.findall(r"--mem-in\s+(\S+)", " ".join(flags))
    edges = [0, 1, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 2, 255, 256]
    out = []
    for k in range(n):
        regs = {r: rng.getrandbits(32) for r in REGS[1:] if r not in ("sp",)}
        for r, ty in ins:
            r = peephole.reg(r)
            m = re.match(r"([iu])32\[(-?\d+),(-?\d+)\]", ty)
            if m:
                lo, hi = int(m.group(2)), int(m.group(3))
                v = [lo, hi][k] if k < 2 else rng.randint(lo, min(hi, lo + 1000) if k % 2 else hi)
                regs[r] = v & 0xFFFFFFFF
            elif ty == "nz":
                regs[r] = rng.getrandbits(32) or 1
            else:
                regs[r] = edges[k] if k < len(edges) else rng.getrandbits(32)
        words = {}
        for spec in mem:
            base, nw = spec.split(":")[:2]
            base = int(base, 0)
            for i in range(int(nw)):
                w = 0
                for byte in range(4):
                    w |= (0 if rng.random() < 0.15 else rng.randint(1, 255)) << (8 * byte)
                words[base + 4 * i] = w
        out.append((regs, words))
    return out


def with_prelude(src, regs, words, only_prelude=False):
    pre = []
    for a, w in words.items():
        pre += [f"    li $v1, {a:#x}", f"    li $t0, {w:#x}", "    sw $t0, 0($v1)"]
    for r, v in regs.items():
        pre.append(f"    li ${r}, {v:#x}")
    lines = src.splitlines()
    i = next(k for k, l in enumerate(lines) if l.strip().startswith(".text"))
    body = ["    li $v0, 10", "    syscall"] if only_prelude else lines[i + 1:]
    return "\n".join(lines[:i + 1] + pre + body) + "\n"


def measure(a_src, b_src, samples, work, scratch):
    steps_a, steps_b, diffs = [], [], []
    for k, (regs, words) in enumerate(samples):
        res = {}
        p = os.path.join(work, "pre.asm")
        open(p, "w").write(with_prelude(a_src, regs, words, True))
        base = run(p)["steps"] - 2
        for tag, src in (("A", a_src), ("B", b_src)):
            p = os.path.join(work, f"run{tag}.asm")
            open(p, "w").write(with_prelude(src, regs, words))
            res[tag] = run(p)
        steps_a.append(res["A"]["steps"] - base)
        steps_b.append(res["B"]["steps"] - base)

        def view(d):
            g = d["final"]["gpr"]
            regs_v = {REGS[i]: g[i] for i in range(32) if REGS[i] not in scratch}
            mem = {a: w for a, w in d["memory"] if a >= 0x10000000}
            h = d["halt"]
            return {"halt": h, "regs": regs_v, "mem": mem}
        va, vb = view(res["A"]), view(res["B"])
        if va != vb:
            dd = {k2: (va[k2], vb[k2]) for k2 in va if va[k2] != vb[k2]}
            if "regs" in dd:
                dd["regs"] = {r: (va["regs"][r], vb["regs"][r]) for r in va["regs"] if va["regs"][r] != vb["regs"][r]}
            diffs.append({"sample": k, "diff": dd})
    return steps_a, steps_b, diffs


def size(path):
    d = run(path)
    return sum(1 for a, _ in d["image"] if a < 0x10000000)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="strict")
    ap.add_argument("--observe", default="default", choices=["default", "strict"])
    ap.add_argument("--only")
    ap.add_argument("--samples", type=int, default=24)
    ap.add_argument("--opt-flags", default="")
    ap.add_argument("--corpus", default=os.path.join(ROOT, "tests", "peephole"))
    ap.add_argument("--work", required=True)
    ap.add_argument("--json")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    rows = []
    for f in sorted(os.listdir(a.corpus)):
        if not f.endswith(".asm") or (a.only and f[:-4] != a.only):
            continue
        name = f[:-4]
        A = os.path.join(a.corpus, f)
        B = os.path.join(a.work, name + ".opt.asm")
        cmd = [sys.executable, os.path.join(os.path.dirname(__file__), "peephole.py"), A, "-o", B,
               "--mode", a.mode] + a.opt_flags.split()
        subprocess.run(cmd, check=True)
        a_src, b_src = open(A).read(), open(B).read()
        flags, scratch = header_flags(a_src)
        ef = strict_flags(flags, scratch) if a.observe == "strict" else flags
        rep, dt, _ = equivcheck(A, B, ef, a.work, name)
        verdict = rep.get("verdict")
        accepted = verdict == "proved_equivalent"
        rng = random.Random(7)
        sa, sb, diffs = measure(a_src, b_src, sample_inputs(flags, a.samples, rng), a.work, scratch)
        changes = [l for l in b_src.splitlines() if "optimized by" in l][0].split(":", 1)[1].strip()
        row = {"name": name, "verdict": verdict, "accepted": accepted, "check_s": round(dt, 1),
               "steps_A": sum(sa) / len(sa), "steps_B": sum(sb) / len(sb),
               "size_A": size(A), "size_B": size(B), "dyn_strict_diffs": len(diffs),
               "first_dyn_diff": diffs[0] if diffs else None, "changes": changes,
               "open_goals": len(rep.get("proved", {}).get("open_goals", []) or []),
               "proved_status": rep.get("proved", {}).get("status", "")[:120],
               "tested_diffs": len(rep.get("tested", {}).get("differences", [])),
               "stat_diffs": len(rep.get("statistical", {}).get("differences", []))}
        if not accepted:
            row["kept"] = "original"
        rows.append(row)
        print(f"{name:10} {verdict:22} acc={accepted!s:5} t={dt:6.1f}s steps {row['steps_A']:6.1f}->"
              f"{row['steps_B'] if accepted else row['steps_A']:6.1f} (cand {row['steps_B']:.1f}) "
              f"size {row['size_A']}->{row['size_B'] if accepted else row['size_A']} dyn={len(diffs)} "
              f"goals={row['open_goals']}", flush=True)
    if a.json:
        json.dump(rows, open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
