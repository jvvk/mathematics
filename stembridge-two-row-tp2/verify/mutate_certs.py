"""Mutation harness for both certificate checkers.

    python3 -I mutate_certs.py            writes mutation_results.md; exit 0 iff every control is ACCEPTED and
                                          every mutant is REJECTED (a clean nonzero exit with a REJECTED line)

Outcome classes: ACCEPTED (exit 0 and a VERIFIED line), REJECTED (exit 1 and a REJECTED line), TIMEOUT,
CRASH (any other exit status, signal, or missing verdict line). A crash or timeout never counts as a rejection.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIMEOUT = 600


def classify(cmd: list[str], cwd: Path = HERE) -> str:
    try:
        r = subprocess.run(
            cmd, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    out = r.stdout
    if r.returncode == 0 and "VERIFIED" in out:
        return "ACCEPTED"
    if r.returncode == 1 and "REJECTED" in out:
        return "REJECTED"
    if r.returncode == 2 and "refusing" in out:
        return "REFUSED"
    return f"CRASH(rc={r.returncode})"


def checkers(
    a: int, b: int, path: Path, pydir: Path = HERE, cbin: str = "./verify"
) -> dict[str, str]:
    return {
        "C": classify([cbin, str(a), str(b), str(path)]),
        "python": classify(
            [
                sys.executable,
                "-I",
                str(pydir / "verify_stream.py"),
                str(a),
                str(b),
                str(path),
            ]
        ),
    }


def mutants(lines: list[str]) -> dict[str, list[str]]:
    fl = [
        i for i, l in enumerate(lines) if l.startswith("F ") and int(l.split()[1]) >= 2
    ]
    sp = [i for i, l in enumerate(lines) if l.startswith("S ")]
    i = fl[len(fl) // 2]
    out = {}
    m = lines[:]
    p, r, c = m[i + 1].split()
    m[i + 1] = f"{p} {r} {int(c) + 1}"
    out["mass + 1"] = m
    m = lines[:]
    p, r, c = m[i + 1].split()
    m[i + 1] = f"{p} {r} {int(c) - 1}"
    out["mass - 1"] = m
    m = lines[:]
    k = int(m[i].split()[1])
    m[i] = f"F {k - 1}"
    del m[i + 1]
    out["drop a triple"] = m
    m = lines[:]
    p, r, c = m[i + 1].split()
    m[i + 1] = f"{r} {p} {c}"
    out["swap positive/negative"] = m
    j = sp[min(3, len(sp) - 1)]
    v = int(lines[j].split()[1])
    m = lines[:]
    m[j] = f"S {(v + 1) % 100}"
    out["change split variable"] = m
    m = lines[:-1]
    out["truncate last line"] = m
    m = lines + ["N"]
    out["trailing node"] = m
    f0 = fl[0]
    k0 = int(lines[f0].split()[1])
    m = lines[:]
    m[f0] = "N"
    del m[f0 + 1 : f0 + 1 + k0]
    out["cancellation leaf -> N"] = m
    return out


def main() -> int:
    rows, ok = [], True
    for a, b, name in [(3, 2, "c32h1.txt"), (5, 2, "c52.txt")]:
        path = HERE / name
        res = checkers(a, b, path)
        rows.append((f"({a},{b})", "control: unmodified", res))
        ok &= all(v == "ACCEPTED" for v in res.values())
        lines = path.read_text().splitlines()
        with tempfile.TemporaryDirectory() as td:
            for tag, m in mutants(lines).items():
                mp = Path(td) / "mut.txt"
                mp.write_text("\n".join(m) + "\n")
                res = checkers(a, b, mp)
                rows.append((f"({a},{b})", tag, res))
                ok &= all(v == "REJECTED" for v in res.values())
        # false root: n-cycle coefficient -(n+1) in both checkers, valid certificate unchanged
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for fname in ("verify_stream.py", "finite_proof.py"):
                shutil.copy(HERE / fname, tdp / fname)
            src = (
                (tdp / "finite_proof.py")
                .read_text()
                .replace("else -n if typ==(n,)", "else -(n+1) if typ==(n,)")
            )
            assert "-(n+1)" in src
            (tdp / "finite_proof.py").write_text(src)
            csrc = (
                (HERE / "verify.c")
                .read_text()
                .replace("if (cyc == 1) c = -(Z)nn;", "if (cyc == 1) c = -(Z)(nn + 1);")
            )
            (tdp / "verify_mut.c").write_text(csrc)
            subprocess.run(
                ["cc", "-O2", "-o", str(tdp / "verify_mut"), str(tdp / "verify_mut.c")],
                check=True,
            )
            res = checkers(a, b, path, pydir=tdp, cbin=str(tdp / "verify_mut"))
            rows.append((f"({a},{b})", "false root: -(n+1) on n-cycles", res))
            ok &= all(v == "REJECTED" for v in res.values())
        r = subprocess.run(
            [
                sys.executable,
                "-O",
                str(HERE / "verify_stream.py"),
                str(a),
                str(b),
                str(path),
            ],
            capture_output=True,
            text=True,
        )
        rows.append(
            (
                f"({a},{b})",
                "python -O (asserts off)",
                {"python": "REFUSED" if r.returncode == 2 else f"rc={r.returncode}"},
            )
        )
        ok &= r.returncode == 2
    with open(HERE / "mutation_results.md", "w") as f:
        f.write(
            "# Mutation results (mutate_certs.py)\n\nExpected: controls ACCEPTED by both checkers; every mutant "
            "REJECTED by both (timeouts and crashes count as failures); python -O REFUSED.\n\n"
        )
        f.write(
            "| shape | mutation | C checker | Python checker |\n|---|---|---|---|\n"
        )
        for shape, tag, res in rows:
            f.write(
                f"| {shape} | {tag} | {res.get('C', '-')} | {res.get('python', '-')} |\n"
            )
        f.write(f"\nOverall: {'PASS' if ok else 'FAIL'}\n")
    print(open(HERE / "mutation_results.md").read())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
