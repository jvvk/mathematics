"""Run every check in this folder and compare with Theorem 2 of the paper. Exits nonzero on any failure.

Usage: python3 run_all.py            (about two minutes; needs sympy only for the symbolic step)
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def U(n: int) -> int:
    return (n**3 - n) // 24 if n % 2 else (n**3 - 4 * n) // 24


def L(n: int) -> int:
    return (n - 1) // 2 if n % 2 else 2 * (n // 4)


def run(args: list[str], cwd: Path = HERE) -> str:
    print("$", " ".join(args), flush=True)
    out = subprocess.run([sys.executable, *args], cwd=cwd, capture_output=True, text=True, timeout=1800)
    if out.returncode != 0:
        sys.exit(f"FAILED ({out.returncode}): {' '.join(args)}\n{out.stdout}\n{out.stderr}")
    return out.stdout


def main() -> None:
    # 1. exhaustive least/most moves, n <= 15
    rows = [line.split() for line in run(["extremes.py", "15"]).splitlines() if line[:1].isdigit()]
    assert len(rows) == 15, rows
    for n, lo, hi, _ in rows:
        n, lo, hi = int(n), int(lo), int(hi)
        assert (lo, hi) == (L(n), U(n)), (n, lo, hi)
    print("extremes n <= 15: L and U match Theorem 2")
    # 2. game values (normal play), n <= 13: P for even n and n = 1, Section 5's Grundy values for odd n >= 3
    grundy_odd = {3: 1, 5: 3, 7: 1, 9: 3, 11: 8, 13: 4}
    seen = {}
    for line in run(["game.py", "13"]).splitlines():
        parts = line.split()
        if parts and parts[0].isdigit():
            seen[int(parts[0])] = int(parts[parts.index("grundy") + 1])
    assert sorted(seen) == list(range(1, 14)), seen
    for n, g in seen.items():
        assert g == (grundy_odd[n] if n % 2 and n > 1 else 0), (n, g)
    print("game n <= 13: Grundy values match Section 5")
    # 3. constructions (chip-firing odometer, reversed moves, minimal sequences), n <= 300
    assert "OK" in run(["verify_constructions.py", "300"])
    # 4. independent recheck (Codex; shares no code)
    ind = HERE / "independent"
    out = run(["independent_check.py", "exhaust", "14"], cwd=ind)   # n = 16 as in the paper: see the README
    rows = {}
    for line in out.splitlines():
        p = line.split()
        if len(p) == 7 and p[0].isdigit():
            rows[int(p[0])] = (int(p[4]), int(p[5]), int(p[6]))
    assert sorted(rows) == list(range(1, 15)), rows
    for n, (lo, hi, g) in rows.items():
        assert (lo, hi) == (L(n), U(n)), ("independent", n, lo, hi)
        assert g == (grundy_odd[n] if n % 2 and n > 1 else 0), ("independent game", n, g)
    assert "PASS" in run(["independent_check.py", "construct", "300"], cwd=ind)
    try:
        import sympy  # noqa: F401
    except ImportError:
        print("sympy not installed: symbolic step skipped")
    else:
        assert "symbolic identities: PASS" in run(["independent_check.py", "symbolic"], cwd=ind)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
