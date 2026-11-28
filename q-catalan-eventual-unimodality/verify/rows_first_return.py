"""Independent recomputation (paper gate J4) of the Carlitz-Riordan rows b_n(j), n <= NMAX.

Method: first-return decomposition B_{n+1}(q) = sum_{k=0}^{n} q^k B_k(q) B_{n-k}(q), exact integer polynomials
(python-flint fmpz_poly). Shares no code with the route-8 area-word transfer that produced the stored rows.
For each n it checks: B_n(1) = Catalan(n), degree = n(n-1)/2, strict/weak unimodality, and records the mode(s).
Progress is appended to rows_first_return.jsonl (one line per n); `--status` prints done/total and findings.
A rerun recomputes from n = 0 (polynomials are not stored) and skips nothing; rows are cheap below n ~ 300.
"""
import json, sys, time
if sys.flags.optimize:
    sys.exit("run without -O: the checks are assertions")
from math import comb
from pathlib import Path
from flint import fmpz_poly

OUT = Path(__file__).with_name("rows_first_return.jsonl")
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 400


def check_row(n: int, coeffs: list[int]) -> dict:
    N = n * (n - 1) // 2
    assert len(coeffs) == N + 1, (n, len(coeffs))
    assert sum(coeffs) == comb(2 * n, n) // (n + 1), n
    assert all(c > 0 for c in coeffs), n
    m = max(coeffs)
    modes = [j for j, c in enumerate(coeffs) if c == m]
    flat_mid = all(coeffs[j] == m for j in range(modes[0], modes[-1] + 1))
    weak_up = all(coeffs[j] <= coeffs[j + 1] for j in range(modes[0]))
    strict_up = all(coeffs[j] < coeffs[j + 1] for j in range(modes[0]))
    down = all(coeffs[j] >= coeffs[j + 1] for j in range(modes[-1], N))
    return {"n": n, "N": N, "modes": modes, "unimodal": bool(weak_up and down and flat_mid),
            "strict_before_mode": bool(strict_up)}


def status() -> None:
    if not OUT.exists():
        print("no progress file"); return
    rows = [json.loads(l) for l in OUT.read_text().splitlines() if l.strip()]
    bad = [r["n"] for r in rows if not r["unimodal"]]
    weak = [r["n"] for r in rows if not r.get("strict_before_mode", True)]
    print(f"done {len(rows)}/{NMAX}; last n = {rows[-1]['n'] if rows else None}; non-unimodal: {bad or 'none'}; "
          f"not strictly increasing before mode: {weak or 'none'}")
    for r in rows:
        if r["n"] in (40, 64, 100, 200, 300, 400):
            print(f"  n={r['n']} modes={r['modes']} ({r['sec']:.1f}s)")


def main() -> None:
    OUT.write_text("")
    B = [fmpz_poly([1])]
    q = fmpz_poly([0, 1])
    t0 = time.time()
    for n in range(1, NMAX + 1):
        t = time.time()
        m = n - 1  # B_n = sum_{k=0}^{m} q^k B_k B_{m-k}
        acc = fmpz_poly([0])
        for k in range(m + 1):
            acc += (q ** k) * B[k] * B[m - k]
        B.append(acc)
        rec = check_row(n, [int(c) for c in acc.coeffs()])
        rec["sec"] = time.time() - t
        with OUT.open("a") as f:
            f.write(json.dumps(rec) + "\n")
    print(f"finished n <= {NMAX} in {time.time() - t0:.0f}s")
    status()
    rows = [json.loads(l) for l in OUT.read_text().splitlines() if l.strip()]
    if len(rows) != NMAX or not all(r["unimodal"] for r in rows):
        sys.exit("FAIL: a row is not unimodal or the run is incomplete")


if __name__ == "__main__":
    status() if "--status" in sys.argv else main()
