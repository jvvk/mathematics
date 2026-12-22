# Verification

Success means the last non-empty line printed is `ALL CHECKS PASSED` (and exit status 0). A `FAIL` line (exit 1), an `ERROR` line (exit 2, an unexpected exception in `recheck.py`) or a missing sentinel is a failure; check the sentinel, not only the exit status, since `gp` can exit 0 after a parse error. `recheck.py` refuses to run under `python -O`, which would strip its assertions. The mutation runner needs Python 3.11 or later (`tomllib`); it counts a mutant as rejected only on exit 1 with a deliberate `FAIL` line, and each suite's control passes only when the checker exits 0 and its last non-empty line is `ALL CHECKS PASSED` (shell command substitution drops trailing blank lines). `sh check.sh` runs both checkers and applies the same test to each.

| Command | Checks | Time |
|---|---|---|
| `gp -q certificate.gp` | y² = x³ − 36x is minimal, conductor 576, torsion (ℤ/2)², rank bounds [1, 1]; x(P − T) ∈ {−3, 12, −2, 18}, none a square; the integral x in [−6, 0] on the curve are −6, −3, −2, 0; P + (6, 0) = (−2, −8); Q = 2P and x(mQ) = x(2mP), D_m even, for m ≤ 60; a primitive divisor of every D_m, 2 ≤ m ≤ 60, and the primes 5, 3, 1151, 13 for m = 2..5; the primitive part of D_m divides D_n exactly when m \| n (m ≤ 30, n ≤ 60); e_m \| e_n ⇔ m \| n (m, n ≤ 40) | < 1 s |
| `python3 -I recheck.py` | the group law on y² = x³ − 36x (own code); the triangle of each mQ has area 6; the least integer scaling it to integer sides equals D_m/2 (m ≤ 60); T(6e_n²) = τ(n) for n ≤ 6 from Euclid's parametrisation, and the triangles found are the scaled triangles of mQ, m \| n; the Euclid count equals a brute force over legs for every N ≤ 5000, and every such area is a multiple of 6 | ~3 min (n = 6 dominates); `--quick` stops at n = 5, ~1 s |
| `python3 -I mutate.py mutants/recheck.toml` | 5 planted errors in `recheck.py` (run with `--quick`) | ~5 s |
| `python3 -I mutate.py mutants/certificate.toml` | 6 planted errors in `certificate.gp` | ~5 s |

The mutants are stronger, false claims: T(6e_n²) = τ(n) + 1; e_n = D_n; the triangles are those of all m ≤ n; multiples of P instead of Q = 2P give the triangles; every area divisible by 12; rank 2; (−2, 8) not an integral point; Q = (25/4, 35/8); every D_m divisible by 4; 11 primitive for m = 5; e_m \| e_n ⇔ (m \| n and n ≤ 20). `mutants/mutation-run.txt` holds the last run.
