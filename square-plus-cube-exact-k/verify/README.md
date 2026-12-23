# Verification

Success means the last non-empty line printed is `ALL CHECKS PASSED` (and exit status 0). A `FAIL` line, a GP error diagnostic or a missing sentinel is a failure, since `gp` can exit 0 after a parse error; so the authoritative command is `sh check.sh`, which runs both checkers, applies this test to each, also fails on any GP error diagnostic, and prints `BOTH CHECKERS PASSED`. The mutation runner needs Python 3.11 or later (`tomllib`).

| Command | Checks | Time |
|---|---|---|
| `gp -q certificate.gp` | E: Y² = X³ + 2 minimal with conductor 1728, discriminant −1728, j = 0; trivial torsion; rank bounds [1, 1]; an interval 0.7545 < ĥ(P) < 0.7546 from 4096P, the search bound 60 shown large enough, and the search finding only X = −1 and 17/4 (±P, ±2P); D_1, D_2, D_3, D_6 = 1, 2, 21, 553350 and square denominators for m ≤ 60; gcd(D_m, D_n) = D_gcd(m,n) for m, n ≤ 60; the constants of the growth lemma and the threshold 9.03; X(mP) < 0 ⇔ mθ mod 1 ∈ (1/3, 2/3) for m ≤ 60, and X = 0 at 1/3, 2/3 and X = −2^(1/3) at 1/2; D_m increasing for m ≤ 60; r(2d⁶) against brute force for every d ≤ 200; the count for n ≤ 5; the two representations at n = 6; the first ternary digit of θ, and the digit counts and exact counts k for (k, p) = (1, 5), (2, 5), (3, 17), (4, 47) | ~12 s |
| `python3 -I recheck.py` | its own chord-and-tangent law in exact rationals (no PARI): D_m for m ≤ 40 and strong divisibility; D_m increasing; r(2d⁶) against brute force for every d ≤ 200; every representation of 2D_n⁶ for n = 6, 15, 45 (2, 2, 3 of them) built from the points and checked as x² + y³ = N; the counts k = 1..4 for n = 5, 15, 153, 1269 from the exact multiples | ~100 s |
| `python3 -I mutate.py mutants/certificate.toml` | 9 planted errors in `certificate.gp`, each must make it fail | ~2 min |
| `python3 -I mutate.py mutants/recheck.toml` | 6 planted errors in `recheck.py`, each must make it fail | ~12 min |

The mutants are stronger, false claims: rank 2; 17/4 dropped from the small-height list; the false inequality 6.81/ĥ(P) < 9; the arc (1/4, 3/4); every multiple counted, not only those with X < 0; three representations at n = 6; D_3 = 20; the D_n pairwise coprime (twice); a count of k + 1 (twice); r(2d⁶) one more than the formula; the arc X < 5 (so 2P counts); D_6 = 553351; and four representations at n = 45. `mutants/mutation-run.txt` holds the last run.
