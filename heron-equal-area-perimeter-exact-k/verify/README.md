# Verification

Success means the last non-empty line printed is `ALL CHECKS PASSED` (and exit status 0). A `FAIL` line, a GP error diagnostic or a missing sentinel is a failure, since `gp` can exit 0 after a parse error; so the authoritative command is `sh check.sh`, which runs both checkers, applies this test to each, also fails on any GP error diagnostic, and prints `BOTH CHECKERS PASSED`. The mutation runner needs Python 3.11 or later (`tomllib`).

| Command | Checks | Time |
|---|---|---|
| `gp -q certificate.gp` | the map from C: 36xyz = (x+y+z)³ to E: Y² = X³ − 9X + 9 as a polynomial identity modulo C; conductor 324, minimality, torsion ℤ/3, rank bounds [1, 1], G = (−3, 3) not in 2E(ℚ); an interval for ĥ(G) from 256G and the generator search with bound 450 (shown large enough); the 3-isogeny to E′: y² = x³ − 189x − 999, Vélu's x-formula, G′ = (−8, 1) and x(φR) = 3 − 36e₂/s² modulo C; mG positive exactly for odd m ≤ 41, with least perimeter 12D_m; gcd(D_m, D_n) = D_gcd(m,n) for m, n ≤ 40; the height interval for G′ and the constants of Lemma 7; H(12D_n, 6D_n²) = τ(n) for odd n ≤ 9 and H(12·2^j, 6·4^j) = 1 for j ≤ 8 by direct count | ~1 s |
| `python3 -I recheck.py` | the multiples of G on the cubic C itself (own chord-and-tangent law, own Pollard rho; no Weierstrass model, no PARI): positivity for m ≤ 31; the least perimeter 2s with s/6 odd; least perimeters dividing each other exactly when m \| n, and strong divisibility, for odd m, n ≤ 31; all triangles of perimeter 12D_n and area 6D_n² for odd n ≤ 9, equal to the scaled Δ_m, m \| n; the count formula against brute force for every even P ≤ 2400; k = 1 for j ≤ 10; 16A² ≡ 3 (mod 4) for odd P ≤ 401 | ~10 s |
| `python3 -I mutate.py mutants/certificate.toml` | 9 planted errors in `certificate.gp`, each must make it fail | ~10 s |
| `python3 -I mutate.py mutants/recheck.toml` | 6 planted errors in `recheck.py`, each must make it fail | ~1 min |

The mutants are stronger, false claims: rank 2; torsion of order 6; G′ = (−8, −1); a count of τ(n) + 1; the false inequality 16.528/ĥ(G′) < 8; 57/49 dropped from the small-height list; least perimeter 6D_m; D_2 = 1; the D_n pairwise coprime; the even multiples as the triangles; least perimeter |x+y+z|; the triangles taken from all m ≤ n; a second triangle in the k = 1 family; and 16A² ≡ 1 (mod 4) for odd perimeters. `mutants/mutation-run.txt` holds the last run.
