# Verification

Success means the last non-empty line printed is `ALL CHECKS PASSED` (and exit status 0). A `FAIL` line (exit 1), an `ERROR` line (exit 2, an unexpected exception in `recheck.py`) or a missing sentinel is a failure; check the sentinel, not only the exit status, since `gp` can exit 0 after a parse error. `recheck.py` refuses to run under `python -O`, which would strip its assertions. The mutation runner needs Python 3.11 or later (`tomllib`); it counts a mutant as rejected only on exit 1 with a deliberate `FAIL` line, and each suite's control passes only when the checker exits 0 and its last non-empty line is `ALL CHECKS PASSED` (shell command substitution drops trailing blank lines). `sh check.sh` runs both checkers and applies the same test to each.

| Command | Checks | Time |
|---|---|---|
| `gp -q certificate.gp` | E: y² + y = x³ − 1 has conductor 243, no torsion, rank bounds [1, 1], and (1, 0) saturated at primes ≤ 1000; the map [U:V:W] = [y+2 : 1−y : x] to u³ + v³ = 9, its inverse, and negation = swap, for nP, n ≤ 60; the denominators W_n and positive indices; a primitive prime in every W_n, 2 ≤ n ≤ 60 (not 3 for n > 3); the divisor-method count against brute force for N ≤ 10⁵; r(9D_k³) = r(9(3D_k)³) = k for k ≤ 3 | ~2 s |
| `python3 -I recheck.py` | the same multiples by the chord-and-tangent law on u³ + v³ = 9 (no Weierstrass model, no PARI), with its own factoring; positive indices and primitive primes for n ≤ 60; the k ≤ 3 counts, with the representations equal to the scaled points; Lemma 2 against brute force for every d ≤ 400; no N ≡ 3 (mod 9) is a sum of two cubes | ~2 s |
| `python3 -I mutate.py mutants/recheck.toml` | 6 planted errors in `recheck.py`, each must make it fail | ~10 s |
| `python3 -I mutate.py mutants/certificate.toml` | 6 planted errors in `certificate.gp`, each must make it fail | ~15 s |

The mutants are stronger, false claims: positive indices 1, 6, 8, 12; a count of k + 1; D_k built from the first k multiples regardless of sign; Lemma 2 counted over all multiples; the primitive prime never 3 from n = 3 on; N ≡ 2 (mod 9) never a sum of two cubes; rank 2; and the generator mapping to (1, 2). `mutants/mutation-run.txt` holds the last run.
