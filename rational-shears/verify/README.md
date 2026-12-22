# Verification for "Rational shears that do not generate free semigroups"

Python 3.11+, standard library only. Every script exits 0 on success and nonzero on any failure.

| Command | Checks | Time |
|---|---|---|
| `python3 -I verify_3q.py` | Section 4: rebuilds every numerator-3 relation from the path table and multiplies it out exactly, all q <= 3000 prime to 3 | < 1 s |
| `python3 -I verify_p3_8.py data/p3-8` | Section 5, numerators 3..8: every explicit relation (all coprime p < q <= 225), every family identity (evaluation at u = 0..Delta), positivity, gcd(q0, M) = 1, pairwise CRT disjointness, exact density sum per unit class mod p^2 | ~10 s |
| `python3 -I verify_p9_12.py data/p9-12` | Section 5, numerators 9..12: every explicit and extra relation, every family identity and positivity, then coverage prime by prime up to 10^6 | ~25 s |

`verify_p9_12.py` does not check the partition or density of the classes beyond 10^6 (`uncovered.txt`); Theorem B
asserts complete coverage only through 10^6 for these numerators. The partition beyond 10^6, which the paper reports,
is checked only by the certificate author's audits, kept in `data/p3-8/audit.py` and `data/p9-12/audit.py`.

## Data (`data/`)
- `finite.txt`: lines `p q x1 ... xm`, a relation A^x1 B^x2 ... = B^xm A^x(m-1) ... at lambda = p/q.
- `families.jsonl.gz`: lines `[p, q0, M, C1, ..., Cm]`; q = q0 + M u and x_i(u) = sum_j C_i[j] binom(u, j), u >= 0.
- `extra.txt.gz` (p9-12): explicit relations for the primes up to 10^6 in classes the families leave open.
- `uncovered.txt` (p9-12): lines `p x M`, the residue classes of primes above 10^6 not covered.

## Mutation suite (`mutants/`)
```
set -e
sh mutants/prepare.sh
for s in table3q finite38 families38 finite912 extra912 families912; do
  python3 -I mutate.py mutants/$s.toml || exit 1; done
```
`mutate.py` is the house mutation runner. A rejection needs exit 1 and the checker's own failure line; a crash,
timeout or Python exception counts as a failed suite. Result (2026-12-22, `mutants/mutation-run.txt`, logs in
`mutants/logs/`): 18 mutants (14 in the certificates, 3 in the Section 4 path table, 1 in
the 3/4 relation), all rejected, all controls pass. Each rejection needs the checker's final `FAIL (n)` line and exit 1;
the suites do not require a diagnostic specific to each mutant.
