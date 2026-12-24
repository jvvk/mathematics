# Verification

Success means `sh check.sh` prints `ALL CHECKS PASS` and exits 0. It runs the four programs below and fails on a
missing sentinel or any `FAIL` line; it is the pass/fail authority. Each of the three PARI programs run alone also prints a `FAIL`
line and exits 1 on failure, including any PARI runtime error (`iferr` wrappers); `recheck.py` exits 1 with a `FAIL`
line on a wrong result and with a traceback on an unexpected error. The mutation runner needs Python 3.11 or later
(`tomllib`); it counts a mutant as rejected only on exit 1 with a line starting `FAIL`, and each suite's control must
pass first.

| Command | Checks | Time |
|---|---|---|
| `gp -q thue.gp` | Theorem 1: both forms of the quartic Thue equation (4) irreducible and solved with `thueinit(F, 1)` (unconditional); back-substitution; solution set y ∈ {1, 5}; brute force k ≤ 10⁶ | < 1 s |
| `echo 'verify(150)' \| gp -fq fast.gp` | Theorem 2: for each t ≤ 150 with t + 1 not a square and each L dividing 2t, conic (`qfsolve`, `qfparam`), descent, congruence filters, irreducibility, unconditional Thue solves, back-substitution; compares the result with Table 1 and prints `FAST PASS t <= 150` | ~6.5 min |
| `python3 -I recheck.py` | independent of PARI: direct search t ≤ 150, \|x\| ≤ 20000 gives exactly Table 1; t ≤ 3000, \|x\| ≤ 3000 gives t-numbers only for t ∈ {1, 2, 4, 5, 7, 9, 17, 77} | ~5 s |
| `python3 -I mutate.py mutants/thue.toml` | 3 planted errors in `thue.gp` | ~1 s |
| `python3 -I mutate.py mutants/recheck.toml` | 4 planted errors in `recheck.py` | ~3 s |
| `gp -q search.gp` | direct search beyond Table 1: no t-number for 150 < t ≤ 4·10⁵ with \|x\| ≤ 40 (control: the same test finds all of Table 1) | ~12 s |
| `python3 -I mutate.py mutants/fast.toml` | 7 planted errors in `fast.gp`, each run with `verify(80)` | ~3 min |

`checked.log` is the output of `verify(150)` (one line per t: solutions and the number of distinct Thue equations,
1338 in all). `certify.gp` has none of the congruence filters and no cache, so it solves every quartic that reaches c = 1;
`run(1,150)` gives the same rows for t ≤ 150 (logs in `certlog/`, about 25 min in all). Both programs test the degree and
irreducibility of every quartic before the local test modulo l, the only filter that uses its leading coefficient. PARI/GP 2.19.0 was used.

The planted errors: the solution set {1, 5, 29}; a wrong Thue form; a brute force that accepts only y = 1; L running
over divisors of t instead of 2t; only one sign of u; three over-strong filters (a local test that omits the slope at
infinity, the leading coefficient; a descent that drops the class (X′, lY′), only c = 1 among the divisors of D); Table 1 with y = 310 for t = 77 or without t = 17; a wrong
discriminant in the direct search; de Jonquières' six values as the expected list. One further over-strong filter was tried and survived: the local test
with exponent e = 1 still passes `verify(80)`, so Table 1 does not exercise that exponent; that filter is covered by the
agreement with `certify.gp` for t ≤ 150 and by the written argument.
