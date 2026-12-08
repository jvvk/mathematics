# Mutation results for bpd.py (2026-12-08)

Run: `python3 -I ../claude-e2e/mutate.py mutants_bpd.toml` (check: `bpd.py all 5`). Result: **9/9 mutants rejected, all
controls pass.** Each planted error is a wrong version of one statement of Sections 12-13 or of the definitions it
rests on.

| Mutant | Rejected by |
|---|---|
| Theorem 12.1 with v(q) < p | `FAIL decrease (1, 2, 3, 5, 4, 6) (1, 2, 3, 4, 5, 6)` |
| eta in Case C without swapping q', p' | `FAIL bij (4, 3, 2, 1, 5) ...` |
| Proposition 13.10 corner rule reversed | `FAIL base (1, 2, 4, 3, 5) (1, 2, 3, 4, 5)` |
| Theorem 13.9, second cycle anchored at q | `FAIL twostar (1, 2, 3, 5, 4) 4 5` |
| Theorem 13.9, second cycle uses only the first free rise of u | `FAIL twostar (1, 3, 2, 5, 4) 4 5` |
| Theorem 13.13, blank branch loses no blank | `FAIL bij (1, 2, 4, 3, 5) ...` |
| Theorem 13.15, upturn weight 1 + beta x_a | `FAIL poly (1, 5, 4, 3, 2)` |
| Theorem 13.15, beta exponent with l(z) for l_inv(z) | `FAIL poly (2, 1, 5, 4, 3)` (the unreduced example of the paper) |
| key read off without inflation | `FAIL base (1, 2, 4, 3, 5) (1, 3, 2, 4, 5)` |

First run, for the record: 5/9. Two mutants were inconclusive because `poly` mode did not print a `FAIL` line and one
mutant crashed the key routine instead of giving a wrong answer; `poly` now prints `FAIL poly z` and that mutant was
replaced. The beta-exponent mutant survived because the quick run checked polynomials only up to I_4, below the
first unreduced pipe dream; the quick run now checks I_5. A fourth mutant, taking J among the free rises of y into p
in place of those of u = y c_I^(q), survived at S_5 and at S_6 (5,400 cases): it gives the same set of products, so
it is an equivalent statement there, not a gap in the check. It was replaced by the first-free-rise mutant above.
