# Mutation results

| # | mutant | exit | verdict |
|---|---|---|---|
| control | codex_r3/three_rows.py unmodified | EXIT0 | ACCEPTED (ok) |
| control | fable_r3/rowrem.py unmodified | EXIT0 | ACCEPTED (ok) |
| control | lead_r4/recheck_recursion.py unmodified | EXIT0 | ACCEPTED (ok) |
| control | codex_r4/positive_recursion.py unmodified | EXIT0 | ACCEPTED (ok) |
| 0 | codex_r3/three_rows.py: Kostant weight w_r = q^r instead of q^(r-1) | VALIDATION FAILED | REJECTED (ok) |
| 1 | codex_r3/three_rows.py: grouped weight drops the middle root factor | VALIDATION FAILED | REJECTED (ok) |
| 2 | codex_r3/three_rows.py: straightening coefficient t^(l+1)-t^l instead of t^(l+1)-t^(l-1) | VALIDATION FAILED | REJECTED (ok) |
| 3 | fable_r3/rowrem.py: row-removal weight (1+t)^c instead of (1+t)^(c-1) | VALIDATION FAILED | REJECTED (ok) |
| 4 | fable_r3/rowrem.py: first-row recursion sums \|i\| = lambda_1 - mu_1 + 1 | VALIDATION FAILED | REJECTED (ok) |
| 5 | lead_r4/recheck_recursion.py: correction weight g_j = t(1+2t)^(j-2) instead of t(1+t)^(j-2) | VALIDATION FAILED | REJECTED (ok) |
| 6 | lead_r4/recheck_recursion.py: operator C: exponent C(d+1,2) instead of C(d,2) | VALIDATION FAILED | REJECTED (ok) |
| 7 | codex_r4/positive_recursion.py: correction weight g_j = (1+t)^(j-2) (drops the factor t) | VALIDATION FAILED | REJECTED (ok) |
| 8 | codex_r4/positive_recursion.py: operator C: exponent C(d,2) instead of C(d+1,2) | VALIDATION FAILED | REJECTED (ok) |

Overall: PASS
