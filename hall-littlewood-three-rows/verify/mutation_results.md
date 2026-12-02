# Mutation results

| # | mutant | exit | verdict |
|---|---|---|---|
| control | codex_r3/three_rows.py unmodified | EXIT0 | ACCEPTED (ok) |
| control | fable_r3/rowrem.py unmodified | EXIT0 | ACCEPTED (ok) |
| 0 | codex_r3/three_rows.py: Kostant weight w_r = q^r instead of q^(r-1) | VALIDATION FAILED | REJECTED (ok) |
| 1 | codex_r3/three_rows.py: grouped weight drops the middle root factor | VALIDATION FAILED | REJECTED (ok) |
| 2 | codex_r3/three_rows.py: straightening coefficient t^(l+1)-t^l instead of t^(l+1)-t^(l-1) | VALIDATION FAILED | REJECTED (ok) |
| 3 | fable_r3/rowrem.py: row-removal weight (1+t)^c instead of (1+t)^(c-1) | VALIDATION FAILED | REJECTED (ok) |
| 4 | fable_r3/rowrem.py: first-row recursion sums \|i\| = lambda_1 - mu_1 + 1 | VALIDATION FAILED | REJECTED (ok) |

Overall: PASS
