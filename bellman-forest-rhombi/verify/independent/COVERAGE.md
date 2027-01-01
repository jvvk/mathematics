# Coverage of the round-6 numerical inequalities by rh6_uniform.py

Reconciled 2027-01-01 against every `assert` in the round-6 scripts `constants.py` (63) and `counts.py` (15),
after the Codex fix check found two uncovered. Each line: Codex script line, then the claim(s) of
`rh6_uniform.py` that certify the report statement behind it, uniformly on a in [0, .085] where a appears.
Where our claim differs in form (true functions instead of Codex's polynomial bounds K, J, upper), it certifies
the statement the report uses, which is the weaker-or-equal one.

| constants.py | claim | constants.py | claim |
|---|---|---|---|
| 14 | X1 | 46 | P3 |
| 15 | X2, C2 | 47 | P4 (all u) |
| 17 | I1 | 48 | P6 (all u) |
| 18 | I3 | 49 | P5 (report states s/a > 8; Codex's .80 constant is not in the report) |
| 19 | I4 | 50 | P1 |
| 20 | I5 | 51 | P12 |
| 21 | I6 (exact coefficients) | 52 | P8 |
| 23 | X3, X4 | 53 | P11 |
| 24 | Z1 | 54 | P7 |
| 25 | X5, Z2 | 55 | P16, P7 |
| 26 | L2 | 56 | P17 |
| 27 | X6 | 57 | Q1 |
| 28 | L10 | 58 | Q3 |
| 29 | X7 | 59 | Q4 |
| 30 | L7 | 60 | Q5 |
| 31 | L8 | 61 | Q6, Q7 |
| 33 | C3, C4 | 62 | Q8 |
| 34 | C5 | 63 | Q9 |
| 35 | C6 | 64 | Q10 |
| 36 | C9, P7 (true cratio and k) | 65 | P13 |
| 37 | R1, R2, R3 | 66 | Q11 |
| 38 | R4, R5, R6 | 68 | K5 |
| 39 | C11 | 69 | X8 |
| 41 | C12 | 70 | K8 |
| 42 | C13 | 71 | K1 |
| 43 | C15 | 72 | K4 |
| 45 | L1 (the report's marginal bound itself) | 73 | K12, K13 |
| | | 74 | K12 |
| | | 75 | X9, X10 |
| | | 76 | X11 |
| | | 77 | X2, Q6 |
| | | 78 | X12, X13 |
| | | 79 | K15 |
| | | 80 | K9 |
| | | 81 | X14 |
| | | 82 | K10 |

| counts.py | claim |
|---|---|
| 10 | Z2 |
| 15, 16 | counts: U0_m(.5135, 0) < 0 and U0_m(.537, 0) > 0 |
| 17 | counts: U0_mm(m, 0) > 17 (closed form, series cross-check) |
| 18 | counts: U0_zz > 2.14 |
| 19 | counts: abs(U0_mz) < 4 (closed form) |
| 21-23 | counts: derivative bounds on a T_i and s (47744 leaves) |
| 24-28 | counts: the five arithmetic lines |
| 29 | X15 |

Besides these, the units `localize`, `charges` and `pressure` certify the report's cell and box claims on closed
cells (Codex's `localize.py`, `charges.py`, `pressure_check.py`), and `scalars` C7, C8, C10, C14, C16, C18,
L5, L6, P2, P9, P14, P15, K2, K3, K6, K16 certify report statements that Codex's scripts check inline.
Not covered by code: the analytic steps (checked by hand) and the global exclusions at the sample angles
(rerun, not re-certified).
