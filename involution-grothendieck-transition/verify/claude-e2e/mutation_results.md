# Mutation results (2026-12-07)

Runner: `mutate.py` (copy mode: each mutant is a copy `e2eMut.py`; the untouched `e2e.py` is the control).

## mutants_sets.toml (`e2e.py sets 6`)
control passes: e2e.py
rejected: tau table row 4 gives the arcs of row 6 (exit 1, marker 'FAIL': FAIL far plus TD (all-desc or one desc) ((3, 6, 1, 5, 4, 2), 5, 1, 3))
rejected: Thm 10.3 with R_G in place of R_H (exit 1, marker 'FAIL': FAIL Thm 9.3 R(w) = R_H u J ((1, 2, 3, 6, 5, 4), 4))
rejected: Lemma 3.4 table: TD and TDb exchanged (exit 1, marker 'FAIL': FAIL adj d marked minus TD ((1, 2, 3, 6, 5, 4), 4, 4, 6))
rejected: Lemma 10.1: H = {g(d) < b} (exit 1, marker 'FAIL': FAIL Lemma 9.1 H = {g(d) > b} ((1, 2, 3, 6, 5, 4), 4))
rejected: Thm 10.6 with R_G in place of R_H (exit 1, marker 'FAIL': FAIL Thm 9.6 b1 ((1, 2, 3, 6, 5, 4), 4))
5/5 mutants rejected, all controls pass

## mutants_poly.toml (`e2e.py poly 5`)
control passes: e2e.py
rejected: plus side weighted by beta^(l_inv(v) - l_inv(y) - 1) (exit 1, marker 'FAIL': FAIL (1, 2, 3, 4, 5) 1 1)
rejected: factor 1 + beta (x_j + x_k) in place of 1 + beta (x_j (+) x_k) (exit 1, marker 'FAIL': FAIL (1, 2, 4, 3, 5) 3 4)
2/2 mutants rejected, all controls pass

Labels printed by e2e.py use the working-proof numbering (Thm 9.3 = paper Thm 10.3, and so on; see the docstring).
