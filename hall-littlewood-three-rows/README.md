# A proof of Bhattacharya's positivity conjecture for Hall–Littlewood transition coefficients, and unimodality for hooks

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three panels: Jing's row-insertion operator B_1 sends Q'_(3) to Q'_(1,3) with a coefficient t-1 (not positive); the modified operator C_m inserts a long row and then deletes boxes, which is positive by a Pieri rule; the correction series (1-x)(1-tx)/(1-qx) = 1 + 0x + t x^2 + t(1+t) x^3 + ... at q = t+1"></p>

<p align="center"><b>Changing the Hall–Littlewood parameter from t to t+1 is a positive operation, for every shape. Insert rows one at a time with an operator that first adds a long row and then deletes boxes; that operator is positive, and the price of using it is a correction series whose x-coefficient is q − 1 − t, which vanishes exactly on the line q = t + 1.</b><br><sub>Bhattacharya, Dai, Hou and Tong, Changing parameters in Hall–Littlewood functions, arXiv:2610.41155, Conjecture 1.2.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`b_{\lambda,\mu}(q,t)`$ be defined by $`Q'_\mu(q) = \sum_\lambda b_{\lambda,\mu}(q,t)\,Q'_\lambda(t)`$, the transition between modified Hall–Littlewood functions at two parameters. Bhattacharya conjectured (FPSAC 2022) that $`b_{\lambda,\mu}(t+1,t)`$ has nonnegative integer coefficients; Bhattacharya, Dai, Hou and Tong proved it for hooks, for λ₁ ≤ 2, for two-row μ, for μ = (n,k,1) and when $`K_{\lambda,\mu} = 1`$.

- **The conjecture holds for all λ, μ.** More generally $`Q'_a(t+1)`$ is $`\mathbb{Z}_{\ge 0}[t]`$-positive in the basis $`Q'_\lambda(t)`$ for every integer vector a, and $`b_{\lambda,\mu}(1+s+t,t) \in \mathbb{Z}_{\ge 0}[s,t]`$ (Theorem 1.2).
- **How.** The operator $`C_m = \sum_{s\ge0} B_{m+s} h_s^\perp`$ (Jing's row insertion after deleting s boxes) equals "insert a long first row, then apply $`h^\perp`$", so it is positive by the Pieri rule of Kirillov (1998; rediscovered by Konvalinka and Lauve). At q = t+1 Jing's operator factors as $`B^q(z) = C^t(z)A(z)`$, and commuting $`A`$ past later rows costs the series $`(1-x)(1-tx)/(1-qx) = 1 + 0\cdot x + \sum_{j\ge2} t(1+t)^{j-2}x^j`$. Induction on rows finishes.
- **A positive formula** (Corollary 3.4): a weighted count of root matrices with entries 0 or ≥ 2 and chains of partitions.
- **Also:** an explicit telescoping formula for columns with at most three rows (Section 4; this was version 1's main result), a sign-free first-row recursion (Theorem 5.1), positivity on the cone q ≥ t ≥ 1, and a proof that the cellwise product formulas known for hooks do not extend (Section 8).
- **Unimodality for hooks (new in v3, Section 7).** $`b_{\lambda,\mu}(t+1,t)`$ is unimodal for every hook λ (Theorem 7.1), half of the unimodality Bhattacharya also asked for. The main tool (Theorem 7.2): if W has nonnegative coefficients and all its roots on the unit circle, then W(1+t) is log-concave; so every Gaussian polynomial is log-concave at q = 1+t. A hook coefficient is a sum of such products; moment and operator bounds rule out a valley in degree ≥ 240, and the 46,866 residual polynomials of lower degree are checked exactly.

Preprint v3.1, 13 December 2026 (v3: 12 December 2026; v1 and v2: 2 December 2026); not peer reviewed; open problem solved (Bhattacharya's conjecture, arXiv:2610.41155 Conjecture 1.2). Version 3.1 adds a Lean formalisation of Lemma 7.4, Theorem 7.2 and Corollary 7.3 (`lean/`); the paper is unchanged. Version 3 adds Section 7 (unimodality for hooks) and corrected attributions after a referee pass (Lemma 3.1 is Kirillov's Pieri rule); version 2 proves the full conjecture; version 1 proved it for columns with at most three rows. Zenodo: [doi:10.5281/zenodo.25153381](https://doi.org/10.5281/zenodo.25153381), identical to this folder at the tag `hall-littlewood-three-rows-v3.1` (v3: [doi:10.5281/zenodo.25138349](https://doi.org/10.5281/zenodo.25138349); v2: [doi:10.5281/zenodo.24762845](https://doi.org/10.5281/zenodo.24762845); v1: [doi:10.5281/zenodo.24756560](https://doi.org/10.5281/zenodo.24756560)). Hexagon: [2612.02597](https://hexagonmath.org/2612.02597). Lemma 7.4, Theorem 7.2 and Corollary 7.3 are formalised in Lean; the rest of the paper is not.

AI use: Codex (OpenAI) found the proof of the main theorem (re-deriving the Pieri rule of Lemma 3.1, which is known), the three-row formula and the cone positivity; Claude Fable (Anthropic) found the first-row recursion and the examples of Section 8, and checked the main proof independently with its own code; Claude (Anthropic) led the work, checked every proof line by line and wrote an independent implementation of the recursion. The exact data come from a charge-statistic program written by a Claude agent. In Section 7, Codex found Theorem 7.2, Lemma 7.4 and the proof of Proposition 7.7, and Claude Fable the derivation of the hook formula (Proposition 7.5, a restatement of BDHT §6.2); Claude checked these proofs, re-derived Lemma 7.4 and the bounds, and wrote its own program for the finite computation. Claude wrote the Lean formalisation (v3.1), including a shorter proof of Lemma 7.4 by a three-term recurrence; Codex checked the Lean statements against the paper and the new proof of Lemma 7.4. The author is responsible for the content.

## Contents

- `paper/main.tex`, `paper/main.pdf`: the preprint.
- `verify/compute/`: exact b_{λ,μ}(t+1,t) for |μ| ≤ 15 from the charge statistic (`hl.py`, `run.py`), with
  `validate.py` running 17 checks against formulas and examples of arXiv:2610.41155 (each check's size range is in
  `validation.txt`, mostly n ≤ 12). Data in `verify/compute/data/`.
- `verify/lead_r4/recheck_recursion.py`: implements recursion (11) of the paper literally, with formula (10) for
  the operator C and g_j = t(1+t)^(j-2) as its only inputs (no Kostka data, no straightening), and compares with the
  data. Standard library only.
- `verify/codex_r4/positive_recursion.py`: a second implementation by Codex that combines (11) with straightening at
  parameter q and (10); it asserts nonnegativity of each grouped suffix expansion and each final column, and compares
  each final column with the data. `pieri_audit.py` checks the Gaussian
  inversion behind Lemma 3.1 without Kostka data.
- `verify/codex_r3/three_rows.py`: compares the three-row formula (17) with the data for all three-part columns.
- `verify/fable_r3/rowrem.py`: checks Theorem 5.1, using an independent Kostant-plus-straightening engine, `eng.py`,
  for the integer-vector cases.
- `verify/mutate_checks.py`: plants nine wrong formulas in the four check scripts and confirms each is rejected;
  results in `verify/mutation_results.md`.
- `verify/unimodal_v3/` (new in v3, Section 7): `residuals_finite.py` (the finite part of Proposition 7.7: every
  residual polynomial of degree ≤ 239 that the proof needs, exact, with coverage counts and a digest of the rows),
  `codex_finite.py` (an independent second implementation by Codex for u, k ≥ 2; must print the same digest),
  `table_exact.py` (the table of Section 7 and every numerical step that uses it, in exact rationals),
  `hook_formula.py` (Proposition 7.5 against the exact data), `hook_logconcave.py` (Remark 7.11), `circle_tests.py`
  (falsification tests for Theorem 7.2 and Lemma 7.4), `mutants.toml` with the shared runner `mutate.py` (18 planted
  wrong formulas; a mutant counts as rejected only on a nonzero exit with the marker VALIDATION FAILED or an
  AssertionError, and a timeout or crash counts as inconclusive, which fails the suite). Recorded outputs `*.out`
  and `mutation_results.txt`.
- `lean/` (new in v3.1): Lean 4 proofs of Lemma 7.4, Theorem 7.2 and Corollary 7.3, with no `sorry` and only
  the standard axioms; `lean/README.md` maps each result to its Lean name and lists the mutation tests.
- `LEDGER.md`: the working ledger (claims, who proved them, what was checked).

## What is machine-checked

| Check | Script | Range |
|---|---|---|
| Recursion (11) with (10) reproduces every b(t+1,t), all nonnegative | `lead_r4/recheck_recursion.py` | all pairs, \|μ\| ≤ 14 (41,073 pairs) |
| Recursion (11) with q-straightening reproduces every b(t+1,t); grouped suffix expansions and final columns nonnegative | `codex_r4/positive_recursion.py` | all 683 columns, \|μ\| ≤ 15 (72,049 entries) |
| Gaussian inversion behind Lemma 3.1 | `codex_r4/pieri_audit.py` | 43,316 entries |
| Three-row formula (17) = exact data | `codex_r3/three_rows.py` | all three-part μ, \|μ\| ≤ 15 (9,173 entries) |
| Theorem 5.1 at q = t+1 vs exact data and vs a Kostant engine | `fable_r3/rowrem.py 8` | 337 pairs; 546 integer-vector comparisons |
| Data code vs the source paper | `compute/validate.py` | 17 checks (mostly n ≤ 12) |
| The checks can fail | `mutate_checks.py` | 9 planted wrong formulas, each must print VALIDATION FAILED and exit 1 |
| Every residual F (45,762) and G (1,104) of degree ≤ 239 is unimodal with positive coefficients; G_(1,k) closed form | `unimodal_v3/residuals_finite.py` | exact, D ≤ 239 (3 s) |
| Second implementation agrees row for row (SHA-256 c88a5747…) | `unimodal_v3/codex_finite.py` | u, k ≥ 2: 866 + 17,112 polynomials |
| Table of Section 7 and the inequalities that use it | `unimodal_v3/table_exact.py` | 5 rows, exact rationals |
| Proposition 7.5 (hook formula) = exact data | `unimodal_v3/hook_formula.py` | all 7,806 hook pairs, \|μ\| ≤ 15 |
| Remark 7.11: hook coefficients log-concave | `unimodal_v3/hook_logconcave.py` | 253,344 nonzero coefficients, n ≤ 30 |
| Theorem 7.2 and Lemma 7.4 (falsification tests) | `unimodal_v3/circle_tests.py` | 4,030 random W; m ≤ 60 coefficient structure; m ≤ 30 threshold |
| The Section 7 checks can fail | `unimodal_v3/mutate.py mutants.toml` | 18 planted wrong formulas, all rejected |
| Lemma 7.4, Theorem 7.2, Corollary 7.3 (Lean) | `lean/` | all `m`, `W`, `N`, `k`; axioms propext, Classical.choice, Quot.sound |
| The Lean statements can fail | `lean/scripts/` | 11 false statements and 4 false definitions, all rejected |

Not machine-checked: every proof in the paper other than those of Lemma 7.4, Theorem 7.2 and Corollary 7.3. The proof of Theorem 1.2 was checked step by
step by the lead model and, independently, by Claude Fable with its own implementation (b(t+1,t) for |μ| ≤ 11;
that code is not part of this archive). `fable_r3/cm_positive.py` confirms Lemma 3.2 (C_m positive) on 465 cases
(|λ| ≤ 7, −|λ| ≤ m ≤ 4) with the independent engine `fable_r3/eng.py`; output in `fable_r3/cm_positive.out`. In Section 7, Lemma 7.4, Theorem 7.2 and Corollary 7.3 are proved in Lean, and the finite part of Proposition 7.7
(degree ≤ 239) is a machine check; the reduction and the bounds for degree ≥ 240 are proved by hand, each checked step
by step by a model other than its author.

## Reproduce

Requires Python 3.12 or later and `python-flint` (tested with 0.9.0). From `verify/`, in bash or zsh:

```
python3 -I lead_r4/recheck_recursion.py compute/data 14   # expect: RECHECK PASSED (about 5 minutes; 12 takes 15 s)
python3 -I codex_r4/positive_recursion.py                 # expect: TOTAL ... 'mismatches': 0 (about 1 minute)
python3 -I codex_r4/pieri_audit.py                        # expect: entries= 43316 mismatches=0
python3 -I codex_r3/three_rows.py                         # expect: mismatches 0, negative 0 (9,173 entries)
python3 -I fable_r3/rowrem.py 8                           # expect: ALL R1/R2 CHECKS PASS
python3 -I fable_r3/cm_positive.py                        # expect: C_m cases 465 negative 0
python3 -I mutate_checks.py                               # expect: Overall: PASS
cd unimodal_v3
python3 -I residuals_finite.py      # expect: F cases 45762, G cases 1104 ... ALL PASS (a few seconds)
python3 -I codex_finite.py          # expect: ... column 866 noncolumn 17112 failures 0, digest c88a5747...
python3 -I table_exact.py           # expect: ALL PASS
python3 -I hook_formula.py          # expect: total pairs 7806, mismatches 0 ... ALL PASS
python3 -I hook_logconcave.py       # expect: 253344 nonzero hook coefficients ... ALL PASS
python3 -I circle_tests.py          # expect: ALL PASS (about 10 s)
python3 -I mutate.py mutants.toml   # expect: 18/18 mutants rejected, all controls pass (about 2 minutes)
```

The Lean proofs (Lean 4.36.0 with Mathlib v4.36.0, fetched by `lake`), from `lean/`:

```
lake exe cache get && lake build LeanProofs     # expect: Build completed successfully
lake env lean CheckClaims.lean                  # expect: three results, axioms propext, Classical.choice, Quot.sound
```

Recorded outputs: `verify/lead_r4/recheck_output.txt`, `verify/codex_r4/positive_validation.txt`,
`verify/three_rows.out`, `verify/rowrem.out`, `verify/mutation_results.md`. To regenerate the data, run
`python3 run.py N` in `verify/compute/` (without `-I`, so that it finds `hl.py`) for each N (the largest N take hours).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
