# Bhattacharya's Hall–Littlewood positivity conjecture for columns with at most three rows

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three boxes joined by arrows: the grouped Kostant terms with weight P(a,d), sorted in rows 2 and 3 to weights C_a(b,c), then sorted in rows 1 and 2 to the final coefficients; below, the telescoping of the single negative sign against the nondecreasing weights, and the example 3t^2+5t+3"></p>

<p align="center"><b>Changing the Hall–Littlewood parameter from t to t+1 is a positive operation for every column with at most three rows. Group the Kostant expansion by what moves into the first row and out of the last; the grouped weights are nondecreasing, the one negative sign in each straightening coefficient telescopes against them, and two sorting stages finish the job.</b><br><sub>Bhattacharya, Dai, Hou and Tong, Changing parameters in Hall–Littlewood functions, arXiv:2610.41155, Conjecture 1.2.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`b_{\lambda,\mu}(q,t)`$ be defined by $`Q'_\mu(q) = \sum_\lambda b_{\lambda,\mu}(q,t)\,Q'_\lambda(t)`$, the transition between modified Hall–Littlewood functions at two parameters. Bhattacharya conjectured that $`b_{\lambda,\mu}(t+1,t)`$ has nonnegative integer coefficients; Bhattacharya, Dai, Hou and Tong proved it for hooks, for λ₁ ≤ 2, for two-row μ and for μ = (n,k,1).

- **Three rows.** $`b_{\lambda,\mu}(t+1,t) \in \mathbb{Z}_{\ge 0}[t]`$ for every μ with at most three parts and every λ, with an explicit formula (equation (9) of the paper); for example $`b_{(4,2),(2,2,2)}(t+1,t) = 3t^2+5t+3`$.
- **First-row removal.** If $`\lambda_2<\mu_1`$, then $`b_{\lambda,\mu}`$ is a sum of $`b_{\lambda^-,\mu^- - i}`$ over vectors $`i`$ with $`|i| = \lambda_1-\mu_1`$, weighted by powers of 1+t at q = t+1. No signs.
- **Four rows.** Hence the conjecture for columns of length k implies it for length k+1 when $`\mu_1>\lambda_2`$ or $`\lambda_k>\mu_{k+1}`$; in particular for four-row μ in both regimes.
- **The cone.** $`b_{\lambda,\mu}(1+u+x,\,1+u) \in \mathbb{Z}_{\ge 0}[x,u]`$, and the conjecture is equivalent to positivity on the whole cone q ≥ t+1.

Preprint v1, 2 December 2026; not peer reviewed; new partial result (Bhattacharya's conjecture, arXiv:2610.41155 Conjecture 1.2, proved for all columns with at most three rows; open in general). Zenodo: [doi:10.5281/zenodo.24756560](https://doi.org/10.5281/zenodo.24756560), identical to this folder at the tag `hall-littlewood-three-rows-v1`. There is no Lean formalisation.

AI use: Codex (OpenAI) found the three-row theorem and its proof and the cone positivity; Claude Fable (Anthropic) found the first-row recursion, the reduction from integer vectors to partitions and the counterexamples of Section 6; Claude (Anthropic) led the work, found the complementation step of the four-row induction and checked every proof line by line. The exact data come from a charge-statistic program written by a Claude agent. The author is responsible for the content.

## Contents

- `paper/main.tex`, `paper/main.pdf`: the preprint.
- `verify/compute/`: exact b_{λ,μ}(t+1,t) for |μ| ≤ 15 from the charge statistic (`hl.py`, `run.py`), with
  `validate.py` running 17 checks against formulas and examples of arXiv:2610.41155 (each check's size range is in
  `validation.txt`, mostly n ≤ 12). Data in `verify/compute/data/`.
- `verify/codex_r3/three_rows.py`: compares formula (9) of the paper with the data for all three-part columns,
  |μ| ≤ 15. It does not use straightening; the data come from charge and matrix inversion.
- `verify/fable_r3/rowrem.py`: checks Theorem 1.4 (ranges in the table below), using an independent
  Kostant-plus-straightening engine, `eng.py`, for the integer-vector cases.
- `verify/mutate_checks.py`: plants five wrong formulas in the two check scripts and confirms each is rejected
  (nonzero exit); results in `verify/mutation_results.md`.
- `LEDGER.md`: the working ledger (claims, who proved them, what was checked).

## What is machine-checked

| Check | Script | Range |
|---|---|---|
| Formula (9) = exact data, and every value nonnegative | `codex_r3/three_rows.py` | all three-part μ, \|μ\| ≤ 15 (102 columns, 9,173 entries) |
| Lemma 3.1 (P monotone) | `codex_r3/three_rows.py` | 0 ≤ a, d ≤ 40 |
| Lemma 3.3 and identities (T1), (T2) | `codex_r3/three_rows.py` | 1 ≤ j ≤ k ≤ 30 (144,520 groups) |
| Rightmost-rise processed weights equal the stage formulas | `codex_r3/rightmost_check.py` | three-part μ, \|μ\| ≤ 21 |
| Theorem 1.4 at q = t+1 vs exact data | `fable_r3/rowrem.py 8` | 337 pairs: 2 ≤ \|μ\| ≤ 8, ℓ(μ) ≥ 2, λ₁ ≥ μ₁ > λ₂ |
| Theorem 1.4 on integer vectors vs Kostant + straightening engine | `fable_r3/rowrem.py 8` | length 2 to 4, entries in [-1,3]: 185 draws, 110 distinct, 546 comparisons |
| Data code vs the source paper | `compute/validate.py` | 17 checks; sizes listed in `validation.txt` (mostly n ≤ 12) |
| The checks can fail | `mutate_checks.py` | 5 planted wrong formulas, each must print VALIDATION FAILED and exit 1 |

Not machine-checked: Proposition 5.1, Proposition 4.4, Theorem 1.5 and the corollaries (proved only). No Lean
formalisation. `three_rows.py`, `rowrem.py`, `mix.py` and `validate.py` exit nonzero on any mismatch;
`three_rows.py`, `rightmost_check.py` and `rowrem.py` refuse to run under `python -O`.

## Reproduce

Requires Python 3.12 or later and `python-flint` (tested with 0.9.0). From `verify/`:

```
python3 -I codex_r3/three_rows.py      # expect: mismatches 0, negative 0 (9,173 entries)
python3 -I fable_r3/rowrem.py 8        # expect: R1 [337, 0], R1 random [546, 0], ALL R1/R2 CHECKS PASS
python3 -I mutate_checks.py            # expect: Overall: PASS
```

Recorded outputs: `verify/three_rows.out`, `verify/rowrem.out`, `verify/mutation_results.md`. To regenerate the
data, run `python3 -I run.py N` in `verify/compute/` for each N (the largest N take hours).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
