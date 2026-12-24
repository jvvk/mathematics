# The Carlitz–Riordan q-Catalan coefficients are eventually unimodal

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The number of Dyck paths of semilength 100 by area, rising to a single peak at area 656 and falling to the maximal area 4950"></p>

<p align="center"><b>For all sufficiently large n, the number of Dyck paths of semilength n with area j rises to a single peak and then falls.</b><br><sub>Winston and Kleitman (1983), Stanton (1990): conjectured for every n. Open for 400 &lt; n &lt; n₀.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`b_n(j)`$ be the number of Dyck paths of semilength $`n`$ with area $`j`$, the coefficients of the Carlitz–Riordan q-Catalan polynomial; equivalently, $`b_n(j)`$ counts the partitions with `n(n−1)/2 − j` cells that fit inside the staircase $`(n-1, n-2, \dots , 1)`$. For $`n = 4`$ the row is $`1, 3, 3, 3, 2, 1, 1`$. Winston and Kleitman (1983) and Stanton (1990) conjectured that $`j \mapsto b_n(j)`$ is unimodal for every $`n`$.

The paper proves this for all $`n \ge n_{0}`$. The threshold $`n_{0}`$ exists but the proofs give no effective bound for it, so the conjecture remains open for $`400 < n < n_{0}`$; exact rows for $`n \le 400`$, computed twice by methods that share no code, are all unimodal. The area range is split into six pieces, each controlled by an area-tilted law: double counting at small area, a fixed-tilt saddle point, Airy asymptotics of a tilted Jacobi operator, a local limit theorem with derivatives in the bulk, a product Bernoulli law with Hadamard's three-lines theorem at large area, and an injection of Livingstone–Wagner type beyond half the maximal area (already known in the weak form, Pouzet and Rosenberg 1986). A uniform bound on the characteristic function of the area, $`|\mathbb{E} e^{i\theta J}| \le C_{1} \exp(-c_{1} n |\theta |^{2/3})`$, drives the bulk and large-area steps; it is proved by elementary means with explicit (very small) constants and is fully formalised in Lean.

Preprint v1, 28 November 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.24626604](https://doi.org/10.5281/zenodo.24626604), identical to this folder at the tag `q-catalan-eventual-unimodality-v1`. Hexagon: [2612.02572](https://hexagonmath.org/2612.02572).

AI use: much of the mathematics was originated by AI systems under the author's direction, and the paper's acknowledgements record which system did what. OpenAI Codex proved the fixed-tilt, Airy and moderate-range theorems and the area-word inequality, computed the exact rows, and reviewed the paper; Claude Fable 5.2 (Anthropic) proved the characteristic-function bound, the bulk theorem and the large-area theorem; Claude Opus 5.5 (Anthropic) led the work, proved the tail theorem, checked every proof, wrote the Lean formalisation and drafted the paper. Every analytic proof was line-checked by a model other than the one that wrote it. The author is responsible for the content.

## Contents

- `paper/`: `main.tex` with `sec_cf_bulk.tex`, `sec_small.tex`, `sec_large.tex`, `references.bib`, the figure data `figdata/`, and `main.pdf`.
- `verify/` (Python 3). The checking scripts exit nonzero when a check fails: `area_word_rows.py`, `rows_first_return.py` and `compare_rows.py` check by assertions and refuse to run under `python3 -O`, and `airy_spectrum.py` checks explicitly; `rows.py` is a helper, and `airy_mode.py` and `figdata.py` compute values quoted in the paper.
  - `area_word_rows.py` (Codex): exact rows $`b_n(j)`$, $`n \le 400`$, by an area-word transfer in packed exact integers; checks row sums against the Catalan numbers, cross-checks $`n \le 16`$ against a staircase-partition count (`rows.py`), and asserts unimodality of every row. Its stored output is `area_word_rows.jsonl` (modes, log-concavity data and a SHA-256 hash of each row).
  - `rows_first_return.py` (Claude, shares no code with the above; needs `python-flint`): the same rows by the first-return recurrence $`B_{n+1}(q) = \sum_k q^k B_k(q) B_{n-k}(q)`$; checks degree, row sums and unimodality. Stored output `rows_first_return.jsonl`; `--status` prints progress.
  - `compare_rows.py`: both computations find every row unimodal and the same mode for every $`n \le 400`$.
  - `airy_mode.py` (needs `mpmath`): the mode $`x^* = 0.5630\dots`$ of the Airy area density quoted in the paper.
  - `figdata.py` (needs `python-flint`): the data of Figures 1 and 2.
  - `airy_spectrum.py` (needs `numpy`, `scipy`): the floating-point diagnostics in the remark after the proof of the Airy theorem (eigenvalues, eigenvector and mean of the truncated tilted Jacobi operator); not used by any proof.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with, for the elementary steps: the characteristic-function bound (Theorem 3.1) and its transfer to the tilted laws (Lemma 8.8), every lemma of the large-area section except the Fourier smoothing Lemma 8.4, in the finite forms the proofs use (the infinite-walk identity in Lemma 8.5(a) is not formalised), positivity, the path expansion of the Jacobi operator, and the order-theoretic step of the main proof; one mutation suite per file. `lean/README.md` maps the formalised results to the paper.

Not formalised: the analytic core (the saddle-point, Airy-operator and local-limit theorems), which rests on cited results (Takács's weak convergence, the log-concavity of the Airy distribution, Kato's perturbation theory and others), and the large-area Theorem 8.1, which combines the formalised lemmas with the Fourier smoothing Lemma 8.4 (a local limit theorem for independent Bernoulli sums), as listed in the paper's appendix.

## Reproduce

```
cd verify
python3 area_word_rows.py 400 --out rows400      # about 5 minutes
python3 rows_first_return.py 400                 # about 20 minutes
python3 compare_rows.py rows400/summary.jsonl
python3 airy_mode.py
python3 figdata.py
python3 airy_spectrum.py
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 run_mutants.py              # about 80 minutes; resumable
cd ../../paper && latexmk -pdf main.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
