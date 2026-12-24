# Equal visits are best: a proof of a patrol conjecture of Mellor, Glazebrook, Lin and Shone

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The function equal to 1 at each gap between searches and solving f'' = f along each search arc, for three unequal searches; the kinks at the gaps are sums of tanh of half the neighbouring arc lengths"></p>

<p align="center"><b>The attacker's expected undetected time is a quadratic form in the gaps whose kernel is a Green's function on a circle. Interpolating 1 at the gaps computes the key quantity as a sum of tanh(d/2) over the searches, and concavity of tanh makes equal visits best.</b><br><sub>Mellor, Glazebrook, Lin and Shone, Robust patrol in a dispersed environment, arXiv:2608.10935, Conjecture 4.3.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A patroller visits a location $`m`$ times per cycle of length $`c`$, searching it for times $`x_{1}, \dots , x_{m}`$ (total $`s`$) and staying away for times $`y_{1}, \dots , y_{m}`$ (total $`Y = c - s`$) in between. An attacker arrives at a uniformly random moment and, while the patroller is present, is detected at rate `λ`. Mellor, Glazebrook, Lin and Shone proved for $`m = 2`$ that equal search times and equal gaps minimise the expected time $`E[T]`$ to detection, and conjectured the same for every $`m`$ (their Conjecture 4.3, which concerns repetitions of one Hamiltonian cycle: a patrol traversing one Hamiltonian cycle $`m`$ times is beaten by a simple cycle). Mellor's 2024 thesis states a broader form (Conjecture 4.5, for cycles repeating locations in any order), derives the general-$`m`$ objective and shows the equal pattern is a stationary point.

This note proves Conjecture 4.3 for every $`m`$, through the following single-location bound:

`E[T] ≥ 1/λ + (1/c) [ Y/λ + Y² / (2m tanh(λs/2m)) ]`, with equality only for `x_j = s/m`, `y_j = Y/m`.

$`E[T]`$ is a quadratic form $`y^{T}Ky`$ in the gaps with `K_jk = cosh(θ/2 - t_jk)`, $`\theta = \lambda s`$, where $`t_{jk}`$ is the search time separating gaps $`j`$ and $`k`$. This kernel is the Green's function of `-u'' + u` on a circle of circumference `θ`, and interpolating the value 1 at the gaps gives `1ᵀK⁻¹1 = Σ tanh(λx_j/2) / sinh(θ/2)`. Cauchy-Schwarz and Jensen (tanh is concave) finish the proof. Averaging the visits to every location at once therefore weakly lowers the expected detection time at every location (each searched, with positive detection rate). The broader thesis form is not addressed.

Preprint v2, 1 December 2026 (v1: 29 November 2026), not peer reviewed; open problem solved (a conjecture proved). Version 2 adds a Lean 4 formalisation of Theorem 1, complete as stated, with the attacker model taken as definitions (the recursion and the cycle integral) and the corollary's Hamiltonian-cycle bookkeeping not formalised; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.24717922](https://doi.org/10.5281/zenodo.24717922) (v1: [doi:10.5281/zenodo.24665198](https://doi.org/10.5281/zenodo.24665198)), identical to this folder at the tag `patrol-equal-visits-v2`. Hexagon: [2612.03526](https://hexagonmath.org/2612.03526).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) searched for prior work, checked the proof independently and wrote `independent_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `mellor.tex` and `mellor.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It proves Theorem 1 (the bound and its equality case) for every $`\lambda > 0`$ and $`m \ge 1`$, that the recursion (1) has exactly one solution, and the single-location form of the corollary; standard axioms only, nine false variants all rejected. There is no probability space: $`F_j`$ is the solution of (1) and $`E[T]`$ is defined by the integral over the cycle, as in Section 3. The proof applies Cauchy-Schwarz and Jensen to the recursion directly, so eq. (3), the kernel and Lemma 3 are not formalised, nor is the bookkeeping in the corollary's proof. `lean/README.md` maps the Lean names to the note; its mutation runner needs Python 3.11 or later.
- `verify/`. Each check exits nonzero on failure.
  - `certificate.py` (Claude, needs mpmath): computes $`E[T]`$ directly from the recursion and an integral over the cycle, and checks at 50 digits on 400 random patterns ($`m \le 8`$, zero searches and gaps included) that it equals the quadratic form, the `tanh` identity (Lemma 3), the bound and its equality case, the source's formula (10) for $`m = 2`$, and the worked example.
  - `independent_check.py` (Codex, shares no code with `certificate.py`; needs mpmath, numpy, scipy, sympy): exact rational checks of the bound and its equality case on 227,800 patterns with $`e^{-\lambda x_{j}}`$ a power of 2, the Green's function identity, 100-digit edge cases, and constrained numerical minimisation (any unsuccessful optimiser run fails the check).
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: eight false variants, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../paper && latexmk -pdf mellor.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
```

`run_all.py` takes about a minute and a half; each mutation suite a few minutes; the Lean build a few minutes after the Mathlib cache (`lean/build-validation.log`; machine-dependent).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
