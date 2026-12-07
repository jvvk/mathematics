# Binomial distributions with integer mean are left-loaded

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Bars of alpha_i = P(X <= m-i) - P(X >= m+i) for X ~ Bin(10, 3/10), continued past i = m = 3 up to i = 7: one positive bar, then negative bars; the partial sums stay positive and fall to zero exactly at i = 7"></p>

<p align="center"><b>The lower tail of an integer-mean binomial wins near the mean and loses further out, but for n &gt; 2m every partial sum of the differences up to k = m stays positive, as Fokkink, Papavassiliou and Pelekis conjectured.</b><br><sub>First proved by Y. Zhang (19 Nov 2026) · this proof found independently · binomial theorem verified in Lean 4 · Poisson and negative binomial cases by the same lemma · exact checks to n = 400</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let `X ~ Bin(n, m/n)` with $`n \ge 2m`$, so the mean $`m`$ is an integer, and put $`\alpha _{i} = P(X \le m - i) - P(X \ge m + i)`$. Simmons proved in 1894 that $`\alpha _{1} > 0`$ when $`n > 2m`$. Fokkink, Papavassiliou and Pelekis ([Probab. Math. Statist. 42 (2022)](https://doi.org/10.37190/0208-4147.00050), Conjecture 4.1) conjectured that every partial sum $`\alpha _{1} + ... + \alpha _{k}`$, $`1 \le k \le m`$, is nonnegative (they call this left-loadedness), and wrote that it "seems to be hard to prove". The same question is [MathOverflow 384456](https://mathoverflow.net/q/384456) (2021).

**Priority.** The conjecture was first proved in public by Y. Zhang on 19 November 2026 ([mxym/math, pull request 144](https://github.com/mxym/math/pull/144), `research/fixed-mean-beta-crossing/LEFT-LOADED.md`), by summing over all tails the reflected-mass argument that E. Feldheim gave for Simmons' inequality in 1941 ([J. Math. Pures Appl. 20, §2](http://www.numdam.org/item/JMPA_1941_9_20__1_0/); also A. Rényi, *Probability Theory*, 1970, Ch. III §18, Exercise 35). That is the proof given here, found independently. Versions 1 and 2 of this note described the conjecture as open and claimed its first proof; that was wrong. A Lean proof of the nonnegative partial sums was merged in the [Left to Solve repository](https://github.com/lefttosolve2/open-math-agents/pull/33345) on 28 November 2026, and Google DeepMind's AI-generated formalisation of the source (5 December 2026) also proves it.

This note records:

- **Theorem 1.2.** For $`n > 2m \ge 2`$, the sequence $`\alpha _{1}, ..., \alpha _{m}`$ starts positive and changes sign at most once, from positive to negative, and every partial sum is strictly positive. For $`n = 2m`$ every $`\alpha _{i}`$ is zero.
- **Lemma 2.2.** Any nonnegative integer-valued variable with integer mean $`m`$ is left-loaded when the reflected differences $`P(X = m + i) - P(X = m - i)`$ are negative and then nonnegative.
- **Propositions 4.1 and 4.2.** Poisson variables with integer mean (a shorter proof of the authors' Lemma 3.7, reusing their ratio computation) and the negative binomial distributions `NB(r, 1 − 1/n)` (for which the authors remarked that left-loadedness "appears to be true") are left-loaded.

The idea: continue $`\alpha _{i}`$ past $`i = m`$ up to $`i = n - m`$; comparing reflected probabilities through their ratio and the sum identity are already in the source paper, and continuing the index is the step of Zhang's proof; the first-moment identity behind it is Feldheim's. The full sum is then exactly zero, because it equals $`E(m - X)^{+} - E(X - m)^{+} = m - E X`$, and the sequence is valley-shaped, because one quadratic decides the sign of the reflected differences. A valley-shaped sequence that ends below zero is positive and then negative, so its partial sums rise and then fall back to exactly zero at k = n − m, and are positive before that when n > 2m (for n = 2m every term is zero).

Preprint v3, 7 December 2026 (v1: 24 November 2026; v2: 6 December 2026), not peer reviewed. Version 3 corrects the attribution: it credits Zhang's earlier proof, Feldheim's method, Rényi's exercise and the Left to Solve Lean proof, and withdraws the claim to be first; the mathematics, programs and Lean files are unchanged. Version 2 added the Google DeepMind formalisation and Z. He's preprint ([doi:10.5281/zenodo.24797660](https://doi.org/10.5281/zenodo.24797660)), which proves the negative binomial case in greater generality. Zenodo: [doi:10.5281/zenodo.24940174](https://doi.org/10.5281/zenodo.24940174) (v2: [doi:10.5281/zenodo.24879775](https://doi.org/10.5281/zenodo.24879775); v1: [doi:10.5281/zenodo.24505096](https://doi.org/10.5281/zenodo.24505096)), identical to this folder at tag `simmons-left-loaded-v3`. The author used AI tools in this work (Codex, OpenAI, found the proof of Theorem 1.2; Claude, Anthropic, checked it, found the general lemma and the Poisson and negative binomial cases, wrote the Lean formalisation and the text, and later found the earlier proofs credited above), as the paper's Section 5 describes, and is responsible for its content.

## Contents

- `paper/`: `simmons.tex`, `simmons.pdf`.
- `verify/` (Python 3; `sympy` for `identities.py`). Every program exits nonzero if a check fails.
  - `exact_scan.py`: every $`2 \le n \le 400`$, `1 ≤ m ≤ n/2` (40,000 pairs) in exact integer arithmetic: no negative partial sum, at most one sign change. Output `exact_scan.out`.
  - `independent_scan.py`: a separately written scan sharing no code, $`n \le 150`$, with `α` continued to $`n - m`$: strict positivity, the zero total, $`\alpha _{n-m} = -m^{n}`$ (times $`n^{-n}`$), Simmons' inequality, the sign pattern, and the numbers printed in the paper (the `Bin(7, 3/7)` example and the Figure 1 data). Output `independent_scan.out`.
  - `identities.py`: the ratio identities of Lemma 3.1 and Propositions 4.1 and 4.2 symbolically, the negative binomial identity also against its probabilities, and the introduction's decimals. Output `identities.out`.
  - `nb_check.py`: the negative binomial partial sums exactly for $`r \le 6`$, $`n \le 7`$. Output `nb_check.out`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with; `lean/README.md` lists what is formalised and what is not.

## Reproduce

```
cd verify
python3 exact_scan.py --max-n 400
python3 independent_scan.py 150
python3 identities.py
python3 nb_check.py
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd ../paper && latexmk -pdf simmons.tex
```

The Lean mutation suite: `cd lean/scripts && python3 mutate.py mutants.toml`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
