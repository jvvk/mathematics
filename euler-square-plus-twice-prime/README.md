# Euler's conjecture on 8n+3: exceptional sets and almost primes

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Scatter plot of the number of ways to write N ≡ 3 (mod 8) as a² + 2p with a odd and p prime, for N up to 100,000. The counts grow slowly from a handful to about 100; the only N with no representation is N = 3."></p>

<p align="center"><b>Almost every N ≡ 3 (mod 8) is a square plus twice a prime: the exceptions up to X number at most √X up to logarithms, using OpenAI's December 2026 proof of GRH, and at most X<sup>4/5</sup> without it. Every N ≡ 3 (mod 8) with N ≥ 11 is a² + 2m with m a product of at most four primes.</b><br><sub>Euler, letter to Goldbach, 6 May 1747; MathOverflow 135608.</sub></p>

<p align="center"><sub><a href="paper/euler.pdf">paper</a> · <a href="verify">programs</a> · <a href="lean">Lean</a> · <a href="https://doi.org/10.5281/zenodo.25863911">Zenodo</a> · <a href="https://hexagonmath.org/2701.00465">Hexagon</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In a letter to Goldbach of 6 May 1747, Euler wrote that every integer N ≡ 3 (mod 8) he had tried is a² + 2p with p
prime. Then a is odd and p ≡ 1 (mod 4). The conjecture is open. Let E(X) count the N ≤ X, N ≡ 3 (mod 8), with no
such representation.

- **Theorem 1.** E(X) ≪ X^(4/5), with an ineffective constant. This matches the exponent Zhao proved for the
  analogous problem n = p + k².
- **Theorem 2.** If no zero of a primitive Dirichlet L-function has real part greater than 7/8, then
  E(X) ≪ X^(11/20+ε).
- **Theorem 3.** Under the generalised Riemann hypothesis, E(X) ≪ X^(1/2) (log X)^(3/2) (log log X)².
- **Corollary.** E(X) ≪ X^(1/2) (log X)^(3/2) (log log X)² unconditionally, since OpenAI proved the Riemann hypothesis
  for every Dirichlet L-function in December 2026 (openai/math, family 384). OpenAI's family 003 (September 2026) also
  proves the hypothesis of Theorem 2, so Theorems 1 and 2 are kept for their methods: Theorem 1 uses neither result.
- **Theorem 4 (computer-assisted).** Every N ≡ 3 (mod 8) with N ≥ 11 is a² + 2m with a odd, 0 < a < √N and m having
  at most four prime factors counted with multiplicity. Three factors suffice for every such N ≤ 1.3·10¹⁰.

A search confirms Euler's statement itself for every N ≡ 3 (mod 8) with 11 ≤ N ≤ 10¹¹ + 3 (N = 3 is the known
exception); it is evidence only and is used in no proof.

The analytic methods are those developed for n = p + k² by Brünner, Perelli, Pintz, Mikawa, Suzuki, Zhao, and Pintz
and Althöfer, adapted to Euler's form. The new ingredients are a uniform approximation that makes the major-arc main term
an exact convolution at every prime scale, a comparison with a positive average over residue classes to one modulus
(so the weighted Linnik-type inequality of Heath-Brown and Xylouris applies as it stands), a complete proof of the GRH
mean-square lemma in the form needed, and a weighted sieve that keeps integers with exactly one small prime factor.

Preprint v1, 1 January 2027; not peer reviewed. Archived at Zenodo, [doi:10.5281/zenodo.25863911](https://doi.org/10.5281/zenodo.25863911) (tag `euler-square-plus-twice-prime-v1`); Hexagon [2701.00465](https://hexagonmath.org/2701.00465). The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra)
found the proofs and wrote the certificate programs; Anthropic's Claude Fable checked the proofs of Theorems 1, 3 and 4
independently and reran the computations; Anthropic's Claude (Opus 5.5) checked the citations against the sources, wrote
the Lean formalisation and drafted the text, as described in the paper's acknowledgement. The author is responsible for
the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1-3 | proofs in the paper; finite exact checks in `verify/r3`, rechecked by separate programs in `verify/extra/alt-r3` |
| Theorem 4, N ≤ 1.3·10¹⁰ | direct search `verify/r5ap/three.c` (three factors), rechecked by an independent sieve `verify/extra/alt-r5ap/mine.c` |
| Theorem 4, the middle and large ranges | certificates `prior.py`, `prep.py` and `large.cpp` in `verify/r5ap`, outputs compared byte for byte; `indep.py` and `mertens.c` in `verify/extra` recheck the tables and the Mertens bounds |
| Theorem 4, the logic from the certificates to Ω(m) ≤ 4 | proved in Lean 4 with Mathlib, no `sorry`, axioms propext, Classical.choice, Quot.sound only (`lean/axiom-validation.txt`); the certified numbers themselves are hypotheses, see `lean/README.md` |
| The Lean statements can fail | 15 planted false variants (Ω ≤ 3, one residue class instead of two, 346 blocks, a direct check to 1.2·10¹⁰, ...), all rejected (`lean/scripts/`) |

## Contents

- `paper/`: `euler.tex` and `euler.pdf`; `fig/make_reps.py` draws Figure 1 (`fig/reps.pdf`).
- `verify/`: the programs of Appendix A with their stored outputs (`r3`, `r3c`, `r5ap`), the independent checkers and
  the search to 10¹¹ (`extra`), and `reproduce.sh`.
- `lean/`: the Lean source (`LeanProofs/EulerAlmostPrime.lean`), `CheckClaims.lean`, the build and axiom records, and
  the mutation suite. See `lean/README.md` for the map from the paper to Lean names.

## Reproduce

Python 3 with numpy, scipy and mpmath, clang and clang++ (C17/C++17); Lean 4.36.0 (elan) and network access for the Mathlib
cache.

```
bash verify/reproduce.sh              # Appendix A programs, about a minute; stops at the first failure
cd lean
lake exe cache get
lake build LeanProofs                 # compiles the proofs
lake env lean CheckClaims.lean        # statements and axioms of the results
cd scripts && python3 mutate.py mutants.toml   # optional, about 30 minutes: each false variant must fail
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
