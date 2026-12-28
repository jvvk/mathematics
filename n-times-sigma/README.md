# Primitive solutions of m σ(m) = n σ(n): counting and small supports

<!-- visual:start -->
<p align="center"><b>The equation m σ(m) = n σ(n) has at most N^(4/17+o(1)) primitive solutions up to N, and its solution count is κX + O(X^(4/17+ε)).</b><br><sub>Guy, Unsolved Problems in Number Theory, B11 (Moser, Guy) · 12·28 = 14·24 · no solution on two primes · one family of three-prime shapes forced to Mersenne pairs · both B11 questions remain open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A(12) = 12·28 = 336 = 14·24 = A(14), where A(n) = n σ(n). Since σ is multiplicative, each solution of A(m) = A(n) gives
infinitely many by multiplying both entries by a number coprime to them, so Moser asked (Guy, problem B11) whether there
are infinitely many *primitive* solutions, and Guy asked whether m/n is bounded. One conditional construction of
primitive solutions is known, from Mersenne primes: x = 2^(a−1)(2^b − 1), y = 2^(b−1)(2^a − 1) (OEIS A337875, 2020;
Noppakaew and Pongsriiam, J. Integer Seq. 2023, Example 7). Neither question is settled here.

- **Counting primitive solutions (new).** At most N^(4/17+o(1)) cores (pairs with no prime to the same exponent on both
  sides, which includes every primitive solution) with max(m, n) ≤ N. The analogue for σ(a)/a = σ(b)/b, with exponent 1/2, is
  Pollack and Pomerance (2016), Theorem 1.5; the method here is different.
- **Counting all solutions (new proof).** C(X) = κX + O(X^(4/17+ε)) with κ > 0, where C(X) counts ordered solutions with
  first entry at most X, and the pairs m < n ≤ X (Guy's form) number κ′X + O(X^(4/17+ε)) with another constant κ′ > 0. Guy credits an asymptotic cx to Erdős (1959), but that paper proves it for σ(a)/a = σ(b)/b.
  Infinitely many primitive solutions exist exactly when the mean square of C(X) − κX tends to infinity.
- **Small supports (new).** No solution has at most two prime factors in mn. Every solution on three primes has a fixed
  shape (a full classification remains open), and solutions A(p^(u−1+α) q) = A(p^(u−1) s^γ) with s > q or γ ≤ 2 are exactly the Mersenne pairs.

Preprint v1, 25 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25631427](https://doi.org/10.5281/zenodo.25631427), the folder at tag `n-times-sigma-v1`. Hexagon: [2612.07858](https://hexagonmath.org/2612.07858). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Section 5: Lemma 5.1, Theorem 3, Theorem 5 (i) (exponents differ, larger exponents not all on one side), (iii) first part, (iv), and k < 2σ(G) in place of (ii), Corollary 5.2, Proposition 5.3 and the Mersenne family, Theorem 4, the further three-prime restrictions of Remark 5.4 | Lean (`lean/`), axioms standard, no `sorry`; 47 statement variants intended to be false, each observed to make the build fail (`lean/scripts/`; coverage in `lean/README.md`) |
| Theorems 1 and 2, Corollaries 1.1 and 4.1, Propositions 2.2 and 3.2 | proofs on paper only; Proposition 2.2 cites Evertse, Schlickewei and Schmidt (2002) |
| Section 6: 38 primitive solutions with y ≤ 10^6, 46 with y ≤ 1,500,000, largest ratio 189875/119700, the record pair (equality, primality, ratio 2.3623…, 201,600 divisors of the gcd, none of the 201,599 with d > 1 leaving a solution) | `verify/certificate.py` (Python) and `verify/recheck.gp` (PARI/GP), sharing no code |
| Planted errors in both programs | 10 mutants, each rejected with a FAIL diagnostic (`verify/mutants/`) |

## Contents

- `paper/`: `msigma.tex` (with `sec3.tex` to `sec6.tex`) and `msigma.pdf`.
- `verify/`: `certificate.py` (Python 3.9 or later with NumPy, a few seconds), `recheck.gp` (PARI/GP 2.15 or later, under two
  minutes), `mutate.py` and `mutants/` (the suite and its last run; Python 3.11 or later).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf msigma.tex
cd ../verify && python3 -I certificate.py                  # prints PASS
gp -q --default parisizemax=2G recheck.gp                  # prints PASS
cd mutants && python3 -I ../mutate.py verify.toml          # optional, about seven minutes
cd ../../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository. The Lean folder includes Apache-2.0 files listed in `lean/NOTICE`.
