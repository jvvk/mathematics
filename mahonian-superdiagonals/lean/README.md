# Lean formalisation: what is and is not proved

Version 2 (17 December 2026): Lemma 3 is proved (`Lemma3.lean`), so Theorem 1 holds in Lean with no hypothesis
(`theorem1`). Version 1 took Lemma 3 as a hypothesis.

Lean 4 + Mathlib, namespace `Mahonian`, files in `LeanProofs/Mahonian/`. Build: `lake exe cache get && lake build`;
`lake env lean CheckClaims.lean` prints the axioms of every result below (recorded in `axiom-validation.txt`). Axioms of
every result below: propext, Classical.choice, Quot.sound. No sorry, no native_decide.

Everything is stated in `PowerSeries ℤ` and `Polynomial ℤ` without division: `geom = 1/(1-X)`, Euler's coefficients
`f s` read off the finite product `∏_{j≤s}(1-X^j)` (stability: `coeff_E_stable`), `A n k = [q^k] F·geom^n`,
`Aneg r k = [q^k] F·(1-X)^r`, `Cinv = 1 - X·C` with `Cinv_mul_Cat : Cinv * Cat = 1`, and `P i` written exactly as the
display in Theorem 1 of the note.

## Proved
| Note | Lean | Scope |
|---|---|---|
| (2) and Lemma 2, truncation | `mahonian_coe`, `Q_trunc`, `A_eq_trunc`, `I_split`, `lemma2` | all n; `A(n,k) = I_n(k) - ∑_{n<m≤k} I_n(k-m)` for k ≤ 2n+2 |
| Lemma 2: `c_n = 0` for `n ≥ i-1` | `c_eq_zero` | all i, n |
| Lemma 2: `c_{i-2} = 1` | `c_sub_two` | all i ≥ 2 |
| `I_n(n) = A(n,n)`, so `S_0 = ∑ A(n,n)x^n` | `I_diag`, `S0_eq_diag` | all n |
| Lemma 4 | `lemma4` | all t |
| Lemma 3, multiplied by `x^i` (`H3 i`) | `lemma3` | all i ≥ 0 (version 2; route below) |
| Theorem 1, identity (1) with the explicit `P_i` | `theorem1` (= `main i (lemma3 i)`) | all i, no hypothesis |
| Theorem 1, degree | `natDegree_P`, `leadingCoeff_P` | all i ≥ 2: degree 3i-2, leading coefficient (-1)^i |
| Examples | `P_one`, `P_two` | `P_1 = -1 + 2x`, `P_2 = -1 + 4x - 4x^2 + x^3 + x^4` |

## Lemma 3 without Lagrange inversion (version 2)
Version 1 took Lemma 3 as the hypothesis `H3 i` of `main`, in Laurent-free form
`X^i * (mk fun n => A n (n+i)) + ∑_{r=1}^{i} C (Aneg r (i-r)) * X^(i-r) = Cinv^i * S0`.
`Lemma3.lean` proves it for every `i`. The note derives Lemma 3 from Lagrange inversion for Laurent series (Gessel,
J. Combin. Theory Ser. A 144 (2016), Theorem 2.1.1); the Lean proof does not use it:

1. Extend `A` to all integer first arguments, `Aint n k = [q^k] F(q)(1-q)^{-n}`. Pascal's rule
   `Aint (n-1) (k+1) = Aint n (k+1) - Aint n k` holds for every integer `n` (`Aint_pascal`).
2. For every integer `i`, `M_i = ∑_N Aint (N-i) N x^N`. For `i ≥ 0` it is the left side of `H3 i` (`M_eq_lhs`),
   and `M_0 = S_0` (`M_zero`). Pascal's rule gives `M_{i+1} = M_i - x M_{i-1}` for all integers `i` (`M_rec`).
3. With `w = xC` and `C^{-1} = 1 - w`, so that `w C^{-1} = x` (`w_mul_Cinv`), the series
   `K_i = M_{i+1} - C^{-1} M_i` satisfy `K_i = w K_{i-1}` (`K_rec`). Hence `K_0 = w^j K_{-j}` for every `j`, so
   `x^j` divides `K_0` for every `j` and `K_0 = 0` (`K_zero`). Then `K_i = 0` for `i ≥ 0`, and
   `M_i = C^{-i} S_0` (`M_nat`), which is `H3 i` (`lemma3`).

The subdiagonal series `M_{-j}` are what select the root `C^{-1}` of `z^2 - z + x = 0`; the other root `w` also
satisfies the recurrence.

## Not formalised
- The combinatorial meaning of the Mahonian numbers: `mahonian n` is defined as the generating polynomial
  `∏_{j<n}(1 + q + ⋯ + q^j)`; that its coefficients count permutations by inversions is classical and not formalised.
- Route difference: the note's Lemma 2 expands `∏_{j>n}(1-q^j)^{-1}` as a partition series. The Lean proves the
  equivalent inverse relation from `∏_{j=n+1}^{n+d}(1-X^j) ≡ 1 - ∑ X^m (mod X^{2n+3})`, avoiding infinite products.
  The note's Lemma 4 reads coefficients of `(1-q)/(1-x-q)`; the Lean uses the column recurrence
  `(1-x)·col_{u+1} = col_u - [u=0]`. Both prove the same statements.

## Mutation tests
`scripts/mutants.toml`, run with `cd scripts && python3 mutate.py mutants.toml` (runner included): 14 mutants, all
rejected, all controls pass (version 1's 8, plus 6 for `Lemma3.lean`: Pascal's rule with `+`, the recurrence with
`+ x M_{i-1}`, `w C^{-1} = x^2`, `M_i = C^{-(i+1)} M_0`, the corrections over `r = 1..i+1`, and Theorem 1 with
`C^{-(i+1)}`). Each is a false version of a stated result: the truncation range (k ≤ 2n+5; at 2n+3 and 2n+4 the extended statement is still true, so those are not used), the
vanishing range of `c_n` (from i-2), `c_{i-2} = 2`, an exponent in Lemma 4, the main term `C^{-(i+1)}`, degree 3i-1,
leading coefficient (-1)^(i+1), and `P_1 = -1 + 3x`.
