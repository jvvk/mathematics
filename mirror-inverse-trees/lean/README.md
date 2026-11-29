# Lean formalisation: Sections 4 and 5

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in
`LeanProofs/PseudoInvolution/`; `CheckClaims.lean` prints each result named in `Report.lean` and its axioms (only
`propext`, `Classical.choice`, `Quot.sound`; see `axiom-validation.txt`). Theorem 8 (the converse, cited from Cheon,
Jin, Kim and Shapiro and from Burstein and Shapiro) is not formalised. Theorem 5 is a case of Parker's Inversion Theorem (1993); the formalisation proves it directly.

| Lean names | In the paper |
|---|---|
| `size_inv`, `valid_inv`, `eq_a_of_size_one` | Lemma 2: the involution preserves size, and fixes the single atom only |
| `inv_inv` | Lemma 3: it is an involution |
| `inner_sign`, `outer_sign`, `inv_eq_self_iff` | Lemma 4: it reverses both signs, with the single atom as its only fixed point |
| `signed_count_eq_zero`, `signed_objs`, `TS_eq`, `OS_eq`, `G_eq`, `pseudo_involution` | Theorem 5: `F(G(x)) = x` and `G(F(x)) = x` for every `φ` with nonnegative integer coefficients |
| `Schroeder.Psi_mem`, `Schroeder.Phi_mem`, `Schroeder.Phi_Psi`, `Schroeder.Psi_Phi`, `Schroeder.size_Psi` | Lemma 6: the root decomposition `Ψ` is a size-preserving bijection |
| `Schroeder.iter_bij`, `Schroeder.D_eq`, `Schroeder.C_eq`, `Schroeder.A_eq_TS`, `Schroeder.stanley_pseudo_involution` | Theorem 7: Stanley's trees satisfy `F = x + C(xF)`, with `C` the large Schröder series. The iteration into Schröder records is a bijection (`iter_bij`); the final recursive correspondence between admissible trees and `φ`-trees is formalised as an equality of counting series (`A_eq_TS`), not as a map |

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (20 false variants of the stated results, one change each; all rejected, with every control passing; transcript in `scripts/mutation-log.txt`).
