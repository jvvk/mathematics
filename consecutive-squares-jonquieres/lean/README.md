# Lean formalisation: de Jonquières' problem

Module `LeanProofs/Jonquieres.lean` (Lean v4.36.0, Mathlib `v4.36.0`). With `IsSol t y` meaning that
`y = x^2 + t(x+1)^2` and `y^2 = z^2 + t(z+1)^2` for some integers `x, z`:

    theorem jonquieres_reduction (t n m y : ℤ) (ht : 1 ≤ t)
        (hy : y = (t + 1) * n ^ 2 - 2 * n + 1) (hy2 : y ^ 2 = (t + 1) * m ^ 2 - 2 * m + 1) (hy1 : 1 < y) :
        ∃ g p q L : ℤ, 0 < g ∧ 0 < q ∧ m = g * p ∧ y - 1 = g * q ∧ IsCoprime p q ∧
          L = (t + 1) * p ^ 2 - q ^ 2 ∧ 0 < L ∧ g * L = 2 * (p + q) ∧ L ∣ 2 * t ∧
          L * ((t + 1) * n - 1) ^ 2 = (t + 1) * (p + q) ^ 2 + t * q ^ 2

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`axiom-validation.txt`).

| Paper (`paper/consecutive-squares-jonquieres.tex`) | Lean |
|---|---|
| Lemma 2 (the reduction: `L` divides `2t`, the conic) | `jonquieres_reduction`, `reduction_of_isSol` (original variables), `L_le` |
| Lemma 1 (no solution when `t + 1` is a square) | `no_solution_square_coefficient` |
| Theorem 3 (both claims of de Jonquières fail) | `jonquieres_list_false`, `jonquieres_uniqueness_false` |
| Table 1 (each y listed is a solution, with one witness pair (x, z)) | `table_entries` |
| Section 2, Steps 2 to 4 (identities, back-substitution to `y ∈ {1, 5}`) | `consecutive_identity_unit`, `consecutive_identity_thue`, `back_substitution`, `five_is_solution` (and `consecutive_identity_norm`, the norm form of the same identity, not used in the paper's proof) |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (eleven false variants, each must be
rejected; the unmutated file must compile).

Not formalised: the unique factorisation steps (Steps 1 and 3 of Section 2, hand proofs citing Hardy and Wright),
the completeness of Table 1 (the conic parametrisations and Thue equations solved by `verify/fast.gp`), the
Thue equation of Section 2 (`verify/thue.gp`), and Remark 1.
