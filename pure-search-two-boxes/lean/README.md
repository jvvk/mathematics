# Lean formalisation: the best way to search two boxes

Main theorems (`LeanProofs/PureSearchTwoBoxes/Main.lean`), for every `m ≥ 3`, `r = 1/m`:

    theorem xiStar_hasSum (hm : 3 ≤ m) :            -- ξ* and its mirror have u₁ = u₂ = V_m
        HasSum (fun s => r m ^ c1 (xiStar m) s) (V m) ∧ HasSum (fun s => r m ^ c1 (flip (xiStar m)) s) (V m)
    theorem V_le (hm : 3 ≤ m) (ξ : ℕ → Bool) (c : ℝ)  -- no sequence does better than V_m
        (h1 : ∀ N, P (r m) ξ N ≤ c) (h2 : ∀ N, P (r m) (flip ξ) N ≤ c) : V m ≤ c
    theorem unique_best (hm : 3 ≤ m) (ξ : ℕ → Bool)   -- ξ* and its mirror are the only best sequences
        (h1 : ∀ N, P (r m) ξ N ≤ V m) (h2 : ∀ N, P (r m) (flip ξ) N ≤ V m) : ξ = xiStar m ∨ ξ = flip (xiStar m)
    theorem V_closed (hm : 3 ≤ m) : V m = 2 + 1 / ((m : ℝ) - 1) + ((m : ℝ) - 1) / ((m : ℝ) ^ m - m)

A sequence is a function `ℕ → Bool` (`true` = box 1); `P r ξ N` is the partial sum of `u₁` over the first `N`
positions, and `flip` swaps the boxes, so `P r (flip ξ) N` is the partial sum of `u₂`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`axiom-validation.txt`).

| Paper (`paper/puresearch.tex`)              | Lean                                                    |
|---------------------------------------------|---------------------------------------------------------|
| Theorem 1 (value, attained by ξ* and mirror) | `xiStar_hasSum`, `V_le`, `V_closed`                    |
| Theorem 1 (no other best sequence)          | `unique_best`                                           |
| Lemma 2 (tail bound)                        | `P_ge_geom`, `run_then_switch`                          |
| Lemma 3 (tail values Z₁, Z₂)                | `P_tau_mul`, `tau_tendsto`, `tau_feasible`              |
| Lemma 4 (budget lemma), deviations (a), (b) | `not_early_one`, `not_early_two`, `blk_of_feasible`, `feasible_shift`, `tail_unique` |
| The comparison `m ρ > δ`                    | `pow_ge_mρ`, `δ_lt`                                     |
| Budgets after the opening 1, 2              | `xiStar_shift`, `Z_diff`, `P_two`                       |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (eight false variants, each must be
rejected; the unmutated files must compile).

Not formalised: the source's computational evidence for `m = 3` and the second (printed) form of `V_m`, which
`verify/certificate.py` checks in exact arithmetic for `m = 3, …, 120`.
