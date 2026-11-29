# Lean formalisation: alignment games with two k-sets

Main theorems (`LeanProofs/AlignmentKSet/Main.lean`), for weights `c : Fin n → ℝ` with every `c i > 0`:

    theorem solution (hc : ∀ i, 0 < c i) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
        ∃ s t : ℝ, Levels c k s t ∧ ∃ p q : Finset (Fin n) → ℝ, IsMixed k p ∧ IsMixed k q ∧
          marg p = xS c k s t ∧ marg q = yS c k s t ∧
          (∀ H : Finset (Fin n), H.card = k → ∑ S, p S * cost c S H ≤ value c k s t) ∧
          (∀ S : Finset (Fin n), S.card = k → value c k s t ≤ ∑ H, q H * cost c S H)
    theorem solution_compl ...   -- the same for sets of size n - k (complementation)

`cost c S H` is the weight of the symmetric difference `S ∆ H`; `IsMixed k p` says `p` is a probability
distribution on `k`-subsets; `marg p` is its vector of inclusion probabilities; `xS` and `yS` are the two
columns of the table in Theorem 1; `Levels c k s t` packages `0 ≤ s ≤ t` with conditions (H) and (S); and
`value c k s t = ∑ c i * xS i + k * t`. So the Searcher mixed strategy `p` holds every Hider `k`-set to at most
the value and the Hider strategy `q` forces every Searcher `k`-set to pay at least it.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`axiom-validation.txt`).

| Paper (`paper/alignment.tex`)                     | Lean                                                         |
|---------------------------------------------------|--------------------------------------------------------------|
| Theorem 1, existence and optimality (equal tie split) | `solution`, `optimal_of_levels`, `value`                     |
| Theorem 1, the case `k ≥ n/2`                     | `solution_compl`, `cost_compl`, `complStrat`, `isMixed_compl` |
| Lemma 2 (only marginals matter)                   | `cost_eq`, `mixed_vs_pure`, `pure_vs_mixed`                  |
| Lemma 3 (pipage rounding)                         | `exists_mixed`, `two_frac`, `endpoint`, `exists_mixed_integral` |
| Lemma 4 (certificate)                             | `certificate`                                                |
| Optimality of the table, the value formula        | `levels_optimal`, `slack_a0`, `slack_b0`, `slack_b1`, `value_eq` |
| Filling the table from (H) and (S)                | `sum_yS`, `sum_xS`, `shareT`, `shareS`, `yS_box`, `xS_box`   |
| Lemma 5 (levels exist): Ψ, convexity, saddle point | `Psi`, `Psi_convex_t`, `Psi_concave_s`, `exists_saddle` (Mathlib's Sion theorem) |
| Lemma 5: the four one-sided conditions, `s ≤ t`   | `cond_tp`, `cond_tm`, `cond_sp`, `cond_sm`, `exists_levels`  |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (eight false variants, each must be
rejected; the unmutated files must compile).

Not formalised: Theorem 1 for arbitrary tie allocations (Lean fixes the equal split of each tie remainder),
the second value formula, and the formulas of Section 6. `verify/` checks, in exact arithmetic, sampled
certificates for particular tie allocations (equal splits in `certificate.py`, greedy fills in `independent_check.py`),
the second value formula, and the Section 6 formulas in the cases where they apply.
