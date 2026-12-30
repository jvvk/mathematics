# Lean 4 formalisation: finite and inequality cores

Lean 4 v4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). Standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`. Module: `LeanProofs/MetricCops.lean`.

The continuous game (step lengths, strategies, infinite plays, the universal cover) is **not** formalised; the paper
proves it. What is formalised are the finite combinatorics and the inequalities those proofs rest on, each stated for
arbitrary data.

| Paper | Lean (namespace `MetricCops`) |
|---|---|
| Proposition 16: two stationary cops on at most eight points | `two_stationary_cops` (with `four_pairs`, `blocked_of_two_steps`) |
| Lemma 15: selection is an involution, or some vertex excludes three | `sel_involutive`, `even_card_of_involution`, `excl_dichotomy`; `one_cop` is the counting step for at most five points |
| Condition (3) for the K7 ranks of Theorem 3(b), all 42 ordered pairs | `k7_certificate` (a finite check of the table the paper prints) |
| Margin inequalities in the proof of Proposition 18 | `safe_via_p`, `safe_via_p'`, `safe_via_j_far`, `unsafe_j_only_if`, `second_cop_exit`, `edge_is_shortest` |
| Pointwise inequalities behind Lemma 14 (guarding a pair), in any metric space | `shadow_lipschitz`, `guard_near_a`, `guard_near_b` |
| Scalar inequalities behind the star motion of Section 3 | `star_motion_lipschitz`, `star_motion_inside`, `star_motion_reaches` |

## Build and check

```
lake exe cache get        # prebuilt Mathlib
lake build
lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml     # 14 stronger, false variants, each rejected
```

`axiom-validation.txt` and `build-validation.log` are the outputs of the release build; `SOURCE-SNAPSHOT.json`
records the source revision. `PaperLib`, `LICENSES` and `NOTICE` come with the Lean project and are not used by this
module.
