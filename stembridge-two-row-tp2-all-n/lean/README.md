# Lean formalisation

Lean 4 with Mathlib (`lean-toolchain`, `lake-manifest.json`). Everything below builds with no `sorry`, and each
headline theorem depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`
(`CheckClaims.lean`, `axiom-validation.txt`).

| Paper | Lean (namespace `Stembridge2Row`) | File |
|---|---|---|
| Theorem 1.1, two rows, `2 ≤ b < a` | `stembridge_two_row` | `Density.lean` |
| Lemma 2.1 (`φ^{(a,b)} = F_{a,b}`) | cited, not formalised: `Fab` is `F_{a,b}` | `Density.lean` |
| Lemma 2.2, positive case and density | `Fab_nonneg_of_pos`, `TP2_mul`, `K_TP2`, `K_zero` | `Density.lean` |
| (2.3) normalisation `wt_{A(q)} = W · κ` | `wt_A_eq`, `Sc_add` | `Weight.lean` |
| (2.4) on the parametrisation | `Fab_A_nonneg` | `Density.lean` |
| Lemma 3.1 (swap) | `expo_swap`, `W_swap` | `Weight.lean` |
| Lemma 3.3 (splitting) | `B_split`, `B_shrink`, `B_nest_le`, `B_add_ind_div` | `Basic.lean` |
| first crossing `c < n` | `fc_lt` | `Source.lean` |
| Lemma 4.1 (feasibility) | `feasible_src` | `Source.lean` |
| (4.2) telescoping | `sum_L` | `Source.lean` |
| the switch splits `σ` into an `a`-cycle and a `b`-cycle | `mp_target_X`, `mp_target_Y` | `Source.lean` |
| Lemma 5.1 (reconstruction) | `recon_X`, `recon_Y` | `Target.lean` |
| Lemma 5.2 (nesting) and (5.1) | `nest`, `sandwich_lt`, `sandwich_gt` | `Target.lean` |
| Section 6, the two cases | `elig_step` | `Balance.lean` |
| Section 6, the balance | `balance_from`, `balance_target` | `Balance.lean` |
| Section 6, the sum over targets | `source_le_target` | `Count.lean` |
| marked objects to cycle types | `sum_sources`, `sum_targets`, `minimalPeriod_eq_card` | `Bridge.lean` |

The formal theorem: for `2 ≤ b < a` and every real matrix `M` of order `a + b` with nonnegative entries and
nonnegative `2 × 2` minors (`TP2 M`), `0 ≤ Fab a b M`, where
`Fab a b M = ab · Σ_{cycleType σ = {a,b}} ∏ M i (σ i) − (a+b) · Σ_{cycleType σ = {a+b}} ∏ M i (σ i)`.

Differences from the paper, each also stated in its Section 7:

- The variables are real numbers `x c ≥ 1` instead of polynomial variables, so coefficientwise `⪰` becomes `≥`.
  Lemma 2.2 uses nothing more.
- The density step uses `K_ε = (ε^{|i−j|})` instead of `ε^{(i−j)^2}`; its `2 × 2` minors reduce to a linear
  inequality between exponents.
- Sources and targets are counted through minimal periods (`IsSource`, `IsTarget`). `source_le_target` holds for
  every `0 < b < a`, hooks included; the conversion to Mathlib's `cycleType` (`Bridge.lean`) needs `b ≥ 2`,
  because `cycleType` omits fixed points.

## Build

```
lake exe cache get
lake build
lake env lean CheckClaims.lean
```

## Mutation tests

`scripts/mutants.toml` plants 13 false statements, at least one in each main lemma (a coefficient `ab − 1`,
`TP₂` weakened to nonnegative entries, a strict inequality where equality holds at the all-ones matrix, a dropped
portion, an exponent off by one, a late switch in the reconstruction, and others). Each must make Lean fail,
and every untouched file must compile first:

```
cd scripts && python3 mutate.py mutants.toml
```

Result before release: 13/13 mutants rejected, all 8 controls pass.
