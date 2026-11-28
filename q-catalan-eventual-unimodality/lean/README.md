# Lean formalisation

A Lean 4 project (toolchain `leanprover/lean4:v4.34.0`, Mathlib pinned in `lake-manifest.json`) for the elementary
steps of the paper. There is no `sorry`, no added axiom and no `native_decide`; `CheckClaims.lean` prints the axioms
of every result listed below, and each depends only on `propext`, `Classical.choice` and `Quot.sound`
(`axiom-validation.txt`, from an isolated build: `build-validation.log`). `SOURCE-SNAPSHOT.json` records the
source commit and a hash of every file.

Dyck words are lists of steps (`List Bool`, `true` = up); `QCompare.DL n` is the set of Dyck words of semilength
`n`, and `ListSwap.J n l = n² − W l` is the area.

| paper | Lean (namespace `Staircase`) |
|---|---|
| Proposition 5.1 (the inequality on area words) | `v15` |
| Lemma 9.4 (norm identity, injectivity of the up map) | `Boolean.norm_identity`, `Boolean.up_injective` |
| type monotonicity under hereditary counting | `Pouzet.types_mono` |
| Lemmas 9.2, 9.3 and Theorem 9.1 (partitions in the staircase) | `StairTypes.stairPart_mono` |
| identities (1), (2), (3) (product law) | `ProductLaw.area_eq`, `ProductLaw.weight_eq`, `ProductLaw.ratio` |
| reflection in a strip, Dyck count, exact height tail | `Reflection.strip_formula`, `Reflection.dyck_count`, `Reflection.tail_count` |
| binomial second difference and Gaussian bound | `second_difference`, `choose_gauss` |
| Lemma A: `P(M ≥ h) ≤ 18432 e^{−h²/(8n)}` | `TailBound.height_tail` |
| exponential moment from a sub-Gaussian tail | `ExpMoment.exp_moment` |
| Fourier inversion on ℤ and the bound (41) | `Fourier.fourier_inversion`, `Fourier.adjacent_diff_le` |
| one-step bound in Lemma 8.10 | `StepIneq.step_bound`, `StepIneq.step_bound_logit` |
| binomial and bridge estimates of Section 3 | `BinomBounds.p_le_sqrt`, `BinomBounds.p_ratio_le`, `BinomBounds.p_ge`, `BridgeReflection.hit_count`, `TwoBarrier.two_barrier` |
| Lemma 3.5 (swap involutions) | `Swap.swap_bound`, `ListSwap.list_swap_bound` |
| Lemma 3.6 (comparison with the conditioned walk) | `QChain.Q_low`, `QJump.Q_jump`, `QCompare.Q_compare` |
| Proposition 3.4 (tube estimate) | `ChunkTube.chunk_count`, `Tube.tube` |
| Lemma 3.8 (useful blocks) | `Useful.useful_count` |
| conditioning on block heights in the proof of Theorem 3.1 | `BlockProd.block_prod` |
| Lemma 3.7 | `Nice.nice_lemma` |
| the two frequency ranges | `SmallFreq.small_freq`, `LargeFreq.large_freq` |
| **Theorem 3.1** (uniform characteristic-function bound, `C₁ = 2²⁵`, `c₁ = 2^{−(E+13)}`) | `CFBound.cf_bound` |
| three-lines transfer, abstract form | `three_lines_transfer`, `lemmaB` |
| **Lemma 8.8** (Theorem 3.1 transferred to the tilted laws) | `TiltedCF.lemma_threelines` |
| Lemma 5.2(b) (path expansion, for the truncation of `K_w` to heights `≤ H`, `H ≥ 2n`) | `JacobiPath.jacobi_path` |
| Lemma 5.3 (`b_n(j) > 0` for `0 ≤ j ≤ N`, on Dyck words) | `Positive.b_pos` |
| Lemma 8.2 (reversal) and (31) (the Dyck split) | `Reversal.weight_rho`, `Reversal.W_rho`, `Reversal.S_rho`, `Reversal.dyck_split` |
| Lemma 8.3 (the product saddle) | `Saddle.hasDerivAt_M`, `Saddle.continuous_deriv_M`, `Saddle.M_upper`, `Saddle.M_tanh`, `Saddle.M_four_div_n`, `Saddle.mean_W` |
| Lemma 8.5 (survival; the finite-horizon bound in place of the infinite-walk identity, which is not formalised) | `Survival.sv_ge`, `Survival.survival_upper`, `SurvivalB.prob_E1_ge`, `SurvivalB.prob_E1_le`, `SurvivalB.prob_E12`, `SurvivalB.prob_E_bounds` |
| Lemma 8.6 (concentration under `E_K`) | `Concentration.conc_a`, `Concentration.conc_b` |
| Lemma 8.7 for the uniform Dyck law (`𝔼e^{tM}`, `J ≤ nM`, `𝔼e^{σJ}`) and Corollary 8.9 | `HighFreq.exp_moment_M`, `HighFreq.J_le_nM`, `HighFreq.exp_moment_J`, `HighFreq.high_freq` |
| Lemma 8.10 (Lemma C), with Harris's inequality | `Violations.harris`, `Violations.prob_VL`, `Violations.prob_E1_VL`, `Violations.prob_E2_VR` |
| the order-theoretic step of the proof of Theorem 1.1, for integer endpoints `A ≤ B ≤ B₂ ≤ N`, `B + 1 ≤ D` | `Assembly.unimodal_of_pieces` |

`BlockSwap.lean` is a `Fin`-indexed version of Lemma 3.5 kept for reference; the main path uses `ListSwap`.

In `Survival` and `Violations`, optional stopping and Doob's inequality are replaced by finite statements proved by
induction on the first step (`Violations.hit_exp`: a walk whose steps satisfy `p e^{-u} + (1-p) e^{u} ≤ ρ`, `ρ ≥ 1`,
reaches `-1` from height `x` within `m` steps with probability at most `e^{-u(x+1)} ρ^m`); Hoeffding's lemma is
used in Mathlib's form (`Concentration.hoeffding_bern`). Not formalised: Lemma 8.4 (Fourier smoothing) and
Theorem 8.1, and the analytic core (Theorems 4.2, 5.6, 6.2, 7.1).

## Mutation suites

`scripts/` holds one suite per Lean file (`staircase_<file>.toml`, 194 mutants in 40 suites) and the runner `mutate.py`.
Each mutant replaces a stated result by a stronger, false claim (the comment on each says why it is false), and
each must make Lean fail, while the untouched file must compile. `run_mutants.py` runs all suites, resumably:

```
lake build
cd scripts && python3 run_mutants.py          # results in mutation-progress.json, logs in mutation-logs/
python3 run_mutants.py --status
```

The release run (28 November 2026, about 80 minutes) rejected all 194 mutants with every control passing: `scripts/mutation-progress.json`, full logs in `scripts/mutation-logs/`.

## Reproduce

```
lake exe cache get
lake build
lake env lean CheckClaims.lean
```
