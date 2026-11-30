import LeanProofs.CosBound354383.Defs
import LeanProofs.CosBound354383.Reformulation
import LeanProofs.CosBound354383.Integrals
import LeanProofs.CosBound354383.Fourier
import LeanProofs.CosBound354383.UpperBound
import LeanProofs.CosBound354383.LowerBound
import LeanProofs.CosBound354383.Headline
import LeanProofs.CosBound354383.Criterion

/-!
# `|∑ x_k e^{ik}|² ≤ (2 + n/4) ∑ x_k²` (MO 354383): the non-computational core

`f = cos_+²`, `D n θ = ∑_{k=1}^n (f(k+θ) - 1/4)`, `E_n = sup_θ D n θ`,
`Z n x = ∑_{k=1}^n x_k e^{ik}`.

* `CosBound354383.Defs`: `cosPlus`, `f`, `D`, `Z`, `cosPlus_mul_cos`, `f_add_f_add_pi`,
  `f_periodic`, `D_eq`, `continuous_D`.
* `CosBound354383.Reformulation` (Section 1): `normSq_Z_le`, `sum_f_le_norm_Z`,
  `nonneg_of_pos`, `ineq_iff`, `question_iff` (the question at `n` iff `D n θ ≤ 2` for all `θ`),
  `exists_max`,
  `lambda_eq_max` (`λ_n = max_θ ∑ f(k+θ)`, attained by `x_k = cos_+(k+θ₀)`).
* `CosBound354383.Integrals`: `integral_cos_sq_mul_cos`, `integral_f_mul_period`,
  `integral_abs_cos_period`, `norm_geom_mul_abs_sin`, `sum_cos_four_pi`, `sin_odd_mul_pi_div_two`.
* `CosBound354383.Fourier` (Section 2): `R`, `coeff`, `fourierCoeff_fC`, `summable_fourierCoeff_fC`,
  `hasSum_f` (Fourier expansion of `cos_+²`).
* `CosBound354383.UpperBound` (Section 4): `B`, `T`, `sin_half_ne_zero`, `D_le_tsum`,
  `tsum_weighted_eq`, `low_part_eq`, `high_part_eq`, `upper_bound` (`E_n ≤ B_J + n T_J`),
  `question_of_B_T`.
* `CosBound354383.LowerBound` (Section 3, Codex): `G`, `G_antiperiodic`, `abs_G_le`,
  `integral_G_mul`, `integral_D_mul`, `lower_bound`.
* `CosBound354383.Headline`: `exists_sin_gt`, `fails_of_small_sin`, `fails_of_approx`.
* `CosBound354383.Criterion`: `bounded_of_summable`, `coeff_bound_of_bounded` (the Fourier-side
  halves of the criterion).

Not formalised (see `FORMALISATION_354383.md`): the 3000-term interval certificate and the range
lemma behind it, the Gottschalk–Hedlund identity `sup E_n = osc g`, the exact criterion
`sup E_n < ∞ ⇔ ∑_{odd q_r} q_{r+1}/q_r³ < ∞` in its continued-fraction form,
and the continued-fraction estimate
`|q_r/(2π) - p_r| < 1/q_{r+1}` (a hypothesis of `fails_of_approx`).
-/
