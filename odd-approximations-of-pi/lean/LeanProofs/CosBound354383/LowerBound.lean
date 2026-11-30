import LeanProofs.CosBound354383.Integrals

/-!
# MO 354383, Section 3: the matching lower bound (Codex)

For odd `j ≥ 3` and every `n`, if `D n θ ≤ C` for all `θ` (that is, `E_n ≤ C`), then
`|sin(nj/2)| / (j (j² - 4) |sin(j/2)|) ≤ C`.

Route of the draft: average `D_n` over the vertices of a regular `j`-gon to get `G`; `G ≤ E_n`;
`G(θ + π/j) = -G(θ)`, so `|G| ≤ E_n`; the `j`-th Fourier coefficient of `G` is that of `D_n`, namely
`f̂(j) ∑_{k ≤ n} e^{ijk}`; and `‖G‖_∞ ≥ (π/2)|Ĝ(j)|`.

Two local simplifications, both on the route. The antiperiodicity is proved without the Fourier
series of `f`: the `2j` points `θ + πw/j` split into `j` pairs `{y, y + π}` (this uses `j` odd), and
`f y + f (y + π) = cos² y`, whose average over a `j`-gon is `1/2` because `j ∤ 2`. The coefficient
bound `‖G‖_∞ ≥ (π/2)|Ĝ(j)|` is the estimate
`|∫_0^{2π} G cos(jθ + ψ)| ≤ ‖G‖_∞ ∫_0^{2π} |cos(jθ + ψ)|`,
and the last integral is `4`.
-/

open Real Finset intervalIntegral

namespace CosBound354383

noncomputable section

lemma D_periodic (n : ℕ) : Function.Periodic (D n) (2 * π) := fun θ => by
  unfold D
  refine sum_congr rfl fun k _ => ?_
  rw [← add_assoc, f_periodic]

/-- The average of `D_n` over the vertices of a regular `j`-gon. -/
def G (n j : ℕ) (θ : ℝ) : ℝ := (∑ v ∈ range j, D n (θ + 2 * π * v / j)) / j

lemma continuous_G (n j : ℕ) : Continuous (G n j) :=
  (continuous_finsetSum _ fun _ _ => (continuous_D n).comp
    (continuous_id.add continuous_const)).div_const _

lemma G_le {n j : ℕ} (hj : 1 ≤ j) {C : ℝ} (hC : ∀ θ, D n θ ≤ C) (θ : ℝ) : G n j θ ≤ C := by
  unfold G
  rw [div_le_iff₀ (by positivity)]
  calc ∑ v ∈ range j, D n (θ + 2 * π * v / j) ≤ ∑ _v ∈ range j, C := sum_le_sum fun v _ => hC _
    _ = C * j := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Rotating the vertices of a regular `j`-gon by `c` steps does not change the sum. -/
lemma sum_shift (g : ℝ → ℝ) (hg : Function.Periodic g (2 * π)) (j : ℕ) (hj : 1 ≤ j) (y : ℝ)
    (c : ℕ) : ∑ v ∈ range j, g (y + 2 * π * ((v : ℝ) + c) / j) =
      ∑ v ∈ range j, g (y + 2 * π * v / j) := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    set F : ℕ → ℝ := fun v => g (y + 2 * π * ((v : ℝ) + c) / j) with hF
    have h1 := sum_range_succ F j
    have h2 := sum_range_succ' F j
    have hFj : F j = F 0 := by
      simp only [hF]
      rw [show y + 2 * π * ((j : ℝ) + c) / j = y + 2 * π * (((0 : ℕ) : ℝ) + c) / j + 2 * π by
        field_simp; push_cast; ring]
      exact hg _
    have hs : ∀ v : ℕ, F (v + 1) = g (y + 2 * π * ((v : ℝ) + ((c + 1 : ℕ) : ℝ)) / j) := by
      intro v; simp only [hF]; push_cast; ring_nf
    simp_rw [← hs]
    linarith

/-- The `2j`-gon pairs up into antipodal pairs (`j` odd), so `∑_v (f(y_v) + f(y_v + π/j)) = j/2`. -/
lemma pair_sum (j : ℕ) (hj : 3 ≤ j) (hodd : Odd j) (y : ℝ) :
    ∑ v ∈ range j, (f (y + 2 * π * v / j) + f (y + π / j + 2 * π * v / j)) = j / 2 := by
  obtain ⟨m, hm⟩ := hodd
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hshift := sum_shift f f_periodic j (by omega) (y + π / j) m
  have hpt : ∀ v : ℕ, y + π / j + 2 * π * ((v : ℝ) + m) / j = (y + 2 * π * v / j) + π := by
    intro v
    have : (j : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    field_simp
    rw [this]; ring
  rw [sum_add_distrib, ← hshift]
  simp_rw [hpt]
  rw [← sum_add_distrib]
  simp_rw [f_add_f_add_pi, cos_sq]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  have hc := sum_cos_four_pi j hj (2 * y)
  have : ∑ v ∈ range j, cos (2 * (y + 2 * π * v / j)) =
      ∑ v ∈ range j, cos (2 * y + 4 * π * v / j) :=
    sum_congr rfl fun v _ => by ring_nf
  rw [this, hc]
  ring

/-- Antiperiodicity `G(θ + π/j) = -G(θ)` for odd `j ≥ 3`. -/
lemma G_antiperiodic (n j : ℕ) (hj : 3 ≤ j) (hodd : Odd j) (θ : ℝ) :
    G n j (θ + π / j) = -G n j θ := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  rw [eq_neg_iff_add_eq_zero]
  unfold G
  rw [← add_div, div_eq_zero_iff]
  left
  rw [← sum_add_distrib]
  unfold D
  have : ∀ v : ℕ, (∑ k ∈ Icc 1 n, (f (k + (θ + π / j + 2 * π * v / j)) - 1 / 4)) +
      ∑ k ∈ Icc 1 n, (f (k + (θ + 2 * π * v / j)) - 1 / 4) =
      ∑ k ∈ Icc 1 n,
        ((f ((k + θ) + 2 * π * v / j) + f ((k + θ) + π / j + 2 * π * v / j)) - 1 / 2) := by
    intro v
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show (k : ℝ) + (θ + π / j + 2 * π * v / j) = k + θ + π / j + 2 * π * v / j by ring,
      show (k : ℝ) + (θ + 2 * π * v / j) = k + θ + 2 * π * v / j by ring]
    ring
  simp_rw [this]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  rw [sum_sub_distrib, pair_sum j hj hodd, sum_const, card_range, nsmul_eq_mul]
  ring

lemma abs_G_le {n j : ℕ} (hj : 3 ≤ j) (hodd : Odd j) {C : ℝ} (hC : ∀ θ, D n θ ≤ C) (θ : ℝ) :
    |G n j θ| ≤ C := by
  rw [abs_le]
  refine ⟨?_, G_le (by omega) hC θ⟩
  have := G_le (j := j) (by omega) hC (θ + π / j)
  rw [G_antiperiodic n j hj hodd] at this
  linarith

/-- `∫_0^{2π} f(k + θ) cos(jθ + ψ) dθ = K_j cos(ψ - jk)`. -/
lemma integral_f_shift_mul (j : ℕ) (hj : 3 ≤ j) (k ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), f (k + θ) * cos (j * θ + ψ) =
      -4 * sin (j * π / 2) * cos (ψ - j * k) / (j * (j ^ 2 - 4)) := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  set β := ψ - j * k
  have hper : Function.Periodic (fun u => f u * cos (j * u + β)) (2 * π) := fun u => by
    simp only
    rw [f_periodic, show (j : ℝ) * (u + 2 * π) + β = j * u + β + j * (2 * π) by ring,
      cos_add_nat_mul_two_pi]
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), f (k + θ) * cos (j * θ + ψ) =
      ∫ θ in (0 : ℝ)..(2 * π), (fun u => f u * cos (j * u + β)) (θ + k) := by
    refine integral_congr fun θ _ => ?_
    simp only [β]
    rw [add_comm θ k]; ring_nf
  rw [h1, integral_comp_add_right (fun u => f u * cos (j * u + β)) k, zero_add, add_comm (2 * π) k,
    hper.intervalIntegral_add_eq k (-(π / 2)),
    integral_f_mul_cos j β (by positivity) (by linarith) (by linarith)]

/-- `∫_0^{2π} D_n(θ) cos(jθ + ψ) dθ = K_j ∑_k cos(ψ - jk)`. -/
lemma integral_D_mul (n j : ℕ) (hj : 3 ≤ j) (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), D n θ * cos (j * θ + ψ) =
      -4 * sin (j * π / 2) / (j * (j ^ 2 - 4)) * ∑ k ∈ Icc 1 n, cos (ψ - j * k) := by
  have hf := continuous_f
  have hint : ∀ k : ℕ, IntervalIntegrable (fun θ => (f (k + θ) - 1 / 4) * cos (j * θ + ψ))
      MeasureTheory.volume 0 (2 * π) := fun k =>
    (by fun_prop : Continuous fun θ => (f (k + θ) - 1 / 4) * cos (j * θ + ψ)).intervalIntegrable _ _
  unfold D
  simp_rw [sum_mul]
  rw [integral_finsetSum fun k _ => hint k, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [sub_mul]
  have hc1 : Continuous fun θ => f (k + θ) * cos (j * θ + ψ) := by fun_prop
  rw [integral_sub (hc1.intervalIntegrable _ _) ((by fun_prop :
        Continuous fun θ : ℝ => 1 / 4 * cos (j * θ + ψ)).intervalIntegrable _ _),
    integral_const_mul, integral_cos_mul_add j (by omega), integral_f_shift_mul j hj]
  ring

/-- `∫_0^{2π} G cos(jθ + ψ) = ∫_0^{2π} D_n cos(jθ + ψ)`: each vertex shift `2πv/j` leaves
`cos(jθ + ψ)` unchanged. -/
lemma integral_G_mul (n j : ℕ) (hj : 3 ≤ j) (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), G n j θ * cos (j * θ + ψ) =
      ∫ θ in (0 : ℝ)..(2 * π), D n θ * cos (j * θ + ψ) := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun θ => D n θ * cos (j * θ + ψ) := (continuous_D n).mul (by fun_prop)
  have hper : Function.Periodic (fun θ => D n θ * cos (j * θ + ψ)) (2 * π) := fun θ => by
    simp only
    rw [D_periodic, show (j : ℝ) * (θ + 2 * π) + ψ = j * θ + ψ + j * (2 * π) by ring,
      cos_add_nat_mul_two_pi]
  have hv : ∀ v : ℕ, ∫ θ in (0 : ℝ)..(2 * π), D n (θ + 2 * π * v / j) * cos (j * θ + ψ) =
      ∫ θ in (0 : ℝ)..(2 * π), D n θ * cos (j * θ + ψ) := by
    intro v
    have : ∀ θ : ℝ, D n (θ + 2 * π * v / j) * cos (j * θ + ψ) =
        (fun θ => D n θ * cos (j * θ + ψ)) (θ + 2 * π * v / j) := by
      intro θ
      simp only
      rw [show (j : ℝ) * (θ + 2 * π * v / j) + ψ = j * θ + ψ + v * (2 * π) by field_simp; ring,
        cos_add_nat_mul_two_pi]
    rw [integral_congr fun θ _ => this θ,
      integral_comp_add_right (fun θ => D n θ * cos (j * θ + ψ)) (2 * π * v / j), zero_add,
      add_comm (2 * π), hper.intervalIntegral_add_eq _ 0, zero_add]
  unfold G
  simp_rw [div_mul_eq_mul_div, sum_mul]
  have hD := continuous_D n
  rw [intervalIntegral.integral_div, integral_finsetSum fun (v : ℕ) _ =>
    (by fun_prop :
      Continuous fun θ => D n (θ + 2 * π * (v : ℝ) / j) * cos (j * θ + ψ)).intervalIntegrable _ _]
  simp_rw [hv]
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- With `S = ∑_{k=1}^n e^{ijk}` and `ψ = arg S`, `∑_k cos(ψ - jk) = |S|`. -/
lemma sum_cos_arg (n : ℕ) (j : ℝ) :
    ∑ k ∈ Icc 1 n,
        cos (Complex.arg (∑ k ∈ Icc 1 n, Complex.exp ((j * k : ℝ) * Complex.I)) - j * k) =
      ‖∑ k ∈ Icc 1 n, Complex.exp ((j * k : ℝ) * Complex.I)‖ := by
  set S := ∑ k ∈ Icc 1 n, Complex.exp ((j * k : ℝ) * Complex.I)
  rw [← re_exp_neg_arg_mul S]
  simp only [S, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_add, show
    ((-Complex.arg S : ℝ) : ℂ) * Complex.I + ((j * k : ℝ) : ℂ) * Complex.I =
    ((-(Complex.arg S - j * k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, cos_neg]

/-- **Codex's lower bound.** For odd `j ≥ 3` and every `n`: if `D n θ ≤ C` for every `θ`
(`E_n ≤ C`), then `|sin(nj/2)| / (j (j² - 4) |sin(j/2)|) ≤ C`. -/
theorem lower_bound (n j : ℕ) (hj : 3 ≤ j) (hodd : Odd j) (C : ℝ) (hC : ∀ θ, D n θ ≤ C) :
    |sin (n * j / 2)| / (j * (j ^ 2 - 4) * |sin (j / 2)|) ≤ C := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hA : 0 < (j : ℝ) * (j ^ 2 - 4) := by nlinarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (abs_G_le hj hodd hC 0)
  set S := ∑ k ∈ Icc 1 n, Complex.exp (((j : ℝ) * k : ℝ) * Complex.I)
  set ψ := Complex.arg S
  -- the Fourier integral of `G` against `cos(jθ + ψ)`
  have hI : ∫ θ in (0 : ℝ)..(2 * π), G n j θ * cos (j * θ + ψ) =
      -4 * sin (j * π / 2) / (j * (j ^ 2 - 4)) * ‖S‖ := by
    rw [integral_G_mul n j hj, integral_D_mul n j hj, sum_cos_arg]
  -- `|∫ G cos(jθ + ψ)| ≤ C ∫ |cos(jθ + ψ)| = 4C`
  have hle : |∫ θ in (0 : ℝ)..(2 * π), G n j θ * cos (j * θ + ψ)| ≤ 4 * C := by
    calc |∫ θ in (0 : ℝ)..(2 * π), G n j θ * cos (j * θ + ψ)|
        ≤ ∫ θ in (0 : ℝ)..(2 * π), |G n j θ * cos (j * θ + ψ)| :=
          abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * π), C * |cos (j * θ + ψ)| := by
          refine integral_mono_on (by positivity) ?_ ?_ fun θ _ => ?_
          · exact ((continuous_G n j).mul (by fun_prop)).abs.intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun θ : ℝ => C * |cos (j * θ + ψ)|).intervalIntegrable
              _ _
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_G_le hj hodd hC θ) (abs_nonneg _)
      _ = 4 * C := by rw [integral_const_mul, integral_abs_cos_period j (by omega)]; ring
  have key : |-4 * sin (j * π / 2) / (j * (j ^ 2 - 4)) * ‖S‖| = 4 / (j * (j ^ 2 - 4)) * ‖S‖ := by
    rw [abs_mul, abs_div, abs_mul, sin_odd_mul_pi_div_two hodd, abs_of_pos hA, abs_norm]
    norm_num
  rw [hI, key] at hle
  -- `|S| ≤ C j (j² - 4)`
  have hS : ‖S‖ ≤ C * (j * (j ^ 2 - 4)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA] at hle
    linarith
  have hgeom := norm_geom_mul_abs_sin n j
  rcases (abs_nonneg (sin (j / 2 : ℝ))).lt_or_eq with hs | hs
  · rw [div_le_iff₀ (by positivity), ← hgeom]
    calc ‖S‖ * |sin (j / 2)| ≤ C * (j * (j ^ 2 - 4)) * |sin (j / 2)| :=
          mul_le_mul_of_nonneg_right hS (abs_nonneg _)
      _ = _ := by ring
  · rw [← hs, mul_zero, div_zero]; exact hC0

end

end CosBound354383
