import LeanProofs.CosBound354383.Fourier
import LeanProofs.CosBound354383.Reformulation

/-!
# MO 354383, Section 4: the Fourier bound `E_n ≤ B_J + n T_J`

Insert the Fourier expansion of `f` into `D_n(θ) = ∑_{k ≤ n} (f(k+θ) - 1/4)` and bound each
harmonic:
`|∑_{k ≤ n} cos(m(k+θ))| ≤ 1/|sin(m/2)|` for `m ≤ J` (geometric sum; `sin(m/2) ≠ 0` because `π` is
irrational) and `≤ n` for `m > J`. With `J ≥ 2` this gives exactly the draft's
`B_J = 1/(4 sin 1) + ∑_{odd j ≤ J} 4/(π j |j² - 4| |sin(j/2)|)` and
`T_J = ∑_{odd j > J} 4/(π j |j² - 4|)`. The certified finite-range values (`B_J ≤ 1.31110621` for `J ≈ 10^1530`, hence `E_n ≤ 2` for
`n ≤ 10^3061`) are computations (`verify/certify.py`), not formalised here; the limit of `B_J` is
not claimed.
-/

open Real Finset

namespace CosBound354383

noncomputable section

/-- `B_J = 1/(4 sin 1) + ∑_{odd j ≤ J} 4/(π j |j² - 4| |sin(j/2)|)`. -/
def B (J : ℕ) : ℝ :=
  1 / (4 * sin 1) +
    ∑ j ∈ (range (J + 1)).filter Odd, 4 / (π * j * |(j : ℝ) ^ 2 - 4| * |sin (j / 2)|)

/-- `T_J = ∑_{odd j > J} 4/(π j |j² - 4|)`. -/
def T (J : ℕ) : ℝ := ∑' j : ℕ, if Odd j ∧ J < j then 4 / (π * j * |(j : ℝ) ^ 2 - 4|) else 0

/-- `sin(m/2) ≠ 0` for `m ≥ 1`, since `π` is irrational. -/
lemma sin_half_ne_zero (m : ℕ) (hm : m ≠ 0) : sin ((m : ℝ) / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hk
    exact hm (by exact_mod_cast (by linarith : (m : ℝ) = 0))
  apply irrational_pi.ne_rat ((m : ℚ) / (2 * k))
  push_cast
  field_simp
  linarith

lemma coeff_zero : coeff 0 = 0 := by simp [coeff]

lemma abs_coeff_odd {m : ℕ} (hm : Odd m) : |coeff m| = 4 / (π * m * |(m : ℝ) ^ 2 - 4|) := by
  have h2 : m ≠ 2 := by rintro rfl; exact absurd hm (Nat.not_odd_iff_even.2 even_two)
  simp only [coeff, h2, hm, ite_false, ite_true]
  rw [abs_div, abs_mul, abs_neg, sin_odd_mul_pi_div_two hm, abs_mul, abs_mul,
    abs_of_pos pi_pos, Nat.abs_cast]
  norm_num

lemma coeff_even {m : ℕ} (hm : ¬Odd m) (h2 : m ≠ 2) : coeff m = 0 := by
  simp [coeff, h2, hm]

lemma abs_coeff_le (m : ℕ) : |coeff m| ≤ 8 / π * (1 / (m : ℝ) ^ 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coeff_zero]
  · rw [coeff_eq m hm.ne', abs_div, abs_of_pos pi_pos]
    have := abs_R_le (m : ℤ) (by exact_mod_cast hm.ne')
    push_cast at this
    rw [Nat.abs_cast] at this
    calc |R m| / π ≤ 8 / (m : ℝ) ^ 3 / π := by gcongr
      _ = _ := by ring

lemma summable_abs_coeff : Summable fun m : ℕ => |coeff m| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) abs_coeff_le
    ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _)

/-- `|∑_{k=1}^n cos(m(k+θ))| ≤ |∑_{k=1}^n e^{imk}|`. -/
lemma abs_sum_cos_le_norm (n m : ℕ) (θ : ℝ) :
    |∑ k ∈ Icc 1 n, cos (m * (k + θ))| ≤
      ‖∑ k ∈ Icc 1 n, Complex.exp ((((m : ℝ) * k : ℝ) : ℂ) * Complex.I)‖ := by
  have : ∑ k ∈ Icc 1 n, cos (m * (k + θ)) = (Complex.exp ((((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
      ∑ k ∈ Icc 1 n, Complex.exp ((((m : ℝ) * k : ℝ) : ℂ) * Complex.I)).re := by
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add, show (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I +
      (((m : ℝ) * k : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (k + θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [this]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Low harmonics: `|∑_{k=1}^n cos(m(k+θ))| ≤ 1/|sin(m/2)|` for `m ≥ 1`. -/
lemma abs_sum_cos_le_inv (n m : ℕ) (hm : m ≠ 0) (θ : ℝ) :
    |∑ k ∈ Icc 1 n, cos (m * (k + θ))| ≤ 1 / |sin ((m : ℝ) / 2)| := by
  have hs : 0 < |sin ((m : ℝ) / 2)| := abs_pos.2 (sin_half_ne_zero m hm)
  have hg := norm_geom_mul_abs_sin n m
  rw [le_div_iff₀ hs]
  calc |∑ k ∈ Icc 1 n, cos (m * (k + θ))| * |sin ((m : ℝ) / 2)|
      ≤ ‖∑ k ∈ Icc 1 n, Complex.exp ((((m : ℝ) * k : ℝ) : ℂ) * Complex.I)‖ * |sin ((m : ℝ) / 2)| :=
        mul_le_mul_of_nonneg_right (abs_sum_cos_le_norm n m θ) hs.le
    _ = |sin (n * m / 2)| := hg
    _ ≤ 1 := abs_sin_le_one _

/-- High harmonics: `|∑_{k=1}^n cos(m(k+θ))| ≤ n`. -/
lemma abs_sum_cos_le_n (n m : ℕ) (θ : ℝ) : |∑ k ∈ Icc 1 n, cos (m * (k + θ))| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Icc 1 n, |cos (m * (k + θ))| ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) :=
        sum_le_sum fun _ _ => abs_cos_le_one _
    _ = n := by simp

/-- The weight of harmonic `m`: `1/|sin(m/2)|` up to `J`, `n` beyond. -/
def w (n J m : ℕ) : ℝ := if m ≤ J then 1 / |sin ((m : ℝ) / 2)| else n

lemma w_nonneg (n J m : ℕ) : 0 ≤ w n J m := by unfold w; split_ifs <;> positivity

lemma w_le (n J m : ℕ) : w n J m ≤ n + ∑ i ∈ range (J + 1), 1 / |sin ((i : ℝ) / 2)| := by
  unfold w
  split_ifs with h
  · have : 1 / |sin ((m : ℝ) / 2)| ≤ ∑ i ∈ range (J + 1), 1 / |sin ((i : ℝ) / 2)| :=
      single_le_sum (f := fun i : ℕ => 1 / |sin ((i : ℝ) / 2)|) (fun _ _ => by positivity)
        (mem_range.2 (by omega))
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have : 0 ≤ ∑ i ∈ range (J + 1), 1 / |sin ((i : ℝ) / 2)| := sum_nonneg fun _ _ => by positivity
    linarith

lemma summable_weighted (n J : ℕ) : Summable fun m => |coeff m| * w n J m :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (w_nonneg _ _ _))
    (fun m => mul_le_mul_of_nonneg_left (w_le n J m) (abs_nonneg _))
    (summable_abs_coeff.mul_right _)

/-- `D_n(θ) ≤ ∑_m |coeff m| w_m`. -/
theorem D_le_tsum (n J : ℕ) (θ : ℝ) : D n θ ≤ ∑' m, |coeff m| * w n J m := by
  have hk : ∀ k ∈ Icc 1 n, HasSum (fun m : ℕ => coeff m * cos (m * ((k : ℝ) + θ)))
      (f (k + θ) - 1 / 4) := fun k _ => hasSum_f _
  have hs := hasSum_sum hk
  refine hasSum_le (fun m => ?_) hs (summable_weighted n J).hasSum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coeff_zero]
  rw [← mul_sum]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold w
  split_ifs
  · exact abs_sum_cos_le_inv n m hm.ne' θ
  · exact abs_sum_cos_le_n n m θ

/-- The weighted sum splits into the low part and `n` times the high tail. -/
theorem tsum_weighted_eq (n J : ℕ) : ∑' m, |coeff m| * w n J m =
    (∑ m ∈ range (J + 1), |coeff m| / |sin ((m : ℝ) / 2)|) +
      n * ∑' m : ℕ, (if J < m then |coeff m| else 0) := by
  have hsplit : ∀ m, |coeff m| * w n J m =
      (if m ≤ J then |coeff m| / |sin ((m : ℝ) / 2)| else 0) +
        n * (if J < m then |coeff m| else 0) := by
    intro m; unfold w
    split_ifs with h1 h2 h2 <;> first | omega | ring
  have hs1 : Summable fun m : ℕ => if m ≤ J then |coeff m| / |sin ((m : ℝ) / 2)| else 0 :=
    summable_of_ne_finset_zero (s := range (J + 1)) fun m hm => by
      rw [mem_range] at hm; rw [ite_eq_right (by omega)]
  have hs2 : Summable fun m : ℕ => if J < m then |coeff m| else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> simp) summable_abs_coeff
  simp_rw [hsplit]
  rw [hs1.tsum_add (hs2.mul_left _), tsum_mul_left,
    tsum_eq_sum (s := range (J + 1)) fun m hm => by
      rw [mem_range] at hm; rw [ite_eq_right (by omega)]]
  congr 1
  exact sum_congr rfl fun m hm => by rw [mem_range] at hm; rw [ite_eq_left (by omega)]

/-- The low part equals `B_J` (for `J ≥ 2`). -/
theorem low_part_eq (J : ℕ) (hJ : 2 ≤ J) :
    ∑ m ∈ range (J + 1), |coeff m| / |sin ((m : ℝ) / 2)| = B J := by
  have hpt : ∀ m : ℕ, |coeff m| / |sin ((m : ℝ) / 2)| =
      (if m = 2 then 1 / (4 * sin 1) else 0) +
        (if Odd m then 4 / (π * m * |(m : ℝ) ^ 2 - 4| * |sin (m / 2)|) else 0) := by
    intro m
    by_cases h2 : m = 2
    · subst h2
      have hs : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])
      simp only [coeff, ite_true, Nat.not_odd_iff_even.2 even_two, ite_false, add_zero]
      norm_num
      rw [abs_of_pos hs]; ring
    · by_cases ho : Odd m
      · rw [abs_coeff_odd ho, ite_eq_right h2, ite_eq_left ho, zero_add, div_div]
      · rw [coeff_even ho h2, ite_eq_right h2, ite_eq_right ho]; simp
  rw [sum_congr rfl fun m _ => hpt m, sum_add_distrib, sum_ite_eq',
    ite_eq_left (mem_range.2 (by omega)), ← sum_filter]
  rfl

/-- The high tail equals `T_J` (for `J ≥ 2`). -/
theorem high_part_eq (J : ℕ) (hJ : 2 ≤ J) :
    ∑' m : ℕ, (if J < m then |coeff m| else 0) = T J := by
  unfold T
  congr 1
  funext m
  by_cases hm : J < m
  · by_cases ho : Odd m
    · rw [ite_eq_left hm, ite_eq_left ⟨ho, hm⟩, abs_coeff_odd ho]
    · rw [ite_eq_left hm, ite_eq_right (fun h => ho h.1), coeff_even ho (by omega), abs_zero]
  · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2)]

/-- **The Fourier bound** `E_n ≤ B_J + n T_J` for every `J ≥ 2`, `n` and `θ`. -/
theorem upper_bound (n J : ℕ) (hJ : 2 ≤ J) (θ : ℝ) : D n θ ≤ B J + n * T J := by
  have := D_le_tsum n J θ
  rwa [tsum_weighted_eq, low_part_eq J hJ, high_part_eq J hJ] at this

/-- Bridge to the certificate: if `B_J + n T_J ≤ 2` for some `J ≥ 2`, the question's inequality
holds at `n` for all `x_k > 0`. The certificate (`verify/certify.py`) supplies such bounds for
every
`n ≤ 10^3061`; that computation, and the range lemma it uses to bound `B_J` for `J ≈ 10^1530`, are
not formalised. -/
theorem question_of_B_T (n J : ℕ) (hJ : 2 ≤ J) (h : B J + n * T J ≤ 2) (x : ℕ → ℝ)
    (hx : ∀ k ∈ Icc 1 n, 0 < x k) :
    ‖Z n x‖ ^ 2 ≤ (2 + n / 4) * ∑ k ∈ Icc 1 n, x k ^ 2 :=
  (question_iff n).2 (fun θ => (upper_bound n J hJ θ).trans h) x hx

end

end CosBound354383
