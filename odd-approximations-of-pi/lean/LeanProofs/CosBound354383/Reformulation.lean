import LeanProofs.CosBound354383.Defs

/-!
# MO 354383, Section 1: the exact reformulation

For `x ≥ 0`, `|∑ x_k e^{ik}| = max_θ ∑ x_k cos(k+θ) ≤ max_θ ∑ x_k cos_+(k+θ)`, and
Cauchy–Schwarz gives `|∑ x_k e^{ik}|² ≤ (∑ x_k²) ∑ f(k+θ)` for one `θ`.
Equality is attained by `x_k = cos_+(k+θ)`, so
`λ_n = sup_{x ≥ 0} |∑ x_k e^{ik}|² / ∑ x_k² = max_θ ∑ f(k+θ)`. The question's `x_k > 0` gives the
same supremum (perturb by `ε`). Hence the question's inequality at `n` is equivalent to
`D n θ ≤ 2` for every `θ`.
-/

open Real Finset

namespace CosBound354383

noncomputable section

/-- `Re (e^{iθ} Z) = ∑ x_k cos (k + θ)`. -/
lemma re_exp_mul_Z (n : ℕ) (x : ℕ → ℝ) (θ : ℝ) :
    (Complex.exp (θ * Complex.I) * Z n x).re = ∑ k ∈ Icc 1 n, x k * cos (k + θ) := by
  unfold Z
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  have : Complex.exp (θ * Complex.I) * ((x k : ℂ) * Complex.exp (k * Complex.I)) =
      (x k : ℂ) * Complex.exp (((k + θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Upper half of the reformulation: for `x ≥ 0` there is `θ` with
`|∑ x_k e^{ik}|² ≤ (∑ x_k²) · ∑ f(k+θ)`. -/
theorem normSq_Z_le (n : ℕ) (x : ℕ → ℝ) (hx : ∀ k ∈ Icc 1 n, 0 ≤ x k) :
    ∃ θ : ℝ, ‖Z n x‖ ^ 2 ≤ (∑ k ∈ Icc 1 n, x k ^ 2) * ∑ k ∈ Icc 1 n, f (k + θ) := by
  set z := Z n x
  refine ⟨-Complex.arg z, ?_⟩
  have hnorm : ‖z‖ = ∑ k ∈ Icc 1 n, x k * cos (k + -Complex.arg z) := by
    rw [← re_exp_mul_Z, re_exp_neg_arg_mul]
  have h1 : ‖z‖ ≤ ∑ k ∈ Icc 1 n, x k * cosPlus (k + -Complex.arg z) := by
    rw [hnorm]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (cos_le_cosPlus _) (hx k hk)
  have h2 := sum_mul_sq_le_sq_mul_sq (Icc 1 n) x (fun k => cosPlus (k + -Complex.arg z))
  calc ‖z‖ ^ 2 ≤ (∑ k ∈ Icc 1 n, x k * cosPlus (k + -Complex.arg z)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [f] using h2

/-- Equality half: with `x_k = cos_+(k+θ)`, `|∑ x_k e^{ik}| ≥ ∑ f(k+θ) = ∑ x_k²`. -/
theorem sum_f_le_norm_Z (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Icc 1 n, f (k + θ) ≤ ‖Z n (fun k => cosPlus (k + θ))‖ := by
  calc ∑ k ∈ Icc 1 n, f (k + θ)
      = (Complex.exp (θ * Complex.I) * Z n (fun k => cosPlus (k + θ))).re := by
        rw [re_exp_mul_Z]; exact sum_congr rfl fun k _ => (cosPlus_mul_cos _).symm
    _ ≤ ‖Complex.exp (θ * Complex.I) * Z n (fun k => cosPlus (k + θ))‖ := Complex.re_le_norm _
    _ = ‖Z n (fun k => cosPlus (k + θ))‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma sum_cosPlus_sq (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Icc 1 n, cosPlus (k + θ) ^ 2 = ∑ k ∈ Icc 1 n, f (k + θ) := rfl

/-- The inequality with constant `C` over `x ≥ 0` follows from the one over `x > 0`
(perturb `x` by `ε > 0` and let `ε → 0`). -/
theorem nonneg_of_pos (n : ℕ) (C : ℝ)
    (h : ∀ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 < x k) → ‖Z n x‖ ^ 2 ≤ C * ∑ k ∈ Icc 1 n, x k ^ 2)
    (x : ℕ → ℝ) (hx : ∀ k ∈ Icc 1 n, 0 ≤ x k) :
    ‖Z n x‖ ^ 2 ≤ C * ∑ k ∈ Icc 1 n, x k ^ 2 := by
  have hc : Continuous fun ε : ℝ =>
      C * (∑ k ∈ Icc 1 n, (x k + ε) ^ 2) - ‖Z n (fun k => x k + ε)‖ ^ 2 := by
    unfold Z; push_cast; fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ C * (∑ k ∈ Icc 1 n, (x k + ε) ^ 2) - ‖Z n (fun k => x k + ε)‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact sub_nonneg.2 (h _ fun k hk => add_pos_of_nonneg_of_pos (hx k hk) hε)
  have := ge_of_tendsto hlim hev
  simp only [add_zero] at this
  linarith

/-- Exact reformulation, level form: for `C ≥ 0`, the inequality
`|∑ x_k e^{ik}|² ≤ C ∑ x_k²` for all `x_k > 0` holds iff `∑ f(k+θ) ≤ C` for all `θ`. -/
theorem ineq_iff (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∀ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 < x k) → ‖Z n x‖ ^ 2 ≤ C * ∑ k ∈ Icc 1 n, x k ^ 2) ↔
      ∀ θ : ℝ, ∑ k ∈ Icc 1 n, f (k + θ) ≤ C := by
  constructor
  · intro h θ
    set F := ∑ k ∈ Icc 1 n, f (k + θ)
    have hF0 : 0 ≤ F := sum_nonneg fun k _ => f_nonneg _
    have h1 := nonneg_of_pos n C h (fun k => cosPlus (k + θ)) fun k _ => cosPlus_nonneg _
    rw [sum_cosPlus_sq] at h1
    have h2 : F ^ 2 ≤ C * F := le_trans (pow_le_pow_left₀ hF0 (sum_f_le_norm_Z n θ) 2) h1
    rcases hF0.lt_or_eq with hF | hF
    · nlinarith
    · rw [← hF]; exact hC
  · intro h x hx
    obtain ⟨θ, hθ⟩ := normSq_Z_le n x fun k hk => (hx k hk).le
    calc ‖Z n x‖ ^ 2 ≤ (∑ k ∈ Icc 1 n, x k ^ 2) * ∑ k ∈ Icc 1 n, f (k + θ) := hθ
      _ ≤ (∑ k ∈ Icc 1 n, x k ^ 2) * C :=
          mul_le_mul_of_nonneg_left (h θ) (sum_nonneg fun k _ => sq_nonneg _)
      _ = C * ∑ k ∈ Icc 1 n, x k ^ 2 := mul_comm _ _

/-- The question at `n` is equivalent to `D n θ ≤ 2` for every `θ`, i.e. `E_n ≤ 2`. -/
theorem question_iff (n : ℕ) :
    (∀ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 < x k) →
        ‖Z n x‖ ^ 2 ≤ (2 + n / 4) * ∑ k ∈ Icc 1 n, x k ^ 2) ↔
      ∀ θ : ℝ, D n θ ≤ 2 := by
  rw [ineq_iff n _ (by positivity)]
  simp only [D_eq]
  exact forall_congr' fun θ => by constructor <;> intro h <;> linarith

/-- `θ ↦ ∑ f(k+θ)` attains its maximum (it is continuous and `2π`-periodic). -/
theorem exists_max (n : ℕ) : ∃ θ₀ : ℝ, ∀ θ : ℝ,
    ∑ k ∈ Icc 1 n, f (k + θ) ≤ ∑ k ∈ Icc 1 n, f (k + θ₀) := by
  set F : ℝ → ℝ := fun θ => ∑ k ∈ Icc 1 n, f (k + θ)
  have hF : Continuous F :=
    continuous_finsetSum _ fun k _ => continuous_f.comp (continuous_const.add continuous_id)
  have hP : Function.Periodic F (2 * π) := fun θ => by
    simp only [F, ← add_assoc, f_periodic _]
  obtain ⟨θ₀, -, hθ₀⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by positivity)) hF.continuousOn
  refine ⟨θ₀, fun θ => ?_⟩
  obtain ⟨y, hy, hFy⟩ := hP.exists_mem_Ico₀ (by positivity) θ
  change F θ ≤ F θ₀
  rw [hFy]
  exact hθ₀ (Set.Ico_subset_Icc_self hy)

/-- The exact reformulation `λ_n = max_θ ∑ f(k+θ)` (for `n ≥ 1`): the maximum `M` bounds the
ratio for every `x ≥ 0`, and it is attained by `x_k = cos_+(k+θ₀)`, which is nonzero. -/
theorem lambda_eq_max (n : ℕ) (hn : 1 ≤ n) : ∃ θ₀ : ℝ,
    (∀ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 ≤ x k) →
        ‖Z n x‖ ^ 2 ≤ (∑ k ∈ Icc 1 n, f (k + θ₀)) * ∑ k ∈ Icc 1 n, x k ^ 2) ∧
      0 < ∑ k ∈ Icc 1 n, cosPlus (k + θ₀) ^ 2 ∧
      ‖Z n (fun k => cosPlus (k + θ₀))‖ ^ 2 =
        (∑ k ∈ Icc 1 n, f (k + θ₀)) * ∑ k ∈ Icc 1 n, cosPlus (k + θ₀) ^ 2 := by
  obtain ⟨θ₀, hθ₀⟩ := exists_max n
  set M := ∑ k ∈ Icc 1 n, f (k + θ₀)
  have hup : ∀ x : ℕ → ℝ, (∀ k ∈ Icc 1 n, 0 ≤ x k) →
      ‖Z n x‖ ^ 2 ≤ M * ∑ k ∈ Icc 1 n, x k ^ 2 := by
    intro x hx
    obtain ⟨θ, hθ⟩ := normSq_Z_le n x hx
    calc _ ≤ _ := hθ
      _ ≤ (∑ k ∈ Icc 1 n, x k ^ 2) * M :=
          mul_le_mul_of_nonneg_left (hθ₀ θ) (sum_nonneg fun k _ => sq_nonneg _)
      _ = _ := mul_comm _ _
  -- `M > 0`: at `θ = -1`, the `k = 1` term is `f 0 = 1`.
  have hMpos : 0 < M := by
    have h1 : f ((1 : ℕ) + (-1 : ℝ)) = 1 := by
      simp [f_eq_cos_sq_of_cos_nonneg]
    have : f ((1 : ℕ) + (-1 : ℝ)) ≤ ∑ k ∈ Icc 1 n, f (k + (-1 : ℝ)) :=
      single_le_sum (f := fun k : ℕ => f (k + (-1 : ℝ))) (fun k _ => f_nonneg _)
        (mem_Icc.2 ⟨le_rfl, hn⟩)
    linarith [hθ₀ (-1)]
  refine ⟨θ₀, hup, by rwa [sum_cosPlus_sq], le_antisymm ?_ ?_⟩
  · exact hup _ fun k _ => cosPlus_nonneg _
  · rw [sum_cosPlus_sq, ← sq]
    exact pow_le_pow_left₀ hMpos.le (sum_f_le_norm_Z n θ₀) 2

end

end CosBound354383
