import LeanProofs.NgonHalfDisc.Uniform

/-! The two power-sum expectations needed for the first correction. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

def S (j : ℕ) (y : Vec k) := ∑ i, X y i ^ j

theorem X_unit (hy : y ∈ simplex k) (i : Fin (k + 1)) : X y i ∈ Icc (0 : ℝ) 1 :=
  ⟨X_nonneg hy i, (X_le _ _).trans (Z_range hy).2⟩

lemma int_X (j : ℕ) (i : Fin (k + 1)) :
    Integrable (fun y => X y i ^ j) (law k) := by
  refine (integrable_const (1:ℝ)).mono'
    ((((continuous_full i).div_const turn).pow j).aestronglyMeasurable) ?_
  filter_upwards [ae_simplex] with y hy
  obtain ⟨hl,hu⟩ := X_unit hy i
  change ‖X y i ^ j‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl _)]
  exact pow_le_one₀ hl hu

lemma int_S (j k : ℕ) : Integrable (S j) (law k) :=
  integrable_finsetSum _ fun i _ => int_X j i

def beta (j k : ℕ) := ∫ s in (0 : ℝ)..1, s^j * (1 - s)^k

lemma beta_zero (k : ℕ) : beta 0 k = 1 / (k + 1 : ℝ) := by
  unfold beta
  simp only [pow_zero,one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^k),sub_self,sub_zero,integral_pow]
  simp

lemma beta_succ (j k : ℕ) : beta (j + 1) k = beta j k - beta j (k + 1) := by
  unfold beta
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [pow_succ,pow_succ]; ring

theorem moment_X (j : ℕ) (i : Fin (k + 1)) :
    (∫ y, X y i ^ (j + 1) ∂law k) = (j + 1 : ℝ) * beta j k := by
  let f := fun s : ℝ => {y : Vec k | s < X y i}.indicator (fun _ => s^j)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (law k)) := by
    have h : IntegrableOn (fun s : ℝ => s^j) (Ioo (0:ℝ) 1) :=
      (show Continuous (fun s : ℝ => s^j) by fun_prop).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hm : MeasurableSet {p : ℝ × Vec k | p.1 < X p.2 i} :=
      measurableSet_lt measurable_fst (((continuous_full i).div_const turn).measurable.comp
        measurable_snd)
    exact (h.integrable.comp_fst (ν := law k)).indicator hm
  have hs : (∫ s in Ioo (0:ℝ) 1, ∫ y, f s y ∂law k) = beta j k := by
    unfold beta
    rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s h
    unfold f
    dsimp only
    have hm : MeasurableSet {y : Vec k | s < X y i} :=
      measurableSet_lt measurable_const ((continuous_full i).div_const turn).measurable
    rw [integral_indicator_const _ hm,smul_eq_mul,marginal h.1.le h.2,mul_comm]
  rw [← hs,integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_simplex] with y hy
  obtain ⟨hl,hu⟩ := X_unit hy i
  have eq : (fun s => f s y) = (Iio (X y i)).indicator (fun s => s^j) := by
    ext s; simp [f,indicator]
  have he : Ioo 0 1 ∩ Iio (X y i) = Ioo 0 (X y i) := by
    ext s; simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hu⟩,h.2⟩⟩
  rw [eq,setIntegral_indicator measurableSet_Iio,he,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hl,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
    mul_div_cancel₀ _ (by positivity)]

theorem moment_S (k j : ℕ) :
    (∫ y, S (j+1) y ∂law k) = (k+1 : ℝ) * ((j+1 : ℝ) * beta j k) := by
  unfold S
  rw [integral_finsetSum _ (fun i _ => int_X _ i)]
  simp [moment_X]

theorem moment_three (k : ℕ) : (∫ y, S 3 y ∂law k) = 6 / (((k : ℝ) + 2) * (k + 3)) := by
  rw [moment_S k 2]
  rw [beta_succ 1, beta_succ 0, beta_succ 0, beta_zero, beta_zero, beta_zero]
  push_cast
  field_simp
  ring

theorem moment_four (k : ℕ) :
    (∫ y, S 4 y ∂law k) = 24 / (((k:ℝ)+2)*(k+3)*(k+4)) := by
  rw [moment_S k 3]
  have h (n : ℕ) : ((n:ℝ)+1) * (3 * beta 2 n) = 6 / (((n:ℝ)+2)*(n+3)) := by
    have hh := moment_three n
    rw [moment_S n 2] at hh
    norm_num at hh; exact hh
  rw [beta_succ 2]
  have h₁ := h k
  have h₂ := h (k+1)
  push_cast at *
  rw [show (k:ℝ)+1+1 = k+2 by ring,show (k:ℝ)+1+2 = k+3 by ring,
    show (k:ℝ)+1+3 = k+4 by ring] at h₂
  field_simp at h₁ h₂ ⊢
  linear_combination (4/3) * ((k:ℝ)+4) * h₁ - (4/3) * ((k:ℝ)+1) * h₂
end Ngon
