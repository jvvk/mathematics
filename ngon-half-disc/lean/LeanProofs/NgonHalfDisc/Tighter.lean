import LeanProofs.NgonHalfDisc.TailIntegral
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

def correction (z : ℝ) (i : Fin (k+1)) (y : Vec k) :=
  above z (fun t => major (k+1) (t^3)) (X y i) - above z (capPower k) (X y i) +
  above z (boost (k+1)) (X y i)*(S 3 y-X y i^3)

def bonus (z : ℝ) (y : Vec k) := ∑ i, correction z i y

lemma int_above (z : ℝ) (i : Fin (k+1)) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ContinuousOn f (Icc 0 1)) :
    Integrable (fun y => above z f (X y i)) (law k) := by
  obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  have h : Integrable (fun y => f (X y i)) (law k) := by
    apply (integrable_const b).mono'
      ((hm.comp ((continuous_full i).div_const _).measurable).aestronglyMeasurable)
    filter_upwards [ae_simplex] with y hy
    exact hb ⟨X y i,X_unit hy i,rfl⟩
  exact h.indicator (show MeasurableSet {y : Vec k | z < X y i} from
    measurableSet_lt measurable_const ((continuous_full i).div_const _).measurable)

set_option maxHeartbeats 600000 in
lemma int_parts (z : ℝ) (i : Fin (k+1)) :
    Integrable (fun y => above z (fun t => major (k+1) (t^3)) (X y i)) (law k) ∧
    Integrable (fun y => above z (capPower k) (X y i)) (law k) ∧
    Integrable (fun y => above z (boost (k+1)) (X y i)*(S 3 y-X y i^3)) (law k) := by
  refine ⟨int_above z i (by unfold major; fun_prop) (by unfold major; fun_prop),
    int_above z i (by unfold capPower; fun_prop) (by
      unfold capPower; fun_prop (disch := intro x hx; have := hx.1; positivity)),?_⟩
  have h := int_above z i (f := boost (k+1)) (by unfold boost; fun_prop) (by unfold boost; fun_prop)
  apply h.mul_bdd (c := 1)
    ((continuous_S 3).sub (((continuous_full i).div_const turn).pow 3)).aestronglyMeasurable
  filter_upwards [ae_simplex] with y hy
  have he : X y i ^ 3 ≤ S 3 y :=
    Finset.single_le_sum (f := fun l => X y l ^ 3) (fun l _ => pow_nonneg (X_nonneg hy l) _)
      (Finset.mem_univ i)
  change ‖S 3 y-X y i^3‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
  exact (sub_le_self _ (pow_nonneg (X_nonneg hy i) _)).trans (S_unit hy (by norm_num))

lemma int_correction (z : ℝ) (i : Fin (k+1)) : Integrable (correction z i) (law k) := by
  obtain ⟨a,b,c⟩ := int_parts z i
  exact (a.sub b).add c

lemma int_bonus (z : ℝ) (k : ℕ) : Integrable (bonus z) (law k) :=
  integrable_finsetSum _ (fun i _ => int_correction z i)

lemma bonus_mean (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (∫ y, bonus z y ∂law k) = ((k:ℝ)+1)*((1-z)^k*gain k z) := by
  have H (i : Fin (k+1)) : (∫ y, correction z i y ∂law k) =
      ∫ y, correction z 0 y ∂law k := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h := integral_map (μ := law k) (f := correction z 0)
        (exchange_law i).measurable.aemeasurable
        (by rw [(exchange_law i).map_eq]; exact (int_correction z 0).aestronglyMeasurable)
      rw [(exchange_law i).map_eq] at h
      simpa only [correction,S_exchange,X,full_exchange,Function.comp_apply,
        Equiv.swap_apply_left] using h.symm
  unfold bonus
  rw [integral_finsetSum _ (fun i _ => int_correction z i)]
  simp_rw [H]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  have h (d : ℕ) :
      Integrable (fun y => ((z+(1-z)*X y 0)^3)^d) (law k) := by
    simp_rw [← pow_mul]
    exact int_tilted k _ z
  obtain ⟨_,he⟩ := int_major (k+1) (f := fun y => (z+(1-z)*X y 0)^3) (h 1) (h 2) (h 3)
  simp_rw [← pow_mul,mean_tilted] at he
  obtain ⟨a,b,c⟩ := int_parts z (0 : Fin (k+1))
  unfold correction
  rw [integral_add (a.sub' b) c, integral_sub a b,weighted_boost _ _ hz hz',
    cap_exact _ hz hz',above_base _ hz hz',he,gain,pow_add]
  ring

lemma bonus_bound (hy : y ∈ simplex k) {z : ℝ} (hz : 1/2 ≤ z) :
    R y^(k+1) + bonus z y ≤ major (k+1) (S 3 y) := by
  obtain ⟨i,hi⟩ := Z_attained y
  rw [bonus,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [correction,hi]
    by_cases h : z < Z y
    · simp only [above,indicator_of_mem (show Z y ∈ Ioi z from h)]
      have h₀ := (Z_range hy).1.le
      have h₁ : R y^(k+1) ≤ capPower k (Z y) :=
        pow_le_pow_left₀ (zero_le_one.trans (R_ge _)) (R_spec hy).1.2 _
      have h₂ := S_nonneg hy 3
      obtain ⟨_,hb,hc⟩ := coeff_pos (k+1)
      unfold major boost
      linarith [mul_nonneg hb (sq_nonneg (S 3 y-Z y^3)),
        mul_nonneg (mul_nonneg hc (sq_nonneg (S 3 y-Z y^3)))
          (show 0 ≤ S 3 y+2*Z y^3 by positivity)]
    simpa [above,indicator,h] using power_major hy (k+1)
  intro j _ hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j,i} : Finset (Fin (k+1)))) (fun l _ _ => X_nonneg hy l)
  rw [Finset.sum_pair hj,X_sum] at h
  have he : ¬ z < X y j := by linarith [X_le y j]
  simp [correction,above,indicator,he]

def tightMoment (k : ℕ) (z : ℝ) :=
  let m := (k:ℝ)+1
  avgMajor (k+1) (6/den m 2) ((720+36*k)/den m 5)
    ((362880+12960*k+216*k*((k:ℝ)-1))/den m 8) - m*((1-z)^k*gain k z)

theorem tight_moment (k : ℕ) {z : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1) :
    moment k ≤ tightMoment k z := by
  obtain ⟨hi,he⟩ := int_major (k+1) (f := S 3) (int_S_pow (by norm_num) 1 k)
    (int_S_pow (by norm_num) 2 k) (int_S_pow (by norm_num) 3 k)
  have hp := int_bonus z k
  have h := integral_mono_ae ((integrable_R k).add hp) hi
    (ae_simplex.mono fun _ hy => bonus_bound hy hz)
  simp only [Pi.add_apply,integral_add (integrable_R k) hp,bonus_mean k (by linarith : 0 ≤ z) hz',
    he,pow_one,moment_formula k 2,moment_square,moment_cube] at h
  norm_num [Nat.factorial] at h
  exact le_sub_iff_add_le.mpr h

theorem sharp_table (k : ℕ) (hk : 1 ≤ k) {z l u : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1)
    (hp : 0 ≤ minMean ((k:ℝ)+1) (k+1))
    (hl : l < 1 - ((k:ℝ)+2)/2^(k+1)*tightMoment k z)
    (hu : 1 - ((k:ℝ)+2)/2^(k+1)*minMean ((k:ℝ)+1) (k+1)^(k+1) < u) :
    l < p (k+2) ∧ p (k+2) < u := by
  have h : 1-p (k+2) = ((k:ℝ)+2)/2^(k+1)*moment k := largest_gap k hk
  have h₀ : 0 ≤ ((k:ℝ)+2)/2^(k+1) := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (tight_moment k hz hz') h₀]
  · linarith [mul_le_mul_of_nonneg_left (min_moment k hp) h₀]
end Ngon
