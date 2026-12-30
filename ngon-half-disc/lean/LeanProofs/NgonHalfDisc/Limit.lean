import LeanProofs.NgonHalfDisc.Expansion
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! First correction by a moving cutoff in the layer integral. -/
noncomputable section
open MeasureTheory Real Set Filter Topology Asymptotics
namespace Ngon

def meanShift (k : ℕ) := ((k : ℝ) + 1)^2 * ∫ y, R y - 1 ∂law k

theorem int_shift (k : ℕ) : Integrable (fun y => R y - 1) (law k) := by
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_R.sub measurable_const).aestronglyMeasurable) ?_
  filter_upwards [ae_simplex] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (R_ge _))]
  linarith [radial_bound hy (R_ge _) le_rfl]

lemma ratio_limit (c : ℝ) :
    Tendsto (fun k : ℕ => ((k:ℝ)+1)/(k+c)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop c).add
    ((tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop).const_div_atTop 1)
  simpa only [add_zero,add_div] using h

theorem shift_limit : Tendsto meanShift atTop (𝓝 (π^2 / 2)) := by
  let g := fun c : ℝ => fun k : ℕ =>
    ((k:ℝ)+1)^2 * (π^2/12 * (∫ y, S 3 y ∂law k) + c * ∫ y, S 4 y ∂law k)
  have hg (c : ℝ) : Tendsto (g c) atTop (𝓝 (π^2/2)) := by
    have h := ((ratio_limit 2).mul (ratio_limit 3)).mul
      ((tendsto_const_nhds (x := π^2/2)).add
        ((tendsto_atTop_add_const_right atTop (4:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop
          (24*c)))
    rw [add_zero,one_mul,one_mul] at h
    apply h.congr'
    filter_upwards with k
    unfold g; rw [moment_three,moment_four]; field_simp; ring
  have hi (c : ℝ) (k : ℕ) :
      g c k = ((k:ℝ)+1)^2 * ∫ y, π^2/12 * S 3 y + c * S 4 y ∂law k := by
    rw [integral_add ((int_S 3 k).const_mul _) ((int_S 4 k).const_mul _),
      integral_const_mul,integral_const_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hg (-480)) (hg 40)
  · intro k
    rw [hi,meanShift]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (((int_S 3 k).const_mul _).add ((int_S 4 k).const_mul _)) (int_shift k)
    filter_upwards [ae_simplex] with y hy
    simp only [Pi.add_apply]; linarith [radius_lower hy]
  · intro k
    rw [hi,meanShift]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (int_shift k) (((int_S 3 k).const_mul _).add ((int_S 4 k).const_mul _))
    filter_upwards [ae_simplex] with y hy
    exact radius_upper hy

def scaled (k : ℕ) := ((k : ℝ) + 1) * (moment k - 1)

theorem scaled_lower (k : ℕ) : meanShift k ≤ scaled k := by
  have h (y : Vec k) : 1 + ((k:ℝ)+1) * (R y-1) ≤ R y^(k+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,show 1 + (R y-1) = R y by ring] using
      one_add_mul_le_pow (by linarith [R_ge y] : -2 ≤ R y - 1) (k+1)
  have hi := integral_mono ((integrable_const (1:ℝ)).add
    ((int_shift k).const_mul ((k:ℝ)+1))) (integrable_R k) h
  simp only [Pi.add_apply,integral_add (integrable_const _) ((int_shift k).const_mul _),
    integral_const,probReal_univ,one_smul, integral_const_mul] at hi
  unfold scaled meanShift moment
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:ℝ)+1 by positivity)]

lemma H_all {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 2 / 5) : H s ≤ 1 - 1 / 5 * √s :=
  H_sqrt (d := 0.64) hs (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    (by norm_num) (by linarith)

def C (d : ℝ) := (8 : ℕ).factorial / (d / 50)^4

lemma decay {k : ℕ} (hk : 1 ≤ k) {d s : ℝ} (hd : 0 < d)
    (hs : d / (k + 1 : ℝ) ≤ s) (hu : s ≤ 2 / 5) :
    H s ^ k ≤ C d / k^4 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  let t := (k:ℝ) * (1/5 * √s)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (k:ℝ)*(d/50) ≤ t^2 := by
    unfold t
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp hs
    have h₂ : d ≤ 2 * s * k := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₂ hk0.le]
  calc
    _ ≤ exp (-(1/5 * √s)) ^ k := pow_le_pow_left₀ (H_range hp.le).1
      ((H_all hp.le hu).trans (by linarith [add_one_le_exp (-(1/5 * √s))])) _
    _ = 1 / exp t := by rw [← exp_nat_mul,mul_neg,exp_neg,one_div (exp t)]
    _ ≤ 1 / (((k:ℝ)*(d/50))^4 / (8:ℕ).factorial) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply le_trans _ (Real.pow_div_factorial_le_exp t ht.le 8)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) ht' 4).trans_eq (by ring)
    _ = _ := by unfold C; rw [mul_pow]; ring

lemma rare {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 / 5) :
    ((k:ℝ)+1)^3 * (∫ s in d/(k+1 : ℝ)..(2/5 : ℝ), H s ^ k) ≤ 8*C d / k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hc : 0 < C d := by unfold C; positivity
  have ha : d/(k+1 : ℝ) ≤ 2/5 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h := intervalIntegral.integral_mono_on ha (H_int k (by positivity) ha)
    (intervalIntegrable_const (c := C d / k^4)) (fun s hs => decay hk hd hs.1 hs.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have h' := h.trans (mul_le_of_le_one_left (by positivity)
    (by linarith [show 0 < d / (k+1:ℝ) by positivity]))
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ ((k:ℝ)+1)^3)).trans
  calc
    _ ≤ (2*(k:ℝ))^3 * (C d / k^4) := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma truncate {k : ℕ} {d : ℝ} (hd : 0 < d) (y : Vec k) :
    min (R y) (1+d/(k+1:ℝ)) ^ (k+1) ≤ 1 + ((k:ℝ)+1)*exp d * (R y-1) := by
  let x := min (R y) (1+d/(k+1:ℝ))
  have hx : 1 ≤ x := le_min (R_ge _) (le_add_of_nonneg_right (by positivity))
  have he : x^(k+1) ≤ exp d := by
    have h := Real.one_add_div_pow_le_exp (m := k+1) (x := d) (by
      have : (0:ℝ) ≤ ↑(k+1) := by positivity
      linarith)
    rw [Nat.cast_add,Nat.cast_one] at h
    exact (pow_le_pow_left₀ (zero_le_one.trans hx) (min_le_right _ _) _).trans h
  have hs : (∑ i ∈ Finset.range (k+1), x^i) ≤ ((k:ℝ)+1)*exp d := by
    have h := Finset.sum_le_sum (s := Finset.range (k+1)) (fun i hi =>
      (pow_le_pow_right₀ hx (Finset.mem_range.mp hi).le).trans he)
    simpa using h
  have h := mul_le_mul hs (sub_le_sub_right (show x ≤ R y from min_le_left _ _) 1)
    (sub_nonneg.mpr hx) (by positivity)
  rw [geom_sum_mul] at h
  change x^(k+1) ≤ _
  linarith

theorem scaled_upper {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 / 5) :
    scaled k ≤ exp d * meanShift k + 8*C d / k := by
  have ha : d / (k+1 : ℝ) ≤ 2/5 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := layer_majorant k (by positivity) ha ((integrable_const (1:ℝ)).add
    ((int_shift k).const_mul (((k:ℝ)+1)*exp d))) (truncate hd)
  simp only [Pi.add_apply,integral_add (integrable_const _) ((int_shift k).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  unfold scaled meanShift
  linarith [rare hk hd hd',mul_le_mul_of_nonneg_left h
    (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem scaled_limit : Tendsto scaled atTop (𝓝 (π^2 / 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [shift_limit.eventually_const_lt hb] with k hk
    exact hk.trans_le (scaled_lower k)
  · intro b hb
    have hc : Tendsto (fun d : ℝ => exp d * (π^2/2)) (𝓝[>] 0) (𝓝 (π^2/2)) := by
      simpa using ((continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (π^2/2)
    obtain ⟨d,hd,hd',hdb⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 2/5 ∧ exp d * (π^2/2) < b := by
      have h : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 2/5 ∧ exp d * (π^2/2) < b :=
        (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
          (((eventually_lt_nhds (by norm_num : (0:ℝ) < 2/5)).filter_mono
          nhdsWithin_le_nhds).mono (fun _ h => h.le) |>.and (hc.eventually_lt_const hb))
      exact h.exists
    have ht := (shift_limit.const_mul (exp d)).add
      (tendsto_natCast_atTop_atTop.const_div_atTop (8*C d))
    rw [add_zero] at ht
    filter_upwards [eventually_ge_atTop 1,ht.eventually_lt_const hdb] with k hk h
    exact (scaled_upper hk hd hd').trans_lt h

theorem ratio_eq (k : ℕ) (hk : 1 ≤ k) :
    (1 - p (k+2)) / (((k:ℝ)+2) / 2^(k+1)) = moment k := by
  rw [largest_gap k hk,mul_div_cancel_left₀ _ (by positivity)]; rfl

theorem second_order :
    Tendsto (fun n : ℕ => ((n:ℝ)-1) * ((1-p n) / (n / (2:ℝ)^(n-1)) - 1))
      atTop (𝓝 (π^2/2)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  apply scaled_limit.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Nat.cast_add,Nat.cast_ofNat,show k+2-1 = k+1 by omega,ratio_eq k hk]
  unfold scaled; ring

theorem asymptotic :
    (fun n : ℕ => 1 - p n) ~[atTop] (fun n => (n:ℝ) / 2^(n-1)) := by
  apply isEquivalent_of_tendsto_one
  rw [← tendsto_add_atTop_iff_nat 2]
  have h := scaled_limit.div_atTop
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have h' := h.add_const 1
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Pi.div_apply,Nat.cast_add,Nat.cast_ofNat,show k+2-1 = k+1 by omega,ratio_eq k hk,
    scaled,mul_div_cancel_left₀ _ (show (k:ℝ)+1 ≠ 0 by positivity),sub_add_cancel]
end Ngon
