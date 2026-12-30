import LeanProofs.NgonHalfDisc.Majorant
import LeanProofs.NgonHalfDisc.Minorant
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

def cost (m : ℕ) (z t : ℝ) := major m (t^3) -
  ((1-(t-z)/(1-z))*(2/(1+z))^m + (t-z)/(1-z))

lemma cost_cont (m : ℕ) (z : ℝ) : Continuous (cost m z) := by unfold cost major; fun_prop

lemma cap_chord (m : ℕ) {z t : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (h : z ≤ t) (h' : t ≤ 1) :
    (2/(1+t))^m ≤ (1-(t-z)/(1-z))*(2/(1+z))^m + (t-z)/(1-z) := by
  have hp := sub_pos.mpr hz'
  have ht := hz.trans h
  have ha : 0 ≤ (t-z)/(1-z) := div_nonneg (sub_nonneg.mpr h) hp.le
  have hb : 0 ≤ 1-(t-z)/(1-z) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hc := (convexOn_pow (𝕜 := ℝ) m).2
    (show 2/(1+z) ∈ Ici (0:ℝ) from mem_Ici.mpr (by positivity))
    (show (1:ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one) hb ha (by ring)
  simp only [smul_eq_mul,mul_one,one_pow] at hc
  apply le_trans _ hc
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith [mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))]

lemma paid_bound (hy : y ∈ simplex k) (m : ℕ) {z : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1) :
    R y^m + pay z (cost m z) y ≤ major m (S 3 y) := by
  rw [at_most_one hy hz,above]
  by_cases h : z < Z y
  · rw [indicator_of_mem (show Z y ∈ Ioi z from h),cost]
    have h₀ := Z_range hy
    have h₁ := (pow_le_pow_left₀ (zero_le_one.trans (R_ge _)) (R_spec hy).1.2 m).trans
      (cap_chord m (by linarith : 0 ≤ z) hz' h.le h₀.2)
    have h₂ : Z y^3 ≤ S 3 y := by
      obtain ⟨i,hi⟩ := Z_attained y
      rw [← hi]
      exact Finset.single_le_sum (f := fun i => X y i^3)
        (fun j _ => pow_nonneg (X_nonneg hy _) _) (Finset.mem_univ i)
    linarith [major_mono m (pow_nonneg h₀.1.le _) h₂]
  rw [indicator_of_notMem (show Z y ∉ Ioi z from h),add_zero]
  exact power_major hy m

def avgMajor (m : ℕ) (x y z : ℝ) := 1+ca m*x+cb m*y+cc m*z

lemma int_major (m : ℕ) {f : Vec k → ℝ}
    (h₁ : Integrable (fun y => f y^1) (law k))
    (h₂ : Integrable (fun y => f y^2) (law k))
    (h₃ : Integrable (fun y => f y^3) (law k)) :
    Integrable (fun y => major m (f y)) (law k) ∧
    (∫ y, major m (f y) ∂law k) =
      avgMajor m (∫ y, f y^1 ∂law k) (∫ y, f y^2 ∂law k) (∫ y, f y^3 ∂law k) := by
  simp only [pow_one] at h₁ ⊢
  have ha : Integrable (fun y => 1+ca m*f y) (law k) :=
    (integrable_const _).add (h₁.const_mul _)
  have hb : Integrable (fun y => 1+ca m*f y+cb m*f y^2) (law k) := ha.add (h₂.const_mul _)
  refine ⟨hb.add (h₃.const_mul _),?_⟩
  unfold major avgMajor
  rw [integral_add hb (h₃.const_mul _),integral_add ha (h₂.const_mul _),
    integral_add (integrable_const _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul]

def costAvg (k : ℕ) (z : ℝ) := avgMajor (k+1) (tilted k 3 z) (tilted k 6 z) (tilted k 9 z) -
  ((1-1/((k:ℝ)+1))*(2/(1+z))^(k+1)+1/((k:ℝ)+1))

lemma pay_cost (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (∫ y, pay z (cost (k+1) z) y ∂law k) = ((k:ℝ)+1)*((1-z)^k*costAvg k z) := by
  rw [pay_mean (cost_cont _ _) hz hz']
  have h (d : ℕ) :
      Integrable (fun y => ((z+(1-z)*X y 0)^3)^d) (law k) := by
    simp_rw [← pow_mul]
    exact int_tilted k _ z
  obtain ⟨hi,he⟩ := int_major (k+1) (f := fun y => (z+(1-z)*X y 0)^3) (h 1) (h 2) (h 3)
  simp_rw [← pow_mul,mean_tilted] at he
  have hX : Integrable (fun y => X y 0) (law k) := by simpa using int_X 1 (0 : Fin (k+1))
  have hx : (∫ y, X y 0 ∂law k) = 1/((k:ℝ)+1) := by
    simpa [xp,den] using mean_power k 1
  have hj : Integrable (fun y => 1-X y 0) (law k) := (integrable_const _).sub hX
  have ht : Integrable (fun y => (1-X y 0)*(2/(1+z))^(k+1)+X y 0) (law k) :=
    (hj.mul_const _).add hX
  simp only [cost,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr hz').ne']
  rw [integral_sub hi ht,he,integral_add (hj.mul_const _) hX,integral_mul_const,
    integral_sub (integrable_const _) hX,integral_const,probReal_univ,one_smul,hx]
  rfl

def maxMoment (k : ℕ) (z : ℝ) :=
  let m := (k:ℝ)+1
  avgMajor (k+1) (6/den m 2) ((720+36*k)/den m 5)
    ((362880+12960*k+216*k*((k:ℝ)-1))/den m 8) - m*((1-z)^k*costAvg k z)

theorem max_moment (k : ℕ) {z : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1) :
    moment k ≤ maxMoment k z := by
  obtain ⟨hi,he⟩ := int_major (k+1) (f := S 3) (int_S_pow (by norm_num) 1 k)
    (int_S_pow (by norm_num) 2 k) (int_S_pow (by norm_num) 3 k)
  have hp := int_pay (cost_cont (k+1) z) z k
  have h := integral_mono_ae ((integrable_R k).add hp) hi
    (ae_simplex.mono fun _ hy => paid_bound hy (k+1) hz hz')
  simp only [Pi.add_apply,integral_add (integrable_R k) hp,pay_cost k (by linarith : 0 ≤ z) hz',
    he,pow_one,moment_formula k 2,moment_square,moment_cube] at h
  norm_num [Nat.factorial] at h
  exact le_sub_iff_add_le.mpr h

theorem table_rule (k : ℕ) (hk : 1 ≤ k) {z l u : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1)
    (hp : 0 ≤ minMean ((k:ℝ)+1) (k+1))
    (hl : l < 1 - ((k:ℝ)+2)/2^(k+1)*maxMoment k z)
    (hu : 1 - ((k:ℝ)+2)/2^(k+1)*minMean ((k:ℝ)+1) (k+1)^(k+1) < u) :
    l < p (k+2) ∧ p (k+2) < u := by
  have h : 1-p (k+2) = ((k:ℝ)+2)/2^(k+1)*moment k := largest_gap k hk
  have h₀ : 0 ≤ ((k:ℝ)+2)/2^(k+1) := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (max_moment k hz hz') h₀]
  · linarith [mul_le_mul_of_nonneg_left (min_moment k hp) h₀]
end Ngon
