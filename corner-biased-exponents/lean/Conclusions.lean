import Symmetry
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias}

lemma all_finite_of_tail (h : Scale (tailProb p q) (-gamma) (fun _ => True)) :
    law p q allFinite = 1 := by
  obtain ⟨c,C,_,_,bound⟩ := h
  have lim : Tendsto (fun n : ℕ => C*(n:ℝ)^(-gamma)) atTop (𝓝 0) := by
    have pos : 0 < gamma := half_pos alpha_bounds.1
    simpa using ((tendsto_rpow_neg_atTop pos).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  have z (x : Site) : ∀ᵐ w ∂law p q, (component w x).Finite := by
    rw [ae_iff,←measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    refine ge_of_tendsto lim ?_
    filter_upwards [bound] with n hn
    refine le_trans ?_ (hn trivial).2
    rw [←long_eq p q x n]
    exact measureReal_mono fun w hw => by
      by_contra b; exact hw ((finite_iff w x).mpr ⟨n,b⟩)
  have u : ∀ᵐ w ∂law p q, w ∈ allFinite := ae_all_iff.mpr z
  simpa using measure_congr (show allFinite =ᵐ[law p q] Set.univ from
    u.mono fun w hw => propext ⟨fun _ => trivial,fun _ => hw⟩)

lemma scale_quot {f g : ℕ → ℝ} {a b : ℝ} {s : ℕ → Prop}
    (hf : Scale f a s) (hg : Scale g b s) :
    Scale (fun n => f n / g n) (a-b) s := by
  obtain ⟨c,C,hc,hC,B⟩ := hf
  obtain ⟨d,D,hd,hD,E⟩ := hg
  refine ⟨c/D,C/d,by positivity,by positivity,?_⟩
  filter_upwards [B,E,eventually_gt_atTop 0] with n h k hn
  intro hs
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have gp := (show 0 < d*(n:ℝ)^b by positivity).trans_le (k hs).1
  rw [Real.rpow_sub pos,div_mul_div_comm,div_mul_div_comm]
  exact ⟨div_le_div₀ (le_trans (by positivity) (h hs).1) (h hs).1 gp (k hs).2,
    div_le_div₀ (by positivity) (h hs).2 (by positivity) (k hs).1⟩

theorem conclude (ht : Scale (tailProb p q) (-gamma) (fun _ => True))
    (ho : Scale (occupied p q) (delta-5/2) Odd)
    (hi : Scale (intensity p q) (-5/2) Odd) : Result p q := by
  refine ⟨all_finite_of_tail ht,ht,?_⟩
  have h := scale_quot ho hi
  rw [show delta-5/2- -5/2 = delta by ring] at h
  exact h
#print axioms conclude
end Corner

