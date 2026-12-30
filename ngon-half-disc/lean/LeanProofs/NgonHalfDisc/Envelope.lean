import LeanProofs.NgonHalfDisc.Contract

/-! Analytic part of section 6, in units of π. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Envelope
variable {m : ℕ}

def f (t : ℝ) := if t ≤ 1 then sin (π * t) else π * (1 - t)
def slopeAt (t : ℝ) := π * cos (π * min t 1)
def value (x : Vec m) := (∑ i, f (x i)) - π
def plane (z x : Vec m) := value z + ∑ i, slopeAt (z i) * (x i - z i)
def units (x : Vec m) (i : Fin (m + 1)) := full x i / π

private lemma sin_support {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) π) (hy : y ∈ Icc (0 : ℝ) π) :
    sin y ≤ sin x + cos x * (y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · have he := strictConcaveOn_sin_Icc.concaveOn.slope_le_of_hasDerivAt hx hy h
      (hasDerivAt_sin x)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at he
    linarith
  · rw [h]; simp
  · have he := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt hy hx h
      (hasDerivAt_sin x)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at he
    linarith

lemma f_plane {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f y ≤ f x + slopeAt x * (y-x) := by
  have hp := pi_pos
  have hi {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1) : π*t ∈ Icc (0:ℝ) π :=
    ⟨mul_nonneg hp.le h, mul_le_of_le_one_right hp.le ht⟩
  have one := show π ∈ Icc (0:ℝ) π from ⟨hp.le,le_rfl⟩
  unfold f slopeAt
  rcases le_or_gt x 1 with h|h
  · rw [ite_eq_left h,min_eq_left h]
    split
    next he => linarith [sin_support (hi hx h) (hi hy he)]
    next he =>
      have hc := sin_support (hi hx h) one
      rw [sin_pi] at hc
      linarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_ge he)))
        (show 0 ≤ cos (π*x) + 1 by linarith [neg_one_le_cos (π*x)])]
  · rw [ite_eq_right h.not_ge,min_eq_right h.le,mul_one,cos_pi]
    split
    next he =>
      have hc := sin_support one (hi hy he)
      rw [sin_pi,cos_pi] at hc
      linarith
    next => linarith

theorem tangent {x z : Vec m} (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    value x ≤ plane z x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => f_plane (hz i) (hx i))
  rw [Finset.sum_add_distrib] at h
  unfold plane value; linarith

theorem affine_bounds {n : ℕ} (v : Fin n → Vec m) (w : Vec n) (x z : Vec m)
    (hv : ∀ j i, 0 ≤ v j i) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hx : ∀ i, x i = ∑ j, w j * v j i) (hz : ∀ i, 0 ≤ z i) :
    (∑ j, w j * value (v j)) ≤ value x ∧ value x ≤ plane z x := by
  have hn (i) : 0 ≤ x i := by
    rw [hx]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hv j i)
  refine ⟨?_,tangent hn hz⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (tangent (hv j) hn) (hw j))
  apply h.trans
  simp only [plane,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,
    add_le_iff_nonpos_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro i _
  simp_rw [← mul_assoc, mul_comm (w _) (slopeAt _),mul_assoc,← Finset.mul_sum,
    mul_sub (w _),Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,← hx,sub_self,mul_zero]
  exact le_rfl

lemma f_le {x : ℝ} (h : 0 ≤ x) : f x ≤ π * x := by
  unfold f; split
  · exact sin_le (mul_nonneg pi_pos.le h)
  · apply mul_le_mul_of_nonneg_left _ pi_pos.le; linarith

theorem event_preserved {x : Vec m} (hx : x ∈ simplex m) :
    0 < value (units x) ↔ π < score x := by
  have hp := pi_pos
  have hu (i) : π * units x i = full x i := mul_div_cancel₀ _ hp.ne'
  by_cases h : x ∈ semicircle m
  · have hf := semicircle_failure hx h
    obtain ⟨i,hi⟩ := h
    have h₁ : 1 ≤ units x i := (le_div_iff₀ hp).mpr (by simpa using hi)
    have h₂ : f (units x i) ≤ 0 := by
      rcases h₁.eq_or_lt with e|e
      · simp [← e,f]
      · rw [f,ite_eq_right e.not_ge]
        exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    have he := full_sum x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),turn] at he
    have hs := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ =>
      (f_le (show 0 ≤ units x j from div_nonneg (full_nonneg hx j) hp.le)).trans_eq (hu j)
    rw [value,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact iff_of_false (by linarith) hf.not_gt
  · have he (i) : f (units x i) = sin (full x i) := by
      have hl : full x i < π := lt_of_not_ge fun a => h ⟨i,a⟩
      rw [f,ite_eq_left (show units x i ≤ 1 from (div_le_one hp).mpr hl.le),hu]
    rw [value,score_full,sub_pos]
    simp_rw [he]
end Ngon.Envelope
