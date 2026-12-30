import LeanProofs.NgonHalfDisc.Boundary
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Ngon.Envelope
variable {n : ℕ}

lemma slope_bound (x y : ℝ) : |slopeAt x - slopeAt y| ≤ π^2*|x-y| := by
  have h : |min x 1-min y 1| ≤ |x-y| := by
    rw [abs_sub_le_iff]
    obtain ⟨hl,hu⟩ := abs_sub_le_iff.mp (le_refl |x-y|)
    rcases le_total x 1 with hx|hx <;> rcases le_total y 1 with hy|hy <;>
      simp only [min_def] <;> split_ifs <;> constructor <;> linarith
  rw [slopeAt,slopeAt,← mul_sub,abs_mul,abs_of_pos pi_pos,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  apply (abs_cos_sub_cos_le _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos]
  exact mul_le_mul_of_nonneg_left h pi_pos.le

theorem deriv_f (x : ℝ) : HasDerivAt f (slopeAt x) x := by
  have h₁ (h : x ≤ 1) : HasDerivWithinAt f (slopeAt x) (Iic 1) x := by
    have he : HasDerivAt (fun t => sin (π*t)) (slopeAt x) x := by
      convert ((hasDerivAt_id' x).const_mul π).sin using 1
      simp [slopeAt,min_eq_left h,mul_comm]
    exact he.hasDerivWithinAt.congr (fun t ht => ite_eq_left ht) (ite_eq_left h)
  have h₂ (h : 1 ≤ x) : HasDerivWithinAt f (slopeAt x) (Ici 1) x := by
    have he : HasDerivAt (fun t => π*(1-t)) (slopeAt x) x := by
      convert ((hasDerivAt_id' x).const_sub 1).const_mul π using 1
      simp [slopeAt,min_eq_right h]
    have hf (t : ℝ) (ht : 1 ≤ t) : f t = π*(1-t) := by
      rcases ht.eq_or_lt with h|h
      · simp [← h,f]
      exact ite_eq_right h.not_ge
    exact he.hasDerivWithinAt.congr (fun t ht => hf t ht) (hf x h)
  rcases lt_trichotomy x 1 with h|h|h
  · exact (h₁ h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((h₁ h.le).union (h₂ h.ge)).hasDerivAt (by simp)
  · exact (h₂ h.le).hasDerivAt (Ici_mem_nhds h)

theorem taylor_gap (x y : ℝ) :
    f x + slopeAt x*(y-x) - f y ≤ π^2/2*(y-x)^2 := by
  let g := fun t => f t - slopeAt x*(t-x) + π^2/2*(t-x)^2
  let dg := fun t => slopeAt t - slopeAt x + π^2*(t-x)
  have hd (t : ℝ) : HasDerivAt g (dg t) t := by
    have h := (hasDerivAt_id' t).sub_const x
    unfold g dg
    convert ((deriv_f t).sub (h.const_mul (slopeAt x))).add
      ((h.pow 2).const_mul (π^2/2)) using 1
    norm_num; ring
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  suffices g x ≤ g y by unfold g at this; linarith
  rcases le_total x y with h|h
  · have hm : MonotoneOn g (Icc x y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := dg) (convex_Icc _ _)
        hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt)
      intro t ht
      have hl := slope_bound t x
      rw [abs_of_nonneg (sub_nonneg.mpr (interior_subset ht).1)] at hl
      unfold dg; linarith [(abs_le.mp hl).1]
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hm : AntitoneOn g (Icc y x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dg) (convex_Icc _ _)
      hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have hl := slope_bound t x
    rw [abs_of_nonpos (sub_nonpos.mpr (interior_subset ht).2)] at hl
    unfold dg; linarith [(abs_le.mp hl).2]
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def distSq (x y : Vec n) := ∑ i, (x i-y i)^2
def mid (x y : Vec n) : Vec n := fun i => (x i+y i)/2

theorem plane_error (z x : Vec n) : plane z x - value x ≤ π^2/2 * distSq x z := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => taylor_gap (z i) (x i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  unfold plane value distSq; linarith

theorem median_identity (x y z : Vec n) :
    distSq (mid x y) z = (distSq x z + distSq y z)/2 - distSq x y/4 := by
  unfold distSq mid
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

theorem median_bound (x y z : Vec n) (hx : distSq x z ≤ distSq x y)
    (hy : distSq y z ≤ distSq x y) : distSq (mid x y) z ≤ 3/4 * distSq x y := by
  rw [median_identity]; linarith

-- Index j represents the source's vertex j+1. The extra entry x n is zero.
def corner (j i : ℕ) : ℝ := if i ≤ j then 2/((j:ℝ)+1) else 0
def bary (x : ℕ → ℝ) (j : ℕ) := ((j:ℝ)+1)*(x j-x (j+1))/2

lemma reconstruct {i : ℕ} (hi : i < n) (x : ℕ → ℝ) (hn : x n = 0) :
    ∑ j ∈ Finset.range n, bary x j * corner j i = x i := by
  have e (j) : bary x j * corner j i = if i ≤ j then -(x (j+1)-x j) else 0 := by
    unfold corner bary; split
    · field_simp; ring
    · ring
  simp_rw [e]
  have hf : (Finset.range n).filter (fun j => i ≤ j) = Finset.Ico i n := by
    ext; simp [and_comm]
  rw [← Finset.sum_filter,hf,Finset.sum_neg_distrib,Finset.sum_Ico_sub x hi.le,hn]
  ring

lemma corner_sum {j : ℕ} (hj : j < n) :
    ∑ i ∈ Finset.range n, corner j i = 2 := by
  have hf : (Finset.range n).filter (fun i => i ≤ j) = Finset.range (j+1) := by
    ext; simp; omega
  unfold corner
  rw [← Finset.sum_filter,hf,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; field_simp

theorem barycentric (x : ℕ → ℝ) (hn : x n = 0) (hs : ∑ i ∈ Finset.range n, x i = 2)
    (hx : ∀ i < n, x (i+1) ≤ x i) :
    (∀ j < n, 0 ≤ bary x j) ∧ ∑ j ∈ Finset.range n, bary x j = 1 ∧
      ∀ i < n, x i = ∑ j ∈ Finset.range n, bary x j * corner j i := by
  refine ⟨fun j hj => div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (hx j hj))) (by norm_num),?_,fun i hi => (reconstruct hi x hn).symm⟩
  have h := Finset.sum_congr (rfl : Finset.range n = Finset.range n) fun i hi =>
    reconstruct (Finset.mem_range.mp hi) x hn
  rw [Finset.sum_comm,hs] at h
  simp_rw [← Finset.mul_sum] at h
  have he := Finset.sum_congr (rfl : Finset.range n = Finset.range n) fun j hj =>
    congrArg (fun a => bary x j * a) (corner_sum (Finset.mem_range.mp hj))
  rw [← Finset.sum_mul] at he
  linarith
end Ngon.Envelope
