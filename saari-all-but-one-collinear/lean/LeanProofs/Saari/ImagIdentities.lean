import LeanProofs.Saari.ImagField
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conservation laws in imaginary time

Along an imaginary-time solution with `Z · W = J` constant: `Z' · W' = -U`, `U` is constant, and
`Z · W' - Z' · W` is constant. The potential bounds every product `(Z j - Z i) (W j - W i)` below.
-/

open Finset

namespace Saari

variable {B : Type*} [Fintype B] {m : B → ℝ}

/-- The mass product of real lists. -/
def dot (m X Y : B → ℝ) : ℝ := ∑ i, m i * (X i * Y i)

/-- The product of the two gaps of a pair. -/
def gap (Z W : B → ℝ) (i j : B) : ℝ := (Z j - Z i) * (W j - W i)

/-- The continued potential, each pair counted once. -/
noncomputable def rpotential [DecidableEq B] (m Z W : B → ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else m i * m j * gap Z W i j ^ (-(1 / 2) : ℝ)) / 2

lemma dot_comm (X Y : B → ℝ) : dot m X Y = dot m Y X :=
  sum_congr rfl fun i _ ↦ by ring

/-- Symmetrisation of a pair sum. -/
lemma pair_sum (c : B → B → ℝ) (hc : ∀ i j, c i j = c j i) (Z X : B → ℝ) :
    ∑ i, m i * ((∑ j, m j * (Z j - Z i) * c i j) * X i)
      = -(∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * (X j - X i))) / 2 := by
  have e1 : ∑ i, m i * ((∑ j, m j * (Z j - Z i) * c i j) * X i)
      = ∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * X i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ i, m i * ((∑ j, m j * (Z j - Z i) * c i j) * X i)
      = -∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * X j) := by
    rw [e1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by rw [hc j i]; ring
  have e3 : ∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * (X j - X i))
      = (∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * X j))
        - ∑ i, ∑ j, m i * m j * c i j * ((Z j - Z i) * X i) := by
    simp only [← sum_sub_distrib, mul_sub]
  rw [e3]; linarith

lemma dot_rforce (Z W X : B → ℝ) : dot m (rforce m Z W) X
    = -(∑ i, ∑ j, m i * m j * gap Z W i j ^ (-(3 / 2) : ℝ) * ((Z j - Z i) * (X j - X i))) / 2 :=
  pair_sum (fun i j ↦ gap Z W i j ^ (-(3 / 2) : ℝ)) (fun i j ↦ by unfold gap; congr 1; ring) Z X

omit [Fintype B] in
lemma gap_symm (Z W : B → ℝ) (i j : B) : gap Z W i j = gap W Z i j := mul_comm _ _

variable [DecidableEq B]

lemma dot_rforce_self {Z W : B → ℝ} (h : ∀ i j, i ≠ j → 0 < gap Z W i j) :
    dot m (rforce m Z W) W = -rpotential m Z W := by
  rw [dot_rforce, rpotential, neg_div]
  congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · subst hij; simp
  have hg := h i j hij
  have : gap Z W i j ^ (-(1 / 2) : ℝ) = gap Z W i j ^ (-(3 / 2) : ℝ) * gap Z W i j := by
    rw [← Real.rpow_add_one hg.ne']; norm_num
  rw [this]; unfold gap; ring

lemma rpotential_symm (Z W : B → ℝ) : rpotential m Z W = rpotential m W Z := by
  unfold rpotential; simp only [gap_symm Z W]

omit [Fintype B] [DecidableEq B] in
lemma gap_pos_of_ordered {y : State B ℝ} (h : y ∈ ordered B) : ∀ i j, i ≠ j → 0 < gap y.1 y.2.1 i j := h

/-- Every product of gaps is bounded below by the potential. -/
lemma gap_lower {Z W : B → ℝ} (hm : ∀ i, 0 < m i) (h : ∀ i j, i ≠ j → 0 < gap Z W i j) {i j : B}
    (hij : i ≠ j) : (m i * m j / rpotential m Z W) ^ 2 ≤ gap Z W i j ∧ 0 < rpotential m Z W := by
  set f : B → B → ℝ := fun i j ↦ if i = j then 0 else m i * m j * gap Z W i j ^ (-(1 / 2) : ℝ)
  have hf : ∀ i j, 0 ≤ f i j := fun i j ↦ by
    simp only [f]; split_ifs with e
    · exact le_rfl
    · have := h i j e; have := hm i; have := hm j; positivity
  have hg := h i j hij
  have hfij : f i j = m i * m j * gap Z W i j ^ (-(1 / 2) : ℝ) := by simp [f, hij]
  have hfji : f j i = f i j := by
    simp only [f, hij, hij.symm, if_false]
    have : gap Z W j i = gap Z W i j := by unfold gap; ring
    rw [this]; ring
  have hsum : f i j + f j i ≤ ∑ i, ∑ j, f i j := by
    have h1 : f i j ≤ ∑ l, f i l := single_le_sum (fun l _ ↦ hf i l) (mem_univ j)
    have h2 : f j i ≤ ∑ l, f j l := single_le_sum (fun l _ ↦ hf j l) (mem_univ i)
    have h3 : ∑ k ∈ ({i, j} : Finset B), ∑ l, f k l ≤ ∑ k, ∑ l, f k l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ sum_nonneg fun l _ ↦ hf k l
    rw [sum_pair hij] at h3; linarith
  have hU : m i * m j * gap Z W i j ^ (-(1 / 2) : ℝ) ≤ rpotential m Z W := by
    change _ ≤ (∑ i, ∑ j, f i j) / 2
    rw [hfji, hfij] at hsum; linarith
  have hmm : 0 < m i * m j := mul_pos (hm i) (hm j)
  have hroot : gap Z W i j ^ (-(1 / 2) : ℝ) = (√(gap Z W i j))⁻¹ := by
    rw [Real.rpow_neg hg.le, Real.sqrt_eq_rpow]
  rw [hroot] at hU
  have hs : 0 < √(gap Z W i j) := Real.sqrt_pos.2 hg
  have hU0 : 0 < rpotential m Z W := lt_of_lt_of_le (by positivity) hU
  refine ⟨?_, hU0⟩
  rw [← Real.sq_sqrt hg.le]
  have : m i * m j / rpotential m Z W ≤ √(gap Z W i j) := by
    rw [div_le_iff₀ hU0]
    rw [← div_eq_mul_inv, div_le_iff₀ hs] at hU; linarith
  gcongr

omit [DecidableEq B] in
lemma hasDerivAt_dot {X Y : ℝ → B → ℝ} {X' Y' : B → ℝ} {t : ℝ}
    (hX : ∀ i, HasDerivAt (fun r ↦ X r i) (X' i) t)
    (hY : ∀ i, HasDerivAt (fun r ↦ Y r i) (Y' i) t) :
    HasDerivAt (fun r ↦ dot m (X r) (Y r)) (dot m X' (Y t) + dot m (X t) Y') t := by
  have := HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ ((hX i).mul (hY i)).const_mul (m i)
  refine this.congr_deriv ?_
  simp only [dot, ← sum_add_distrib, mul_add]

lemma hasDerivAt_rpotential {Z W : ℝ → B → ℝ} {P Q : B → ℝ} {t : ℝ}
    (hZ : ∀ i, HasDerivAt (fun r ↦ Z r i) (P i) t) (hW : ∀ i, HasDerivAt (fun r ↦ W r i) (Q i) t)
    (h : ∀ i j, i ≠ j → 0 < gap (Z t) (W t) i j) :
    HasDerivAt (fun r ↦ rpotential m (Z r) (W r))
      ((dot m (rforce m (Z t) (W t)) Q + dot m (rforce m (W t) (Z t)) P) / 2) t := by
  have key : ∀ i j, HasDerivAt
      (fun r ↦ if i = j then 0 else m i * m j * gap (Z r) (W r) i j ^ (-(1 / 2) : ℝ))
      (-(m i * m j * gap (Z t) (W t) i j ^ (-(3 / 2) : ℝ) * ((Z t j - Z t i) * (Q j - Q i))
        + m i * m j * gap (W t) (Z t) i j ^ (-(3 / 2) : ℝ) * ((W t j - W t i) * (P j - P i))) / 2)
      t := by
    intro i j
    split_ifs with hij
    · subst hij; simpa using hasDerivAt_const t (0 : ℝ)
    have h1 : HasDerivAt (fun r ↦ gap (Z r) (W r) i j)
        ((P j - P i) * (W t j - W t i) + (Z t j - Z t i) * (Q j - Q i)) t :=
      ((hZ j).sub (hZ i)).mul ((hW j).sub (hW i))
    have h2 := (h1.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (h i j hij).ne')).const_mul (m i * m j)
    refine h2.congr_deriv ?_
    rw [gap_symm (W t) (Z t), show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]; ring
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ key i j).div_const 2
  refine this.congr_deriv ?_
  rw [dot_rforce, dot_rforce]
  simp only [← sum_div, sum_neg_distrib, sum_add_distrib]; ring

section Solution

variable {y : ℝ → State B ℝ} {S : Set ℝ} {J : ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
  (hy : ∀ t ∈ S, HasDerivAt y (rfield m (y t)) t ∧ y t ∈ ordered B)
  (hJ : ∀ t ∈ S, dot m (y t).1 (y t).2.1 = J)

omit [Fintype B] [DecidableEq B] in
lemma const_of_deriv {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S) {f : ℝ → ℝ}
    (hf : ∀ t ∈ S, HasDerivAt f 0 t) {t r : ℝ} (ht : t ∈ S) (hr : r ∈ S) : f t = f r :=
  hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hf x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hS.uniqueDiffWithinAt hx)]
      ext; simp) ht hr

omit [DecidableEq B] in
include hy in
lemma parts {t : ℝ} (ht : t ∈ S) : (∀ i, HasDerivAt (fun r ↦ (y r).1 i) ((y t).2.2.1 i) t) ∧
    (∀ i, HasDerivAt (fun r ↦ (y r).2.1 i) ((y t).2.2.2 i) t) ∧
    (∀ i, HasDerivAt (fun r ↦ (y r).2.2.1 i) (-rforce m (y t).1 (y t).2.1 i) t) ∧
    (∀ i, HasDerivAt (fun r ↦ (y r).2.2.2 i) (-rforce m (y t).2.1 (y t).1 i) t) := by
  classical exact hasDerivAt_state.1 (hy t ht).1

omit [DecidableEq B] in
lemma dot_neg_left (X Y : B → ℝ) : dot m (fun i ↦ -X i) Y = -dot m X Y := by
  simp [dot, sum_neg_distrib]

include hS hy hJ

omit [DecidableEq B] in
lemma cross_zero {t : ℝ} (ht : t ∈ S) :
    dot m (y t).2.2.1 (y t).2.1 + dot m (y t).1 (y t).2.2.2 = 0 := by
  obtain ⟨h1, h2, -, -⟩ := parts hy ht
  refine (hasDerivAt_dot (m := m) h1 h2).unique ((hasDerivAt_const t J).congr_of_eventuallyEq ?_)
  filter_upwards [hS.mem_nhds ht] with r hr using hJ r hr

lemma velocity_product {t : ℝ} (ht : t ∈ S) :
    dot m (y t).2.2.1 (y t).2.2.2 = -rpotential m (y t).1 (y t).2.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := parts hy ht
  have h5 := (hasDerivAt_dot (m := m) h3 h2).add (hasDerivAt_dot (m := m) h1 h4)
  have h6 := h5.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [hS.mem_nhds ht] with r hr using cross_zero hS hy hJ hr))
  have ho := gap_pos_of_ordered (hy t ht).2
  rw [dot_neg_left, dot_comm (y t).1, dot_neg_left, dot_rforce_self ho,
    dot_rforce_self (Z := (y t).2.1) (W := (y t).1) fun i j hij ↦ by
      rw [gap_symm]; exact ho i j hij, rpotential_symm (y t).2.1] at h6
  linarith

include hc

lemma rpotential_const {t r : ℝ} (ht : t ∈ S) (hr : r ∈ S) :
    rpotential m (y t).1 (y t).2.1 = rpotential m (y r).1 (y r).2.1 := by
  refine const_of_deriv hS hc (f := fun t ↦ rpotential m (y t).1 (y t).2.1) (fun x hx ↦ ?_) ht hr
  obtain ⟨h1, h2, h3, h4⟩ := parts hy hx
  have ho := gap_pos_of_ordered (hy x hx).2
  have h5 := hasDerivAt_rpotential (m := m) h1 h2 ho
  have h6 := (hasDerivAt_dot (m := m) h3 h4).unique (h5.neg.congr_of_eventuallyEq (by
    filter_upwards [hS.mem_nhds hx] with r hr using velocity_product hS hy hJ hr))
  rw [dot_neg_left, dot_comm (y x).2.2.1, dot_neg_left] at h6
  exact h5.congr_deriv (by linarith)

lemma spin_const {t r : ℝ} (ht : t ∈ S) (hr : r ∈ S) :
    dot m (y t).1 (y t).2.2.2 = dot m (y r).1 (y r).2.2.2 := by
  refine const_of_deriv hS hc (f := fun t ↦ dot m (y t).1 (y t).2.2.2) (fun x hx ↦ ?_) ht hr
  obtain ⟨h1, h2, h3, h4⟩ := parts hy hx
  refine (hasDerivAt_dot (m := m) h1 h4).congr_deriv ?_
  have ho := gap_pos_of_ordered (hy x hx).2
  rw [velocity_product hS hy hJ hx, dot_comm (y x).1, dot_neg_left,
    dot_rforce_self (Z := (y x).2.1) (W := (y x).1) fun i j hij ↦ by
      rw [gap_symm]; exact ho i j hij, rpotential_symm (y x).2.1]
  ring

end Solution

end Saari
