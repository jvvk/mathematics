import LeanProofs.Saari.ImagIdentities
import Mathlib.Analysis.ODE.Gronwall

/-!
# Growth bound in imaginary time

While all gap products stay above `δ`, the field grows at most linearly, so a solution grows at
most exponentially.
-/

open Finset Set

namespace Saari

variable {B : Type*} [Fintype B] {m : B → ℝ}

lemma abs_rforce_le (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 < δ) {Z W : B → ℝ}
    (h : ∀ i j, i ≠ j → δ ≤ gap Z W i j) (i : B) :
    |rforce m Z W i| ≤ (2 * (∑ j, m j) * δ ^ (-(3 / 2) : ℝ)) * ‖Z‖ := by
  have e : (2 * (∑ j, m j) * δ ^ (-(3 / 2) : ℝ)) * ‖Z‖
      = ∑ j, m j * (2 * ‖Z‖) * δ ^ (-(3 / 2) : ℝ) := by
    rw [← sum_mul, ← sum_mul]; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  have hj := hm j
  have hd : 0 ≤ δ ^ (-(3 / 2) : ℝ) := by positivity
  rcases eq_or_ne i j with rfl | hij
  · simp only [sub_self, mul_zero, zero_mul, abs_zero]; positivity
  have hg := h i j hij
  have h1 : |Z j - Z i| ≤ 2 * ‖Z‖ := by
    have a1 := norm_le_pi_norm Z j; have a2 := norm_le_pi_norm Z i
    rw [Real.norm_eq_abs] at a1 a2
    exact (abs_sub _ _).trans (by linarith)
  have h2 : |((Z j - Z i) * (W j - W i)) ^ (-(3 / 2) : ℝ)| ≤ δ ^ (-(3 / 2) : ℝ) := by
    change |gap Z W i j ^ _| ≤ _
    rw [abs_of_nonneg (Real.rpow_nonneg (hδ.le.trans hg) _)]
    exact Real.rpow_le_rpow_of_nonpos hδ hg (by norm_num)
  rw [abs_mul, abs_mul, abs_of_pos hj]
  gcongr

lemma norm_rfield_le (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 < δ) {y : State B ℝ}
    (h : ∀ i j, i ≠ j → δ ≤ gap y.1 y.2.1 i j) :
    ‖rfield m y‖ ≤ (1 + 2 * (∑ j, m j) * δ ^ (-(3 / 2) : ℝ)) * ‖y‖ := by
  set c := 2 * (∑ j, m j) * δ ^ (-(3 / 2) : ℝ) with hc
  have hc0 : 0 ≤ c := by
    have := sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hm i).le
    positivity
  have n1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have n2' : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  have n2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans n2'
  have n3' : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans n2'
  have n3 : ‖y.2.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2.2).trans n3'
  have n4 : ‖y.2.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2.2).trans n3'
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hfin : ∀ Z W : B → ℝ, ‖Z‖ ≤ ‖y‖ → (∀ i j, i ≠ j → δ ≤ gap Z W i j) →
      ‖-rforce m Z W‖ ≤ (1 + c) * ‖y‖ := fun Z W hZ hg ↦ by
    rw [norm_neg, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (abs_rforce_le hm hδ hg i).trans ?_
    calc c * ‖Z‖ ≤ c * ‖y‖ := by gcongr
      _ ≤ (1 + c) * ‖y‖ := by nlinarith
  refine norm_prod_le_iff.2 ⟨n3.trans (by nlinarith), norm_prod_le_iff.2 ⟨n4.trans (by nlinarith),
    norm_prod_le_iff.2 ⟨hfin _ _ n1 h, hfin _ _ n2 fun i j hij ↦ ?_⟩⟩⟩
  rw [gap_symm]; exact h i j hij

lemma norm_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y y' : ℝ → E} {τ T C : ℝ}
    (hC : 0 ≤ C) (hτ : τ ≤ T) (hy : ∀ t ∈ Ioo (-τ) τ, HasDerivAt y (y' t) t)
    (hb : ∀ t ∈ Ioo (-τ) τ, ‖y' t‖ ≤ C * ‖y t‖) : ∀ t ∈ Ioo (-τ) τ, ‖y t‖ ≤ ‖y 0‖ * Real.exp (C * T) := by
  have key : ∀ (z z' : ℝ → E), (∀ t ∈ Ioo (-τ) τ, HasDerivAt z (z' t) t) →
      (∀ t ∈ Ioo (-τ) τ, ‖z' t‖ ≤ C * ‖z t‖) → ∀ t ∈ Ioo (-τ) τ, 0 ≤ t →
      ‖z t‖ ≤ ‖z 0‖ * Real.exp (C * T) := by
    intro z z' hz hb t ht h0
    have hm : ∀ x ∈ Icc 0 t, x ∈ Ioo (-τ) τ := fun x hx ↦
      ⟨by linarith [hx.1, ht.1, ht.2], by linarith [hx.2, ht.2]⟩
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z') (δ := ‖z 0‖) (K := C)
      (ε := 0) (a := 0) (b := t) (fun x hx ↦ (hz x (hm x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hz x (hm x (Ico_subset_Icc_self hx))).hasDerivWithinAt) le_rfl
      (fun x hx ↦ by simpa using hb x (hm x (Ico_subset_Icc_self hx))) t ⟨h0, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at this
    refine this.trans ?_
    gcongr; linarith [ht.2]
  intro t ht
  rcases le_total 0 t with h | h
  · exact key y y' hy hb t ht h
  · have := key (fun r ↦ y (-r)) (fun r ↦ -y' (-r))
      (fun r hr ↦ by
        have := (hy (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r)
        rw [neg_one_smul] at this; exact this)
      (fun r hr ↦ by rw [norm_neg]; exact hb (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)
    simpa using this

end Saari
