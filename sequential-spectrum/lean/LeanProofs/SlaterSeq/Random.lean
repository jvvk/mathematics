/-
Bounded differences for a finite product of independent uniform choices (McDiarmid's inequality with the
constant `1/2` in place of `2`), stated by counting outcomes.
-/
import Mathlib

namespace SlaterSeq

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Re-choosing one coordinate does not change the total. -/
lemma sum_update (i : ι) (F : (∀ j, R j) → ℝ) :
    ∑ ω, ∑ a, F (update ω i a) = Fintype.card (R i) * ∑ ω, F ω := by
  rw [← Fintype.sum_prod_type' (f := fun ω a ↦ F (update ω i a))]
  have : ∑ z : (∀ j, R j) × R i, F (update z.1 i z.2) = ∑ z : (∀ j, R j) × R i, F z.1 := by
    refine Finset.sum_nbij' (fun z ↦ (update z.1 i z.2, z.1 i)) (fun z ↦ (update z.1 i z.2, z.1 i))
      (by simp) (by simp) ?_ ?_ (by simp)
    · rintro ⟨ω, a⟩ -; simp
    · rintro ⟨ω, a⟩ -; simp
  rw [this, Fintype.sum_prod_type_right]
  simp only [sum_const, card_univ, nsmul_eq_mul]

/-- One step: a centred family of numbers in `[-c, c]`. -/
lemma sum_exp_le {A : Type*} [Fintype A] {x : A → ℝ} {c l : ℝ} (hc : 0 < c) (h0 : ∑ a, x a = 0)
    (hx : ∀ a, |x a| ≤ c) :
    ∑ a, Real.exp (l * x a) ≤ Real.exp (l ^ 2 * c ^ 2 / 2) * Fintype.card A := by
  have h1 : ∀ a, Real.exp (l * x a) ≤ Real.cosh (l * c) + x a / c * Real.sinh (l * c) := fun a ↦ by
    have := Real.exp_mul_le_cosh_add_mul_sinh (t := x a / c)
      (by rw [abs_div, abs_of_pos hc, div_le_one hc]; exact hx a) (l * c)
    rwa [show x a / c * (l * c) = l * x a by field_simp] at this
  calc _ ≤ _ := sum_le_sum fun a _ ↦ h1 a
    _ = Real.cosh (l * c) * Fintype.card A := by
        rw [sum_add_distrib, ← sum_mul, ← sum_div, h0, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by
        gcongr
        refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
        ring_nf

variable [∀ i, Nonempty (R i)]

/-- The exponential moment of a function with bounded differences that depends on the coordinates in
`s` only. -/
lemma sum_exp_sub_le {c l : ℝ} (hc : 0 < c) (s : Finset ι) : ∀ (f : (∀ i, R i) → ℝ) (μ : ℝ),
    (∀ ω ω', (∀ i ∈ s, ω i = ω' i) → f ω = f ω') → (∀ ω i a, |f (update ω i a) - f ω| ≤ c) →
    ∑ ω, f ω = μ * Fintype.card (∀ i, R i) →
    ∑ ω, Real.exp (l * (f ω - μ)) ≤ Real.exp (l ^ 2 * c ^ 2 / 2 * #s) * Fintype.card (∀ i, R i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f μ hf _ hμ
    obtain ⟨ω₀⟩ : Nonempty (∀ i, R i) := inferInstance
    have h : ∀ ω, f ω = f ω₀ := fun ω ↦ hf _ _ (by simp)
    have hcard : (0 : ℝ) < Fintype.card (∀ i, R i) := by exact_mod_cast Fintype.card_pos
    have : f ω₀ = μ := by
      simp only [h, sum_const, card_univ, nsmul_eq_mul] at hμ
      rw [mul_comm] at hμ
      exact mul_right_cancel₀ hcard.ne' hμ
    simp [h, this]
  | insert i s hi ih =>
    intro f μ hf hb hμ
    have hR : (0 : ℝ) < Fintype.card (R i) := by exact_mod_cast Fintype.card_pos
    set r : ℝ := (Fintype.card (R i) : ℝ) with hr
    let f' : (∀ i, R i) → ℝ := fun ω ↦ (∑ a, f (update ω i a)) / r
    have hdiff : ∀ ω ω', (∀ a, |f (update ω i a) - f (update ω' i a)| ≤ c) → |f' ω - f' ω'| ≤ c := by
      intro ω ω' h
      simp only [f']
      rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hR, div_le_iff₀ hR]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ ↦ h a).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    have h1 := ih f' μ ?_ ?_ ?_
    · have h2 : r * ∑ ω, Real.exp (l * (f ω - μ)) ≤
          r * (Real.exp (l ^ 2 * c ^ 2 / 2) * ∑ ω, Real.exp (l * (f' ω - μ))) := by
        rw [hr, ← sum_update i, mul_left_comm, mul_sum, mul_sum]
        refine sum_le_sum fun ω _ ↦ ?_
        have hz : ∑ a, (f (update ω i a) - f' ω) = 0 := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
          simp only [f']; field_simp; ring
        have hx : ∀ a, |f (update ω i a) - f' ω| ≤ c := fun a ↦ by
          have e : f (update ω i a) - f' ω = (∑ b, (f (update ω i a) - f (update ω i b))) / r := by
            rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hr]
            simp only [f']; field_simp
          rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
          have h5 : ∀ b ∈ (univ : Finset (R i)), |f (update ω i a) - f (update ω i b)| ≤ c := by
            intro b _
            have := hb (update ω i b) i a
            rwa [update_idem] at this
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h5).trans (le_of_eq ?_))
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
        have := mul_le_mul_of_nonneg_left (sum_exp_le (l := l) hc hz hx)
          (Real.exp_pos (l * (f' ω - μ))).le
        rw [mul_sum] at this
        calc _ = ∑ a, Real.exp (l * (f' ω - μ)) * Real.exp (l * (f (update ω i a) - f' ω)) := by
              refine sum_congr rfl fun a _ ↦ ?_
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := this
          _ = _ := by ring
      have h3 := le_of_mul_le_mul_left h2 hR
      refine h3.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [← mul_assoc, ← Real.exp_add, card_insert_of_notMem hi]
      push_cast; congr 2; ring
    · intro ω ω' h
      simp only [f']
      congr 1
      refine sum_congr rfl fun a _ ↦ hf _ _ fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · rw [update_of_ne hji, update_of_ne hji]; exact h j (mem_of_mem_insert_of_ne hj hji)
    · intro ω j a
      refine hdiff _ _ fun b ↦ ?_
      by_cases hji : j = i
      · subst hji; rw [update_idem, sub_self, abs_zero]; exact hc.le
      · rw [update_comm hji]; exact hb _ _ _
    · simp only [f']
      rw [← sum_div, sum_update, hμ, ← hr]; field_simp

/-- **Bounded differences**, upper tail. -/
theorem card_upper_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hι : 0 < Fintype.card ι)
    (f : (∀ i, R i) → ℝ) (μ : ℝ) (hb : ∀ ω i a, |f (update ω i a) - f ω| ≤ c)
    (hμ : ∑ ω, f ω = μ * Fintype.card (∀ i, R i)) [DecidablePred fun ω ↦ μ + t ≤ f ω] :
    (#{ω | μ + t ≤ f ω} : ℝ) ≤
      Real.exp (-(t ^ 2 / (2 * c ^ 2 * Fintype.card ι))) * Fintype.card (∀ i, R i) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hι
  set l := t / (c ^ 2 * n) with hl
  have hl0 : 0 ≤ l := by positivity
  have h := sum_exp_sub_le (l := l) hc univ f μ (fun ω ω' h ↦ by
    rw [show ω = ω' from funext fun i ↦ h i (mem_univ _)]) hb hμ
  rw [card_univ, ← hn] at h
  have h1 : (#{ω | μ + t ≤ f ω} : ℝ) * Real.exp (l * t) ≤ ∑ ω, Real.exp (l * (f ω - μ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun ω hω ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ (Real.exp_pos _).le)
    have := (mem_filter.1 hω).2
    gcongr; linarith
  have h2 := h1.trans h
  rw [← le_div_iff₀ (Real.exp_pos _)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_div_right_comm, ← Real.exp_sub]
  congr 2
  rw [hl]; field_simp; ring

/-- **Bounded differences**, two-sided. -/
theorem card_deviation_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hι : 0 < Fintype.card ι)
    (f : (∀ i, R i) → ℝ) (μ : ℝ) (hb : ∀ ω i a, |f (update ω i a) - f ω| ≤ c)
    (hμ : ∑ ω, f ω = μ * Fintype.card (∀ i, R i)) [DecidablePred fun ω ↦ t ≤ |f ω - μ|] :
    (#{ω | t ≤ |f ω - μ|} : ℝ) ≤
      2 * Real.exp (-(t ^ 2 / (2 * c ^ 2 * Fintype.card ι))) * Fintype.card (∀ i, R i) := by
  classical
  have h1 := card_upper_le hc ht hι f μ hb hμ
  have h2 := card_upper_le hc ht hι (fun ω ↦ -f ω) (-μ) (fun ω i a ↦ by
    rw [show -f (update ω i a) - -f ω = -(f (update ω i a) - f ω) by ring, abs_neg]; exact hb ω i a)
    (by rw [sum_neg_distrib, hμ]; ring)
  have h3 : #{ω | t ≤ |f ω - μ|} ≤ #{ω | μ + t ≤ f ω} + #{ω | -μ + t ≤ -f ω} := by
    refine (card_le_card fun ω hω ↦ ?_).trans (card_union_le _ _)
    have := (mem_filter.1 hω).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases le_abs.1 this with h | h
    · left; linarith
    · right; linarith
  have h4 : (#{ω | t ≤ |f ω - μ|} : ℝ) ≤ #{ω | μ + t ≤ f ω} + #{ω | -μ + t ≤ -f ω} := by
    exact_mod_cast h3
  linarith

end SlaterSeq
