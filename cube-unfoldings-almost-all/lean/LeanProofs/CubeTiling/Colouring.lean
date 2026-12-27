import LeanProofs.CubeTiling.PermConc

/-!
# Random colourings (the common part of Lemmas 4.2 and 10.3)

Every position gets a colour, independently, with a given law. `expr_tail` counts the `z` for which
`l` expressions in `z` all have a colour in a class `K`, with weights `φ z`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

variable {Pos Col Z : Type} [Fintype Pos] [DecidableEq Pos] [Fintype Col] [Fintype Z]

theorem prob_mono {A : Type} [Fintype A] (p : Law A) {U V : A → Prop} (h : ∀ a, U a → V a) :
    prob p U ≤ prob p V := by
  unfold prob
  refine mono _ fun a => ?_
  by_cases hU : U a
  · rw [if_pos hU, if_pos (h a hU)]
  · rw [if_neg hU]; split_ifs <;> norm_num

theorem prob_false {A : Type} [Fintype A] (p : Law A) {U : A → Prop} (h : ∀ a, ¬ U a) :
    prob p U = 0 := by
  unfold prob
  refine (congrArg (mean p) (funext fun a => if_neg (h a))).trans (constant p 0)

theorem prob_or {A : Type} [Fintype A] (p : Law A) (U V : A → Prop) :
    prob p (fun a => U a ∨ V a) ≤ prob p U + prob p V := by
  unfold prob
  rw [← RandomTree.Colour.add]
  refine mono _ fun a => ?_
  by_cases hU : U a <;> by_cases hV : V a <;> simp [hU, hV]

theorem exists_of_prob {A : Type} [Fintype A] (p : Law A) {U : A → Prop}
    (h : prob p (fun a => ¬ U a) < 1) : ∃ a, U a := by
  by_contra hcon
  push Not at hcon
  have : prob p (fun a => ¬ U a) = 1 := by
    unfold prob
    exact (congrArg (mean p) (funext fun a => if_pos (hcon a))).trans (constant p 1)
  linarith

/-- The probability of a class of colours. -/
def classProb (p : Law Col) (K : Finset Col) : ℝ := ∑ c ∈ K, p.mass c

theorem classProb_mem (p : Law Col) (K : Finset Col) : 0 ≤ classProb p K ∧ classProb p K ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun c _ => p.pos c, ?_⟩
  rw [← p.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => p.pos c

/-- The probability that all positions of `S` have a colour in `K`. -/
theorem mean_all (p : Law Col) (K : Finset Col) (S : Finset Pos) :
    mean (product fun _ : Pos => p) (fun χ => if ∀ q ∈ S, χ q ∈ K then (1 : ℝ) else 0) =
      classProb p K ^ #S := by
  have h1 : ∀ χ : Pos → Col, (product fun _ : Pos => p).mass χ *
      (if ∀ q ∈ S, χ q ∈ K then (1 : ℝ) else 0) =
      ∏ q, (p.mass (χ q) * if q ∈ S then (if χ q ∈ K then 1 else 0) else 1) := by
    intro χ
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    by_cases h : ∀ q ∈ S, χ q ∈ K
    · rw [if_pos h, Finset.prod_congr rfl fun q hq => if_pos (h q hq), Finset.prod_const_one]
    · rw [if_neg h]
      push Not at h
      obtain ⟨q, hq, hq'⟩ := h
      exact (Finset.prod_eq_zero hq (if_neg hq')).symm
  unfold mean
  simp only [h1]
  rw [← Fintype.prod_sum fun (q : Pos) (c : Col) =>
    p.mass c * if q ∈ S then (if c ∈ K then (1 : ℝ) else 0) else 1]
  have h2 : ∀ q : Pos, (∑ c, p.mass c * if q ∈ S then (if c ∈ K then (1 : ℝ) else 0) else 1) =
      if q ∈ S then classProb p K else 1 := by
    intro q
    by_cases h : q ∈ S
    · simp [h, classProb]
    · simp [h, p.total]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem ind_diff {x : ℝ} (hx : |x| ≤ 1) (A B : Prop) [Decidable A] [Decidable B] :
    |x * (if A then (1 : ℝ) else 0) - x * (if B then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp [hx]

theorem expr_tail (p : Law Col) (K : Finset Col) {l : ℕ} (e : Fin l → Z → Pos) (φ : Z → ℝ)
    (hφ : ∀ z, |φ z| ≤ 1) {D : ℕ} (hD : ∀ i q, #(univ.filter fun z => e i z = q) ≤ D) {E : ℝ}
    (hE : (#(univ.filter fun z => ¬ Function.Injective fun i => e i z) : ℝ) ≤ E) {b : ℝ}
    (hb : 0 ≤ b) (hl : 0 < l) (hD0 : 0 < D) (hP : 0 < Fintype.card Pos) :
    prob (product fun _ : Pos => p) (fun χ => E + b ≤
      |∑ z, φ z * (if ∀ i, χ (e i z) ∈ K then (1 : ℝ) else 0) - classProb p K ^ l * ∑ z, φ z|) ≤
      2 * exp (-(b ^ 2 / (2 * Fintype.card Pos * (l * D : ℝ) ^ 2))) := by
  let P := product fun _ : Pos => p
  let α := classProb p K
  let F : (Pos → Col) → ℝ := fun χ => ∑ z, φ z * (if ∀ i, χ (e i z) ∈ K then (1 : ℝ) else 0)
  have hα := classProb_mem p K
  have hch : Changes F fun _ => (l * D : ℝ) := by
    intro q χ a a'
    simp only [F]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ z, ∑ i, (if e i z = q then (1 : ℝ) else 0) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          by_cases h : ∃ i, e i z = q
          · obtain ⟨i, hi⟩ := h
            have h1 : (1 : ℝ) ≤ ∑ i, (if e i z = q then (1 : ℝ) else 0) := by
              rw [Finset.sum_boole]
              exact_mod_cast Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
            refine le_trans ?_ h1
            exact ind_diff (hφ z) _ _
          · push Not at h
            have h1 : ∀ c, (∀ i, Function.update χ q c (e i z) ∈ K) ↔ ∀ i, χ (e i z) ∈ K := by
              intro c; simp only [Function.update_of_ne (h _)]
            rw [if_congr (h1 a) rfl rfl, if_congr (h1 a') rfl rfl, sub_self, abs_zero]
            exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      _ = ∑ i, (#(univ.filter fun z => e i z = q) : ℝ) := by
          rw [Finset.sum_comm]; simp only [Finset.sum_boole]
      _ ≤ ∑ _i : Fin l, (D : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hD i q
      _ = l * D := by simp
  have hmean : |mean P F - α ^ l * ∑ z, φ z| ≤ E := by
    have h1 : mean P F = ∑ z, φ z * α ^ #(univ.image fun i => e i z) := by
      simp only [F]
      have : mean P (fun χ => ∑ z, φ z * (if ∀ i, χ (e i z) ∈ K then (1 : ℝ) else 0)) =
          ∑ z, φ z * mean P (fun χ => if ∀ q ∈ univ.image fun i => e i z, χ q ∈ K then (1 : ℝ) else 0) := by
        simp only [mean, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun χ _ => ?_
        simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
        ring
      rw [this]
      exact Finset.sum_congr rfl fun z _ => by rw [mean_all]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ hE
    rw [Finset.card_filter]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    by_cases h : Function.Injective fun i => e i z
    · rw [Finset.card_image_of_injective _ h]
      rw [Finset.card_univ, Fintype.card_fin, mul_comm (φ z), sub_self, abs_zero]
      split_ifs <;> norm_num
    · rw [if_pos h]
      have h2 : ∀ n, 0 ≤ α ^ n ∧ α ^ n ≤ 1 := fun n => ⟨pow_nonneg hα.1 n, pow_le_one₀ hα.1 hα.2⟩
      rw [show φ z * α ^ #(univ.image fun i => e i z) - α ^ l * φ z =
        φ z * (α ^ #(univ.image fun i => e i z) - α ^ l) by ring, abs_mul]
      have h3 : |α ^ #(univ.image fun i => e i z) - α ^ l| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(h2 #(univ.image fun i => e i z)).1,
          (h2 #(univ.image fun i => e i z)).2, (h2 l).1, (h2 l).2]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hφ z) h3 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hP' : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast hP
  have ht := two_sided (fun _ : Pos => p) hch
    (t := b / (Fintype.card Pos * (l * D : ℝ) ^ 2)) (by positivity) b
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have e1 : (b / (Fintype.card Pos * (l * D : ℝ) ^ 2)) ^ 2 * (Fintype.card Pos * (l * D : ℝ) ^ 2) / 2 -
      b / (Fintype.card Pos * (l * D : ℝ) ^ 2) * b =
      -(b ^ 2 / (2 * Fintype.card Pos * (l * D : ℝ) ^ 2)) := by field_simp; ring
  rw [e1] at ht
  refine le_trans ?_ ht
  unfold prob
  refine mono _ fun χ => ?_
  by_cases hc : E + b ≤ |F χ - α ^ l * ∑ z, φ z|
  · rw [if_pos hc, if_pos]
    have h1 := abs_sub_le (F χ) (mean P F) (α ^ l * ∑ z, φ z)
    linarith
  · rw [if_neg hc]; split_ifs <;> norm_num

end CubeTiling
