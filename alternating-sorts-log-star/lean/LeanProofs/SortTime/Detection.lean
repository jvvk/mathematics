import LeanProofs.SortTime.Tails

/-! Fixed-size alternative to Poisson splitting. The two samples have the
same size, and are used for opposite types. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical
variable {β δ ι : Type} [Fintype β] [Fintype δ] [Fintype ι] [Nonempty β]

def Miss (P : δ → β → Prop) (x : ι → β) (j : δ) := ∀ i, ¬ P j (x i)

structure Types (P : δ → β → Prop) (p : ℝ) : Prop where
  mass : ∀ j, prob (P j) = p
  disjoint : ∀ j k y, P j y → P k y → j = k

theorem Types.single {P : δ → β → Prop} {p : ℝ} (h : Types P p) (s : Finset δ) :
    avg (fun y => if ∀ j ∈ s, ¬ P j y then 1 else 0) = 1 - s.card * p := by
  have he (y : β) : (if ∀ j ∈ s, ¬ P j y then (1 : ℝ) else 0) =
      1 - ∑ j ∈ s, if P j y then (1 : ℝ) else 0 := by
    split
    · next h => rw [sum_eq_zero (fun j hj => ite_eq_right (h _ hj)), sub_zero]
    · next hn =>
        push Not at hn
        obtain ⟨j, hj, hp⟩ := hn
        rw [sum_eq_single_of_mem j hj (fun l _ hl =>
          ite_eq_right (fun he => hl (h.disjoint _ _ _ he hp))), ite_eq_left hp, sub_self]
  simp_rw [he]
  unfold avg
  rw [sum_sub_distrib, sum_comm, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_self (by positivity), sum_div]
  have e (j) : (∑ y, if P j y then (1 : ℝ) else 0) / Fintype.card β = p := h.mass j
  simp_rw [e]
  simp

theorem Types.avoid {P : δ → β → Prop} {p : ℝ} (h : Types P p) (s : Finset δ) :
    avg (fun x : ι → β => if ∀ j ∈ s, Miss P x j then 1 else 0) ≤
      exp (-(Fintype.card ι : ℝ) * p) ^ s.card := by
  have he (x : ι → β) :
      (if ∀ j ∈ s, Miss P x j then (1 : ℝ) else 0) =
        ∏ i, if ∀ j ∈ s, ¬ P j (x i) then (1 : ℝ) else 0 := by
    split
    · next hh => exact (prod_eq_one (fun i _ => ite_eq_left (fun j hj => hh j hj i))).symm
    · next hh =>
        unfold Miss at hh
        push Not at hh
        obtain ⟨j, hj, i, hi⟩ := hh
        exact (prod_eq_zero (mem_univ i) (ite_eq_right (fun h => h j hj hi))).symm
  refine le_trans (le_of_eq (congrArg avg (funext he))) ?_
  rw [product_avg (D := fun y => if ∀ j ∈ s, ¬ P j y then 1 else 0)]
  have hn : 0 ≤ avg (fun y => if ∀ j ∈ s, ¬ P j y then 1 else 0) := by
    unfold avg; exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  rw [h.single] at hn ⊢
  rw [← exp_nat_mul, show (s.card : ℝ) * (-(Fintype.card ι : ℝ) * p) =
      Fintype.card ι * (-(s.card : ℝ) * p) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ hn (by linarith [add_one_le_exp (-(s.card : ℝ) * p)]) _

theorem prod_indicator (s : Finset δ) (P : δ → Prop) :
    (∏ j ∈ s, if P j then (1 : ℝ) else 0) = if ∀ j ∈ s, P j then 1 else 0 := by
  split
  · next h => exact prod_eq_one fun j hj => ite_eq_left (h _ hj)
  · next h =>
      push Not at h
      obtain ⟨j, hj, h⟩ := h
      exact prod_eq_zero hj (ite_eq_right h)

theorem Types.transform {P : δ → β → Prop} {p : ℝ} (h : Types P p)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    avg (fun x : ι → β => ∏ j, if Miss P x j then 1 else z) ≤
      ((1 - z) * exp (-(Fintype.card ι : ℝ) * p) + z) ^ Fintype.card δ := by
  have he (x : ι → β) (j : δ) : (if Miss P x j then 1 else z) =
      (1 - z) * (if Miss P x j then 1 else 0) + z := by split <;> ring
  simp_rw [he, Fintype.prod_add]
  have hh := Fintype.prod_add (fun _ : δ => (1 - z) * exp (-(Fintype.card ι : ℝ) * p)) (fun _ => z)
  rw [prod_const, card_univ] at hh
  rw [hh, avg, sum_comm, sum_div]
  apply sum_le_sum
  intro s _
  simp_rw [prod_mul_distrib, prod_indicator, prod_const]
  rw [← sum_mul,← mul_sum]
  have hb := h.avoid (ι := ι) s
  unfold avg at hb
  rw [mul_div_right_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (pow_nonneg (by linarith) _)) (by positivity)

theorem detection_bound {P Q : δ → β → Prop} {p : ℝ} (hp : 0 ≤ p)
    (hP : Types P p) (hQ : Types Q p) :
    prob (fun xy : (ι → β) × (ι → β) => ∀ j, Miss P xy.1 j ∨ Miss Q xy.2 j) ≤
      (1 - (1 - exp (-(Fintype.card ι : ℝ) * p)) ^ 2) ^ Fintype.card δ := by
  let z := exp (-(Fintype.card ι : ℝ) * p)
  have ht := hP.transform (ι := ι) z (by unfold z; positivity) (by
    unfold z; rw [exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (by simp) hp)
  rw [show 1 - (1 - z) ^ 2 = (1 - z) * z + z by ring]
  apply le_trans _ ht
  unfold prob avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,← div_div]
  rw [sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  let s := univ.filter (fun j => ¬ Miss P x j)
  have he : (∏ j, if Miss P x j then 1 else z) = z ^ s.card := by
    simp [prod_ite, s]
  rw [he]
  apply le_trans _ (hQ.avoid s)
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y _
  split
  · next h =>
      have hh : ∀ j ∈ s, Miss Q y j := fun j hj => (h j).resolve_left (mem_filter.mp hj).2
      exact le_of_eq (ite_eq_left hh).symm
  · split <;> norm_num

theorem detection_exp (x : ℝ) (hx : 0 ≤ x) (D : ℕ) :
    (1 - (1 - exp (-x)) ^ 2) ^ D ≤ exp (D * (-(min (x ^ 2) x) / 4)) := by
  rw [exp_nat_mul]
  have hh : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hl := exp_pos (-x)
  apply pow_le_pow_left₀ (by nlinarith) _ _
  by_cases h : x ≤ 1
  · have he : x / 2 ≤ 1 - exp (-x) := by
      rw [exp_neg]
      have hinv := one_div_le_one_div_of_le (by linarith : 0 < x + 1) (add_one_le_exp x)
      rw [one_div, one_div] at hinv
      have h1 : (x + 1)⁻¹ ≤ 1 - x / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < x + 1)]
        nlinarith
      linarith
    apply le_trans _ (add_one_le_exp _)
    nlinarith [min_le_left (x ^ 2) x]
  · have he : 2 * exp (-x) ≤ exp (-(min (x ^ 2) x) / 4) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ)<2), ← exp_add, exp_le_exp]
      linarith [Real.log_two_lt_d9, min_le_right (x ^ 2) x]
    nlinarith

end
end SortTime
