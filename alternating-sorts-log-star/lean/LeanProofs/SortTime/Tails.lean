import LeanProofs.SortTime.Definitions

/-! Exponential tilting for counts of independent uniform trials. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def avg (D : α → ℝ) : ℝ := (∑ x, D x) / Fintype.card α
def prob (P : α → Prop) : ℝ := avg (fun x => if P x then 1 else 0)

theorem union_bound (P : ι → α → Prop) :
    prob (fun x => ∃ i, P i x) ≤ ∑ i, prob (P i) := by
  unfold prob avg
  rw [← sum_div, sum_comm (s := (univ : Finset ι))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  split
  · next h =>
      obtain ⟨i, hi⟩ := h
      exact le_trans (show (1 : ℝ) ≤ if P i x then 1 else 0 by simp [hi])
        (single_le_sum (f := fun j => if P j x then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ i))
  · exact sum_nonneg fun _ _ => by split <;> norm_num

theorem product_avg (D : β → ℝ) :
    avg (fun x : ι → β => ∏ i, D (x i)) = avg D ^ Fintype.card ι := by
  unfold avg
  rw [← Fintype.prod_sum (κ := fun _ : ι => β) (fun _ j => D j)]
  simp [div_pow]

def hits (P : β → Prop) (x : ι → β) : ℕ := #{i | P (x i)}

theorem moment [Nonempty β] (P : β → Prop) (t : ℝ) :
    avg (fun x : ι → β => exp (t * hits P x)) =
      (1 + prob P * (exp t - 1)) ^ Fintype.card ι := by
  let D := fun j => if P j then exp t else 1
  have h (x : ι → β) : exp (t * hits P x) = ∏ i, D (x i) := by
    rw [mul_comm, exp_nat_mul]
    simp [D, prod_ite, hits]
  simp_rw [h]
  rw [product_avg]
  have hd : D = fun j => 1 + (if P j then (1 : ℝ) else 0) * (exp t - 1) := by
    funext j; unfold D; split <;> ring
  rw [hd]
  unfold prob avg
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,← sum_mul]
  congr 1
  have hc : (Fintype.card β : ℝ) ≠ 0 := by positivity
  field_simp

theorem chernoff [Nonempty β] (P : β → Prop) (t z : ℝ) (E : (ι → β) → Prop)
    (h : ∀ x, E x → z ≤ t * hits P x) :
    prob E ≤ exp ((Fintype.card ι : ℝ) * prob P * (exp t - 1) - z) := by
  have h1 : prob E * exp z ≤ avg (fun x : ι → β => exp (t * hits P x)) := by
    unfold prob avg
    rw [div_mul_eq_mul_div, sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    split
    · next he => rw [one_mul]; exact exp_le_exp.mpr (h x he)
    · rw [zero_mul]; exact (exp_pos _).le
  rw [moment] at h1
  rw [exp_sub, le_div_iff₀ (exp_pos z), mul_assoc, exp_nat_mul]
  refine h1.trans (pow_le_pow_left₀ ?_ ?_ _)
  · have h2 : 0 ≤ avg (fun j => if P j then exp t else 1) := by
      unfold avg; exact div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (by positivity)
    have h3 := moment (ι := Unit) P t
    simp only [Fintype.card_unit, pow_one] at h3
    rw [← h3]
    unfold avg; exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
  · rw [add_comm]; exact add_one_le_exp _

theorem upper_tail [Nonempty β] (P : β → Prop) (r : ℝ) :
    prob (fun x : ι → β => r ≤ hits P x) ≤
      exp ((Fintype.card ι : ℝ) * prob P - log 2 * r) := by
  simpa only [exp_log (show (0 : ℝ) < 2 by norm_num), show (2 : ℝ) - 1=1 by norm_num, mul_one]
    using chernoff P (log 2) (log 2 * r) (fun x : ι → β => r ≤ hits P x)
      (fun _ hx => mul_le_mul_of_nonneg_left hx (by positivity))

theorem lower_tail [Nonempty β] (P : β → Prop) (r : ℝ) :
    prob (fun x : ι → β => (hits P x : ℝ) ≤ r) ≤
      exp (log 2 * r - (Fintype.card ι : ℝ) * prob P / 2) := by
  have h := chernoff P (-log 2) (-log 2 * r) (fun x : ι → β => (hits P x : ℝ) ≤ r)
    (fun _ hx => mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (by positivity)))
  rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)] at h
  convert h using 2
  ring

end
end SortTime
