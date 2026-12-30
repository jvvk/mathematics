import LeanProofs.SortTime.Setup
import LeanProofs.SortTime.Bits

/-! A row-wise sufficient event for the first column change. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical

def zeros {n : ℕ} (x : Fin n → Bool) := #{j | x j = false}

theorem first_change {m n : ℕ} [NeZero m] (A : Mat m n)
    (h : ∀ i, width n ≤ zeros (A i) ∧ ¬ ZeroOn (A i) (width n)) :
    ¬ Holds (tr (R A 0)) (width n) := by
  intro hf
  let B := R A 0
  have he : B 0 = A (perm A 0) := by unfold B; rw [R_eq]; rfl
  have hi : width n ≤ zeros (B 0) ∧ ¬ ZeroOn (B 0) (width n) := by
    rw [he]; exact h _
  apply hi.2
  intro j hj
  have hp : pop (tr B) 1 = zeros (B 0) := by
    unfold pop zeros
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz => hz 0 (by simp), fun hz i hi => by
      have : i = 0 := Fin.ext (by change i.val = 0; omega)
      subst i; exact hz⟩
  have hz := (zero_rank (tr B) 1 j).mpr (by rw [hp]; exact hj.trans_le hi.1)
  have h0 : B 0 (perm (tr B) j) = false := hz 0 (by simp)
  rw [show perm (tr B) j = j from hf j hj] at h0
  exact h0

theorem union_two {α : Type} [Fintype α] (P Q : α → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  unfold prob avg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem prob_mono {α : Type} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  unfold prob avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp [hp]; split <;> norm_num

theorem prob_change_instance {α : Type} {I : Fintype α} [J : Fintype α]
    {P : α → Prop} {x : ℝ} (h : @prob α I P ≤ x) : @prob α J P ≤ x := by
  rw [Subsingleton.elim J I]
  exact h

theorem row_failure (n w : ℕ) (hw : w ≤ n) :
    prob (fun x : Fin n → Bool => zeros x < w ∨ ZeroOn x w) ≤
      exp (log 2 * w - n / 4) + (1 / 2 : ℝ) ^ w := by
  apply (union_two (fun x : Fin n → Bool => zeros x < w) (fun x => ZeroOn x w)).trans
  apply add_le_add
  · let P := fun t : Bool => t = false
    have hp : prob P = 1 / 2 := by
      unfold prob avg P
      simp
    have h := lower_tail (ι := Fin n) P w
    rw [hp, Fintype.card_fin, show (n : ℝ) * (1 / 2) / 2 = n / 4 by ring] at h
    have hm : prob (fun x : Fin n → Bool => zeros x < w) ≤
        prob (fun x : Fin n → Bool => (hits P x : ℝ) ≤ w) := by
      apply prob_mono
      intro x hx
      have e : zeros x = hits P x := by
        unfold zeros hits P
        congr 1
        ext; simp
      rw [← e]
      exact Nat.cast_le.mpr hx.le
    have h' := prob_change_instance (J := (inferInstance : Fintype (Fin n → Bool))) h
    exact hm.trans h'
  · let f := Fin.castLE hw
    rw [← pattern_prob f (Fin.castLE_injective hw) (fun _ => false)]
    refine prob_mono (P := fun x : Fin n → Bool => ZeroOn x w) (Q := fun x => x ∘ f = fun _ => false) ?_
    intro x hx
    exact funext fun i => hx (f i) i.isLt

section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
theorem avg_product (D : α → β → ℝ) :
    avg (fun x : α → β => ∏ i, D i (x i)) = ∏ i, avg (D i) := by
  unfold avg
  rw [← Fintype.prod_sum D, prod_div_distrib]
  simp

theorem prob_eval (P : β → Prop) (i : α) :
    prob (fun x : α → β => P (x i)) = prob P := by
  let D := fun j : α => fun t : β => if j = i then (if P t then (1 : ℝ) else 0) else 1
  have he (x : α → β) : (∏ j, D j (x j)) = if P (x i) then 1 else 0 := by
    simp [D]
  have hh := avg_product D
  simp_rw [he] at hh
  rw [prod_eq_single i] at hh
  · exact hh.trans (by simp [D, prob])
  · intro j _ hj
    simp [D, hj, avg, NeZero.ne]
  · simp

end

theorem first_failure (m n : ℕ) [NeZero m] (hw : width n ≤ n) :
    prob (fun A : Mat m n => Holds (tr (R A 0)) (width n)) ≤
    m * (exp (log 2 * width n - n / 4) + (1 / 2 : ℝ) ^ width n) := by
  let P := fun x : Fin n → Bool => zeros x < width n ∨ ZeroOn x (width n)
  refine le_trans (prob_mono (Q := fun A : Mat m n => ∃ i, P (A i)) ?_) ?_
  · intro A h
    by_contra! he
    apply first_change A _ h
    intro i
    have := he i
    unfold P at this
    exact ⟨le_of_not_gt fun hl => this (Or.inl hl), fun hz => this (Or.inr hz)⟩
  · apply le_trans (union_bound (fun (i : Fin m) (A : Mat m n) => P (A i)))
    have he (i : Fin m) : prob (fun A : Mat m n => P (A i)) = prob P := prob_eval P i
    refine le_trans (sum_le_sum (fun i _ => (he i).le)) ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (row_failure n _ hw) (by positivity)

end
end SortTime
