import LeanProofs.SortTime.Square

/-! Finite upper bounds for both exceptional events in the initial square exposure. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical
variable {n d N : ℕ}

theorem missing_pattern {n m k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (v : Fin k → Bool) :
    prob (fun A : Mat m n => ∀ i, A i ∘ f ≠ v) ≤ exp (-(m : ℝ) * (1 / 2) ^ k) := by
  let P := fun x : Fin n → Bool => x ∘ f = v
  let D := fun x => if P x then (0 : ℝ) else 1
  have he : prob (fun A : Mat m n => ∀ i, A i ∘ f ≠ v) =
      avg (fun A : Mat m n => ∏ i, D (A i)) := by
    unfold prob
    apply congrArg avg
    funext A
    split
    · next h =>
        exact (prod_eq_one (fun i _ => ite_eq_right (show ¬ P (A i) from h i))).symm
    · next h =>
        push Not at h
        obtain ⟨i, hi⟩ := h
        have h0 : D (A i) = 0 := ite_eq_left (show P (A i) from hi)
        exact (prod_eq_zero (mem_univ i) h0).symm
  have hD : avg D = 1 - (1 / 2 : ℝ) ^ k := by
    have h (x) : D x = 1 - @ite ℝ (P x) (Classical.propDecidable _) 1 0 := by
      by_cases he : P x <;> simp [D, he]
    rw [← pattern_prob f hf v]
    change avg D = 1 - prob P
    unfold prob avg
    simp_rw [h]
    rw [sum_sub_distrib, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
      div_self (by positivity)]
  rw [he, avg_product (fun _ : Fin m => D), prod_const, card_univ, Fintype.card_fin,
    neg_mul,← mul_neg, exp_nat_mul]
  apply pow_le_pow_left₀ (avg_nonneg _ (fun _ => by unfold D; split <;> norm_num))
  rw [hD]
  linarith [add_one_le_exp (-((1 / 2 : ℝ) ^ k))]

theorem inside_risk (hd : d ≤ n) :
    prob (fun A : Mat n n => ¬ Inside A d) ≤ d * exp (-(n : ℝ) * (1 / 2) ^ d) := by
  let f := Fin.castLE hd
  let v := fun j t : Fin d => decide (t = j)
  let bad := fun j (A : Mat n n) => ∀ i, A i ∘ f ≠ v j
  refine le_trans (prob_mono (Q := fun A => ∃ j, bad j A) ?_) ((union_bound bad).trans ?_)
  · intro A h
    by_contra! he
    apply h
    intro i j hij hj
    let u : Fin d := ⟨j.val, hj⟩
    have hx := he u
    unfold bad at hx
    push Not at hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨l,?_,?_⟩
    · intro t ht
      let w : Fin d := ⟨t.val, by omega⟩
      have hne : w ≠ u := by intro h; have hval : t.val = j.val := congrArg (fun x : Fin d => x.val) h; omega
      exact (congrFun hl w).trans (by simp [v, hne])
    · exact (congrFun hl u).trans (by simp [v])
  · refine le_trans (sum_le_sum (fun j _ =>
      missing_pattern (m := n) f (Fin.castLE_injective hd) (v j))) ?_
    simp

theorem size_risk (hd : d ≤ n) (l u : ℝ)
    (h : ∀ m : ℕ, l ≤ m → (m : ℝ) ≤ u → Admissible m N) :
    prob (fun A : Mat n n => ¬ Admissible (sqRows A d).card N) ≤
    exp (log 2 * l - n * (1 / 2 : ℝ) ^ d / 2) + exp (n * (1 / 2 : ℝ) ^ d - log 2 * u) := by
  let f := Fin.castLE hd
  let P := fun x : Fin n → Bool => x ∘ f = fun _ => false
  have hp : prob P = (1 / 2 : ℝ) ^ d := pattern_prob f (Fin.castLE_injective hd) _
  have he (A : Mat n n) : (sqRows A d).card = hits P A := by
    unfold sqRows hits
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      exact funext (fun j => hz (f j) j.isLt)
    · intro hx j hj
      exact congrFun hx ⟨j.val, hj⟩
  let L := fun A : Mat n n => (hits P A : ℝ) ≤ l
  let U' := fun A : Mat n n => u ≤ hits P A
  refine le_trans (prob_mono (Q := fun A => L A ∨ U' A) ?_) ((union_two L U').trans ?_)
  · intro A ha
    by_contra! hn
    apply ha
    rw [he]
    exact h _ (le_of_not_ge hn.1) (le_of_not_ge hn.2)
  · have hl := lower_tail (ι := Fin n) P l
    have hu := upper_tail (ι := Fin n) P u
    rw [hp, Fintype.card_fin] at hl hu
    exact add_le_add (prob_change_instance hl) (prob_change_instance hu)

theorem square_numerical (hall : n = d + N) (hlo : Nat.log 2 n ≤ N)
    (l u L c : ℝ) (hL : 0 ≤ L)
    (h : ∀ m : ℕ, l ≤ m → (m : ℝ) ≤ u → Admissible m N)
    (hl : ∀ m, Admissible m N → ((N : ℝ) ^ 2 + N) * (1 / 2) ^ m ≤ L)
    (hc : (L + (exp (log 2 * l - n * (1 / 2 : ℝ) ^ d / 2) + exp (n * (1 / 2 : ℝ) ^ d - log 2 * u)) +
      d * exp (-(n : ℝ) * (1 / 2) ^ d)) * (2 * n + 2) ≤ c) :
    Nonempty (SquareData n c) := by
  let g : Fin N → Fin n := fun i => ⟨d + i.val, by omega⟩
  apply square_data (g := g) (fun _ => rfl) hall hlo hL hl
  exact le_trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add le_rfl (size_risk (by omega : d ≤ n) l u h))
      (inside_risk (by omega : d ≤ n))) (by positivity)) hc

end
end SortTime
