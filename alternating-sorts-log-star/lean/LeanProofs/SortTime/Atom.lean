import LeanProofs.SortTime.Tails

/-! A finite-difference proof of anti-concentration, without Stirling's formula. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical
variable {β ι : Type} [Fintype β] [Fintype ι] [Nonempty β]

def resample (i : ι) (z : (ι → β) × β) :=
  (Function.update z.1 i z.2, z.1 i)

theorem hit_update (P : β → Prop) (x : ι → β) (i : ι) (y : β)
    (hx : ¬ P (x i)) (hy : P y) :
    hits P (Function.update x i y) = hits P x + 1 := by
  have he : ({j | P (Function.update x i y j)} : Finset ι) =
      insert i ({j | P (x j)} : Finset ι) := by
    ext j
    by_cases h : j = i
    · subst j; simp [hy]
    · simp [h]
  unfold hits; rw [he, card_insert_of_notMem (by simp [hx])]

theorem detailed_balance (P : β → Prop) (i : ι) (f : ℕ → ℝ) :
    ∑ x : ι → β, (if P (x i) then 0 else prob P * f (hits P x + 1)) =
    ∑ x : ι → β, (if P (x i) then (1 - prob P) * f (hits P x) else 0) := by
  have hinv : Function.Involutive (resample (β := β) i) := by
    rintro ⟨x, y⟩
    simp [resample]
  let e : ((ι → β) × β) ≃ ((ι → β) × β) := ⟨_, _, hinv, hinv⟩
  have hs := Fintype.sum_equiv e
    (fun z => if P (z.1 i) then 0 else (if P z.2 then (1 : ℝ) else 0) * f (hits P z.1 + 1))
    (fun z => if P (z.1 i) then (1 - (if P z.2 then (1 : ℝ) else 0)) * f (hits P z.1) else 0)
    (by
      rintro ⟨x, y⟩
      change _ = if P (Function.update x i y i) then
        (1 - (if P (x i) then (1 : ℝ) else 0)) * f (hits P (Function.update x i y)) else 0
      by_cases hx : P (x i) <;> by_cases hy : P y <;>
        simp [hx, hy]
      rw [hit_update P x i y hx hy])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  have hc : (Fintype.card β : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hc
  rw [mul_sum, mul_sum]
  refine Eq.trans ?_ (hs.trans ?_) <;> apply sum_congr rfl <;> intro x _
  all_goals
    by_cases hx : P (x i) <;>
      simp only [hx, ↓reduceIte, sum_const_zero,
        mul_zero, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, prob, avg]
    all_goals field_simp

theorem binomial_balance (P : β → Prop) (f : ℕ → ℝ) :
    ∑ x : ι → β, ((Fintype.card ι : ℝ) - hits P x) * (prob P * f (hits P x + 1)) =
    ∑ x : ι → β, (hits P x : ℝ) * ((1 - prob P) * f (hits P x)) := by
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => detailed_balance P (i : ι) f)
  rw [sum_comm, sum_comm (s := (univ : Finset ι))] at hs
  refine Eq.trans ?_ (hs.trans ?_) <;> apply sum_congr rfl <;> intro x _
  · have h : (Fintype.card ι : ℝ) - hits P x =
        ∑ i, (1 - if P (x i) then (1 : ℝ) else 0) := by
      rw [sum_sub_distrib, sum_boole]; simp [hits]
    rw [h, sum_mul]
    apply sum_congr rfl
    intro i _
    split <;> ring
  · rw [show (hits P x : ℝ) = ∑ i, if P (x i) then (1 : ℝ) else 0 by
      rw [sum_boole]; rfl, sum_mul]
    apply sum_congr rfl
    intro i _
    split <;> ring

def testAtom (n p : ℝ) (k j : ℕ) : ℝ :=
  (if k < j then 2 * √n else 0) - (j - n * p)

theorem atom_point {n p : ℝ} (k j : ℕ) (hj : (j : ℝ) ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    (if j = k then (1 : ℝ) else 0) * (p * n * √n) ≤
      2 * n + ((n - j) * (p * testAtom n p k (j + 1)) - j * ((1 - p) * testAtom n p k j)) := by
  have hn : 0 ≤ n := le_trans (Nat.cast_nonneg _) hj
  have h1 : (n - j) * p ≤ n := by nlinarith [mul_nonneg (Nat.cast_nonneg j) hp]
  have hs := Real.sq_sqrt hn
  unfold testAtom
  push_cast
  rcases lt_trichotomy j k with h|rfl|h
  · rw [ite_eq_right h.ne, ite_eq_right (by omega : ¬ k < j + 1), ite_eq_right h.not_gt]
    nlinarith [sq_nonneg ((j : ℝ) - n * p)]
  · rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _)]
    have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (show 0 ≤ 1 - 2 * p by linarith)) (Real.sqrt_nonneg n)
    nlinarith [sq_nonneg ((j : ℝ) - n * p - √n)]
  · rw [ite_eq_right h.ne', ite_eq_left (by omega : k < j + 1), ite_eq_left h]
    nlinarith [sq_nonneg ((j : ℝ) - n * p - √n)]

theorem atom_bound [Nonempty ι] (P : β → Prop) (k : ℕ)
    (hp : 0 < prob P) (hp' : prob P ≤ 1 / 2) :
    prob (fun x : ι → β => hits P x = k) ≤ 2 / (prob P * √(Fintype.card ι : ℝ)) := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have h := sum_le_sum (s := (univ : Finset (ι → β))) (fun x _ =>
    atom_point (n := n) k (hits P x) (by
      unfold n hits; exact_mod_cast (card_filter_le _ _).trans (card_univ (α := ι)).le)
      hp.le hp')
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, binomial_balance P (testAtom n (prob P) k),
    sub_self, add_zero, sum_const, card_univ, nsmul_eq_mul] at h
  unfold prob avg
  change _ ≤ 2 / (prob P * √n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ hn
  convert h using 1 <;> ring_nf

end
end SortTime
