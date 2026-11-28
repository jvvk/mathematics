/-
Staircase unimodality, product-law identity (Codex route 13, Sec. 3; used by T7 and T8).
A path of m = 2n steps is a word U : Fin m → Bool (true = up step, X = +1; false = down, X = -1),
S_i = X_0 + ... + X_i.  Facts:
 (1) ∑_i S_i = ∑_k (m - k) X_k;
 (2) if U has exactly n up steps (m = 2n) and J := (∑ S_i - n)/2, then J = n^2 - ∑_k (k+1) [U_k];
 (3) with p_k = 1/(1 + e^{s(k+1-h)}), h = n + 1/2, the product weight ∏_k (U_k ? p_k : 1 - p_k) equals
     Z_s · exp(s (J + n/2)) on {#up = n}, Z_s = ∏_k (1 - p_k) independent of U.
Hence D_j := ∑_{U ∈ A, #up = n, J(U) = j} weight(U) = Z_s e^{s(j + n/2)} #{U ∈ A : #up = n, J = j} for any A,
so D_{j+1} / D_j = e^s · #_{j+1} / #_j.
-/
import Mathlib

namespace Staircase.ProductLaw

open Finset

variable {m : ℕ}

def X (U : Fin m → Bool) (k : Fin m) : ℤ := if U k then 1 else -1

def S (U : Fin m → Bool) (i : Fin m) : ℤ := ∑ k ∈ univ.filter (fun k : Fin m => k ≤ i), X U k

/-- (1) `∑_i S_i = ∑_k (m - k) X_k`. -/
theorem sum_S (U : Fin m → Bool) : ∑ i, S U i = ∑ k : Fin m, ((m : ℤ) - k) * X U k := by
  unfold S
  rw [Finset.sum_comm' (t' := univ) (s' := fun k => univ.filter (fun i : Fin m => k ≤ i))]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have : (univ.filter (fun i : Fin m => k ≤ i)).card = m - k := by
      rw [show univ.filter (fun i : Fin m => k ≤ i) = Finset.Ici k by ext; simp]
      simp
    rw [this]; push_cast [Nat.cast_sub k.isLt.le]; ring
  · intro i k; simp

/-- Number of up steps. -/
def ups (U : Fin m → Bool) : ℕ := (univ.filter (fun k => U k = true)).card

/-- `W = ∑_k (k+1) [U_k]`. -/
def W (U : Fin m → Bool) : ℤ := ∑ k : Fin m, if U k then ((k : ℤ) + 1) else 0

lemma gauss (N : ℕ) : 2 * ∑ k ∈ range N, (k : ℤ) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma X_eq (U : Fin m → Bool) (k : Fin m) : X U k = 2 * (if U k then 1 else 0) - 1 := by
  unfold X; split_ifs <;> ring

/-- (2) On `m = 2n` with `n` up steps: `∑ S_i - n = 2 (n^2 - W)`, i.e. `J = n^2 - W`. -/
theorem area_eq (n : ℕ) (U : Fin (2 * n) → Bool) (hU : ups U = n) :
    ∑ i, S U i - n = 2 * ((n : ℤ) ^ 2 - W U) := by
  rw [sum_S]
  have hsum : ∑ k : Fin (2 * n), (if U k then (1 : ℤ) else 0) = n := by
    have h1 : ∑ k : Fin (2 * n), (if U k then (1 : ℤ) else 0) = (ups U : ℤ) := by
      rw [ups, Finset.card_filter]; push_cast; rfl
    rw [h1, hU]
  have e1 : ∑ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) * X U k =
      2 * ∑ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) * (if U k then 1 else 0) -
        ∑ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun k _ => ?_; rw [X_eq]; ring
  have e2 : ∑ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) * (if U k then 1 else 0) =
      (2 * n + 1) * n - W U := by
    unfold W
    have : ∀ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) * (if U k then 1 else 0) =
        (2 * n + 1) * (if U k then 1 else 0) - (if U k then ((k : ℤ) + 1) else 0) := by
      intro k; split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, hsum]
  have e3 : ∑ k : Fin (2 * n), (((2 * n : ℕ) : ℤ) - k) = n * (2 * n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (((2 * n : ℕ) : ℤ) - k)) (2 * n), sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul]
    have g := gauss (2 * n)
    push_cast at g ⊢
    linarith
  rw [e1, e2, e3]; push_cast; ring

/-- Tilted coin probabilities `p_k = 1/(1 + e^{s(k+1-h)})`, `h = n + 1/2`. -/
noncomputable def p (n : ℕ) (s : ℝ) (k : Fin (2 * n)) : ℝ :=
  1 / (1 + Real.exp (s * ((k : ℝ) + 1 - (n + 1 / 2))))

noncomputable def weight (n : ℕ) (s : ℝ) (U : Fin (2 * n) → Bool) : ℝ :=
  ∏ k, if U k then p n s k else 1 - p n s k

noncomputable def Zs (n : ℕ) (s : ℝ) : ℝ := ∏ k, (1 - p n s k)

lemma one_sub_p (n : ℕ) (s : ℝ) (k : Fin (2 * n)) :
    1 - p n s k = Real.exp (s * ((k : ℝ) + 1 - (n + 1 / 2))) * p n s k := by
  unfold p
  have h : 0 < 1 + Real.exp (s * ((k : ℝ) + 1 - (n + 1 / 2))) := by positivity
  field_simp; ring

/-- (3) **Product-law identity.** On `#up = n`, `weight = Z_s · exp(s (J + n/2))`, with `J = n^2 - W`. -/
theorem weight_eq (n : ℕ) (s : ℝ) (U : Fin (2 * n) → Bool) (hU : ups U = n) :
    weight n s U = Zs n s * Real.exp (s * (((n : ℝ) ^ 2 - (W U : ℝ)) + n / 2)) := by
  -- each factor: U_k ? p_k : 1 - p_k = (1 - p_k) * (U_k ? e^{-s(k+1-h)} : 1)
  have hfac : ∀ k : Fin (2 * n), (if U k then p n s k else 1 - p n s k) =
      (1 - p n s k) * Real.exp (s * (if U k then ((n : ℝ) + 1 / 2 - ((k : ℝ) + 1)) else 0)) := by
    intro k
    split_ifs
    · rw [one_sub_p, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      have : s * ((k : ℝ) + 1 - (n + 1 / 2)) + s * ((n : ℝ) + 1 / 2 - ((k : ℝ) + 1)) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    · simp
  unfold weight Zs
  rw [prod_congr rfl fun k _ => hfac k, prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  congr 3
  -- ∑_k [U_k] (h - (k+1)) = h n - W = n^2 - W + n/2
  have hsum : ∑ k : Fin (2 * n), (if U k then (1 : ℝ) else 0) = n := by
    have h1 : ∑ k : Fin (2 * n), (if U k then (1 : ℝ) else 0) = (ups U : ℝ) := by
      rw [ups, Finset.card_filter]; push_cast; rfl
    rw [h1, hU]
  have : ∀ k : Fin (2 * n), (if U k then ((n : ℝ) + 1 / 2 - ((k : ℝ) + 1)) else 0) =
      ((n : ℝ) + 1 / 2) * (if U k then 1 else 0) - (if U k then ((k : ℝ) + 1) else 0) := by
    intro k; split_ifs <;> ring
  rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, hsum]
  unfold W; push_cast
  have : ∑ k : Fin (2 * n), (if U k then ((k : ℝ) + 1) else 0) =
      ∑ k : Fin (2 * n), ((if U k then ((k : ℤ) + 1) else 0 : ℤ) : ℝ) := by
    refine sum_congr rfl fun k _ => ?_; split_ifs <;> simp
  rw [this]; push_cast; ring

/-- **Ratio identity.** For any set `A` of `n`-up words whose areas are `j` and `j + 1`
(sets `A j`, `A (j+1)` of words with `n^2 - W = j`, resp. `j + 1`), the weighted masses satisfy
`D_{j+1} · #A_j = e^s · D_j · #A_{j+1}`. -/
theorem ratio (n : ℕ) (s : ℝ) (A₀ A₁ : Finset (Fin (2 * n) → Bool)) (j : ℤ)
    (h₀ : ∀ U ∈ A₀, ups U = n ∧ (n : ℤ) ^ 2 - W U = j)
    (h₁ : ∀ U ∈ A₁, ups U = n ∧ (n : ℤ) ^ 2 - W U = j + 1) :
    (∑ U ∈ A₁, weight n s U) * A₀.card = Real.exp s * (∑ U ∈ A₀, weight n s U) * A₁.card := by
  have e₀ : ∑ U ∈ A₀, weight n s U = A₀.card * (Zs n s * Real.exp (s * ((j : ℝ) + n / 2))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun U hU => ?_
    rw [weight_eq n s U (h₀ U hU).1]
    have := (h₀ U hU).2
    have hj : ((n : ℝ) ^ 2 - (W U : ℝ)) = (j : ℝ) := by exact_mod_cast this
    rw [hj]
  have e₁ : ∑ U ∈ A₁, weight n s U = A₁.card * (Zs n s * Real.exp (s * ((j : ℝ) + 1 + n / 2))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun U hU => ?_
    rw [weight_eq n s U (h₁ U hU).1]
    have := (h₁ U hU).2
    have hj : ((n : ℝ) ^ 2 - (W U : ℝ)) = (j : ℝ) + 1 := by exact_mod_cast this
    rw [hj]
  rw [e₀, e₁]
  have : Real.exp (s * ((j : ℝ) + 1 + n / 2)) = Real.exp s * Real.exp (s * ((j : ℝ) + n / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

end Staircase.ProductLaw
