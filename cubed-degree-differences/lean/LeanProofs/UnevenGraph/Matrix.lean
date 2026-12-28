import Mathlib

/-! # The matrix bound

A threshold word gives a zero-one matrix `M` with rows `I` (the ones) and columns `Z` (the zeros). Relative to the first
vertex the degrees are `0`, the row sums `x i`, and minus the column counts of zeros `y j`. -/

namespace UnevenGraph
open Finset

variable {α : Type*} (I Z : Finset α) (M : α → α → ℝ)

/-- Row sum. -/
def rowS (i : α) : ℝ := ∑ j ∈ Z, M i j
/-- Number of zeros in a column. -/
def colZ (j : α) : ℝ := ∑ i ∈ I, (1 - M i j)

/-- The score of the degree list `0, x_i, -y_j`. -/
def score (x y : α → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ i' ∈ I, |x i - x i'|^3 + ∑ j ∈ Z, ∑ j' ∈ Z, |y j - y j'|^3
    + 2*∑ i ∈ I, ∑ j ∈ Z, (x i + y j)^3 + 2*∑ i ∈ I, (x i)^3 + 2*∑ j ∈ Z, (y j)^3

lemma cube_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : |p-q|^3 ≤ p^3 - p^2*q - p*q^2 + q^3 := by
  have h : |p-q| ≤ p+q := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h2 : |p-q|^3 = (p-q)^2*|p-q| := by rw [pow_succ, sq_abs]
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (p-q))]

lemma group_le {x : α → ℝ} (hx : ∀ i ∈ I, 0 ≤ x i) :
    ∑ i ∈ I, ∑ i' ∈ I, |x i - x i'|^3 ≤ 2*(#I*∑ i ∈ I, x i^3 - (∑ i ∈ I, x i)*∑ i ∈ I, x i^2) := by
  calc _ ≤ ∑ i ∈ I, ∑ i' ∈ I, (x i^3 - x i^2*x i' - x i*x i'^2 + x i'^3) :=
        sum_le_sum fun i hi => sum_le_sum fun i' hi' => cube_le (hx i hi) (hx i' hi')
    _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
        ring

lemma cross_eq (x y : α → ℝ) :
    ∑ i ∈ I, ∑ j ∈ Z, (x i + y j)^3 = #Z*∑ i ∈ I, x i^3 + 3*(∑ i ∈ I, x i^2)*(∑ j ∈ Z, y j)
      + 3*(∑ i ∈ I, x i)*(∑ j ∈ Z, y j^2) + #I*∑ j ∈ Z, y j^3 := by
  have : ∀ i j, (x i + y j)^3 = x i^3 + 3*(x i^2*y j) + 3*(x i*y j^2) + y j^3 := fun i j => by ring
  simp only [this, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

/-- The moment bound: `J ≤ A X₂ + B Y₂`. -/
lemma score_le {x y : α → ℝ} (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ j ∈ Z, 0 ≤ y j)
    (hxa : ∀ i ∈ I, x i ≤ #Z) (hyb : ∀ j ∈ Z, y j ≤ #I) :
    score I Z x y ≤ 2*(((#Z+#I+1)*#Z+3*(∑ j ∈ Z, y j)-∑ i ∈ I, x i)*(∑ i ∈ I, x i^2)
      + ((#Z+#I+1)*#I+3*(∑ i ∈ I, x i)-∑ j ∈ Z, y j)*(∑ j ∈ Z, y j^2)) := by
  have h1 := group_le I hx
  have h2 := group_le Z hy
  have h3 := cross_eq I Z x y
  have h4 : ∑ i ∈ I, x i^3 ≤ #Z*∑ i ∈ I, x i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by nlinarith [mul_le_mul_of_nonneg_right (hxa i hi) (sq_nonneg (x i))]
  have h5 : ∑ j ∈ Z, y j^3 ≤ #I*∑ j ∈ Z, y j^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by nlinarith [mul_le_mul_of_nonneg_right (hyb i hi) (sq_nonneg (y i))]
  have hn : (0:ℝ) ≤ #Z+#I+1 := by positivity
  unfold score
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hn, mul_le_mul_of_nonneg_left h5 hn]

variable {I Z M}

lemma rowS_nonneg (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (i : α) : 0 ≤ rowS Z M i :=
  sum_nonneg fun j _ => by rcases hM i j with h | h <;> simp [h]

lemma rowS_le (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (i : α) : rowS Z M i ≤ #Z := by
  calc _ ≤ ∑ _j ∈ Z, (1:ℝ) := sum_le_sum fun j _ => by rcases hM i j with h | h <;> simp [h]
    _ = _ := by simp

lemma colZ_nonneg (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (j : α) : 0 ≤ colZ I M j :=
  sum_nonneg fun i _ => by rcases hM i j with h | h <;> simp [h]

lemma colZ_le (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (j : α) : colZ I M j ≤ #I := by
  calc _ ≤ ∑ _i ∈ I, (1:ℝ) := sum_le_sum fun i _ => by rcases hM i j with h | h <;> simp [h]
    _ = _ := by simp

lemma total : ∑ i ∈ I, rowS Z M i + ∑ j ∈ Z, colZ I M j = #Z*#I := by
  unfold rowS colZ
  rw [sum_comm, ← sum_add_distrib]
  simp

/-- The second moments are coupled (inequality (1) of the paper), multiplied by `a`. -/
lemma coupled (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (ha : 0 < #Z) :
    #Z*∑ j ∈ Z, colZ I M j^2 ≤ (∑ j ∈ Z, colZ I M j)^2
      + #I*(#Z*∑ i ∈ I, rowS Z M i - ∑ i ∈ I, rowS Z M i^2) := by
  set Y := ∑ j ∈ Z, colZ I M j with hY
  set X := ∑ i ∈ I, rowS Z M i with hX
  have ha' : (0:ℝ) < #Z := by exact_mod_cast ha
  have hXY : X + Y = #Z*#I := total
  have e : ∀ j, #Z*colZ I M j - Y = -∑ i ∈ I, (#Z*M i j - rowS Z M i) := by
    intro j
    simp only [colZ, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [← hX]; linarith
  have c : ∀ j ∈ Z, (#Z*colZ I M j - Y)^2 ≤ #I*∑ i ∈ I, (#Z*M i j - rowS Z M i)^2 := by
    intro j _
    rw [e, neg_sq]
    exact sq_sum_le_card_mul_sum_sq
  have s := sum_le_sum c
  have l : ∑ j ∈ Z, (#Z*colZ I M j - Y)^2 = #Z^2*∑ j ∈ Z, colZ I M j^2 - #Z*Y^2 := by
    have : ∀ j, (#Z*colZ I M j - Y)^2 = #Z^2*colZ I M j^2 - 2*#Z*Y*colZ I M j + Y^2 := fun j => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hY]
    ring
  have r : ∑ j ∈ Z, #I*∑ i ∈ I, (#Z*M i j - rowS Z M i)^2
      = #I*(#Z^2*X - #Z*∑ i ∈ I, rowS Z M i^2) := by
    rw [← mul_sum, sum_comm]
    congr 1
    have : ∀ i ∈ I, ∑ j ∈ Z, (#Z*M i j - rowS Z M i)^2 = #Z^2*rowS Z M i - #Z*rowS Z M i^2 := by
      intro i _
      have h : ∀ j, (#Z*M i j - rowS Z M i)^2 = #Z^2*M i j - 2*#Z*rowS Z M i*M i j + rowS Z M i^2 := by
        intro j
        rcases hM i j with h | h <;> rw [h] <;> ring
      simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rw [show ∑ j ∈ Z, M i j = rowS Z M i from rfl]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [l, r] at s
  have : #Z*(#Z*∑ j ∈ Z, colZ I M j^2) ≤ #Z*(Y^2 + #I*(#Z*X - ∑ i ∈ I, rowS Z M i^2)) := by nlinarith
  exact le_of_mul_le_mul_left this ha'

/-- The correction term: `a X - X₂ ≥ Y (a - Y)`, and it is never negative. -/
lemma correction (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    max 0 ((∑ j ∈ Z, colZ I M j)*(#Z - ∑ j ∈ Z, colZ I M j))
      ≤ #Z*∑ i ∈ I, rowS Z M i - ∑ i ∈ I, rowS Z M i^2 := by
  set Y := ∑ j ∈ Z, colZ I M j with hY
  have hXY : ∑ i ∈ I, rowS Z M i + Y = #Z*#I := total
  have hz : ∑ i ∈ I, (#Z - rowS Z M i) = Y := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith
  have h0 : ∀ i ∈ I, 0 ≤ #Z - rowS Z M i := fun i _ => sub_nonneg.2 (rowS_le hM i)
  refine max_le ?_ ?_
  · rw [mul_sum, ← sum_sub_distrib]
    exact sum_nonneg fun i hi => by nlinarith [mul_nonneg (rowS_nonneg (Z := Z) hM i) (h0 i hi)]
  · have h1 : ∑ i ∈ I, (#Z - rowS Z M i)^2 ≤ Y*Y := by
      calc _ ≤ ∑ i ∈ I, Y*(#Z - rowS Z M i) := sum_le_sum fun i hi => by
            have : #Z - rowS Z M i ≤ Y := hz ▸ single_le_sum h0 hi
            nlinarith [h0 i hi]
        _ = _ := by rw [← mul_sum, hz]
    have h2 : ∑ i ∈ I, (#Z - rowS Z M i)^2
        = #Z*Y - (#Z*∑ i ∈ I, rowS Z M i - ∑ i ∈ I, rowS Z M i^2) := by
      rw [← hz, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith

/-- Turning the matrix over (the complementary graph) does not change the score. -/
lemma score_swap (x y : α → ℝ) : score Z I y x = score I Z x y := by
  unfold score
  have : ∑ i ∈ Z, ∑ j ∈ I, (y i + x j)^3 = ∑ i ∈ I, ∑ j ∈ Z, (x i + y j)^3 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]; ring

lemma rowS_swap (j : α) : rowS I (fun j i => 1 - M i j) j = colZ I M j := rfl
lemma colZ_swap (i : α) : colZ Z (fun j i => 1 - M i j) i = rowS Z M i := by simp [colZ, rowS]

end UnevenGraph
