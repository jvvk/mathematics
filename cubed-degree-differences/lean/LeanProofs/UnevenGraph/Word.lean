import LeanProofs.UnevenGraph.Matrix
import LeanProofs.UnevenGraph.Bound

/-! # The bound for a zero-one matrix, both orientations -/

namespace UnevenGraph
open Finset

variable {α : Type*} {I Z : Finset α} {M : α → α → ℝ}

/-- The bound in the orientation `b B ≤ a A`. -/
lemma score_oriented (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (ha : 1 ≤ #Z) (hb : 1 ≤ #I) (h3 : 3 ≤ #Z+#I)
    (Y : ℕ) (hY : (Y:ℝ) = ∑ j ∈ Z, colZ I M j)
    (ho : #I*wB (#Z:ℝ) #I Y ≤ #Z*wA (#Z:ℝ) #I Y) :
    score I Z (rowS Z M) (colZ I M) < 2*g (((#Z+#I+1:ℕ)):ℝ) (((#Z+#I+2)/5:ℕ):ℝ) ∨
      (Y = 0 ∧ #I = (#Z+#I+2)/5) := by
  have t := total (I := I) (Z := Z) (M := M)
  have hX0 : 0 ≤ ∑ i ∈ I, rowS Z M i := sum_nonneg fun i _ => rowS_nonneg hM i
  have hYab : Y ≤ #Z*#I := by
    have : (Y:ℝ) ≤ #Z*#I := by rw [hY]; linarith
    exact_mod_cast this
  have hX : ∑ i ∈ I, rowS Z M i = #Z*#I - Y := by rw [hY]; linarith
  have s := score_le I Z (x := rowS Z M) (y := colZ I M) (fun i _ => rowS_nonneg hM i)
    (fun j _ => colZ_nonneg hM j) (fun i _ => rowS_le hM i) (fun j _ => colZ_le hM j)
  have c := coupled (I := I) (Z := Z) hM ha
  have d := correction (I := I) (Z := Z) hM
  rcases good ha hb h3 hYab ho with G | G
  · left
    rw [hX, ← hY] at s c d
    have hBpos : 0 ≤ wB (#Z:ℝ) #I Y := by
      have : (Y:ℝ) ≤ #Z*#I := by exact_mod_cast hYab
      unfold wB
      nlinarith [(by positivity : (0:ℝ) ≤ #I^2+#I)]
    have ha0 : (0:ℝ) < #Z := by exact_mod_cast ha
    have c' := mul_le_mul_of_nonneg_left c hBpos
    have d' := mul_le_mul_of_nonneg_left d (sub_nonneg.2 ho)
    have s' := mul_le_mul_of_nonneg_left s ha0.le
    have : #Z*score I Z (rowS Z M) (colZ I M)
        < #Z*(2*g (((#Z+#I+1:ℕ)):ℝ) (((#Z+#I+2)/5:ℕ):ℝ)) := by
      generalize g (((#Z+#I+1:ℕ)):ℝ) (((#Z+#I+2)/5:ℕ):ℝ) = T at G ⊢
      generalize max 0 ((Y:ℝ)*(#Z-Y)) = D at G d d'
      generalize ∑ i ∈ I, rowS Z M i^2 = X2 at s c d c' d' s'
      generalize ∑ j ∈ Z, colZ I M j^2 = Y2 at s c d c' d' s'
      generalize score I Z (rowS Z M) (colZ I M) = J at s s' ⊢
      simp only [bd, wA, wB] at G c' d'
      linarith
    exact lt_of_mul_lt_mul_left this ha0.le
  · exact Or.inr G

lemma colZ_nat (hM : ∀ i j, M i j = 0 ∨ M i j = 1) : ∃ Y : ℕ, (Y:ℝ) = ∑ j ∈ Z, colZ I M j := by
  refine ⟨∑ j ∈ Z, ∑ i ∈ I, (if M i j = 0 then 1 else 0), ?_⟩
  push_cast
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rcases hM i j with h | h <;> simp [h]

/-- The bound for every zero-one matrix. If it is attained, the matrix is constant and one side has
`k = ⌊(n+1)/5⌋` elements. -/
theorem score_bound (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (ha : 1 ≤ #Z) (hb : 1 ≤ #I) (h3 : 3 ≤ #Z+#I) :
    score I Z (rowS Z M) (colZ I M) < 2*g (((#Z+#I+1:ℕ)):ℝ) (((#Z+#I+2)/5:ℕ):ℝ) ∨
      ((∀ j ∈ Z, colZ I M j = 0) ∧ #I = (#Z+#I+2)/5) ∨
      ((∀ i ∈ I, rowS Z M i = 0) ∧ #Z = (#Z+#I+2)/5) := by
  obtain ⟨Y, hY⟩ := colZ_nat (I := I) (Z := Z) hM
  have hM' : ∀ j i, (fun j i => 1 - M i j) j i = 0 ∨ (fun j i => 1 - M i j) j i = 1 := by
    intro j i; rcases hM i j with h | h <;> simp [h]
  obtain ⟨X, hX⟩ := colZ_nat (I := Z) (Z := I) hM'
  have hX' : (X:ℝ) = ∑ i ∈ I, rowS Z M i := by
    rw [hX]; exact sum_congr rfl fun i _ => colZ_swap i
  have t := total (I := I) (Z := Z) (M := M)
  rcases le_total (#I*wB (#Z:ℝ) #I Y) (#Z*wA (#Z:ℝ) #I Y) with ho | ho
  · rcases score_oriented hM ha hb h3 Y hY ho with G | ⟨G, G'⟩
    · exact Or.inl G
    · refine Or.inr (Or.inl ⟨?_, G'⟩)
      rw [G, Nat.cast_zero] at hY
      exact (sum_eq_zero_iff_of_nonneg fun j _ => colZ_nonneg hM j).1 hY.symm
  · have ho' : #Z*wB (#I:ℝ) #Z X ≤ #I*wA (#I:ℝ) #Z X := by
      have : (X:ℝ) = #Z*#I - Y := by rw [hX', hY]; linarith
      rw [this]
      unfold wA wB at ho ⊢
      linarith
    have := score_oriented (I := Z) (Z := I) hM' hb ha (by omega) X hX ho'
    have e1 : score Z I (rowS I fun j i => 1 - M i j) (colZ Z fun j i => 1 - M i j)
        = score I Z (rowS Z M) (colZ I M) := by
      have : (colZ Z fun j i => 1 - M i j) = rowS Z M := funext colZ_swap
      rw [this]; exact score_swap _ _
    rw [e1, Nat.add_comm #I #Z] at this
    rcases this with G | ⟨G, G'⟩
    · exact Or.inl G
    · refine Or.inr (Or.inr ⟨?_, G'⟩)
      rw [G, Nat.cast_zero] at hX'
      exact (sum_eq_zero_iff_of_nonneg fun i _ => rowS_nonneg hM i).1 hX'.symm

end UnevenGraph
