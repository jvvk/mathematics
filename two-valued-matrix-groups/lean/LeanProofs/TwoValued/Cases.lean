import LeanProofs.TwoValued.Cube
import LeanProofs.TwoValued.ColTwo

/-!
# Sizes six and eight with scale `1` and shift `2`
-/

open Matrix

namespace TwoValued

open IsTwoValued (cols rows)

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- Rank is subadditive. -/
theorem rank_add_le' (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The product rule for scale `1`, shift `2`, size `2q`. -/
def Mul2 (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (q : ℕ) : Prop :=
  ∀ g g' i j, (q : ℤ) * ∑ m, bits b (φ g) i m * bits b (φ g') m j
    = q * bits b (φ (g * g')) i j + (R φ b g i + C φ b g' j - 3)

theorem mul2_transpose {q : ℕ} (hm : Mul2 φ b q) : Mul2 (fun g ↦ (φ g⁻¹)ᵀ) b q := by
  intro g g' i j
  have := hm g'⁻¹ g⁻¹ j i
  rw [← _root_.mul_inv_rev] at this
  simp only [R, C, bits_transpose, Matrix.transpose_apply] at this ⊢
  rw [Finset.sum_congr rfl fun m _ ↦ mul_comm (bits b (φ g⁻¹) m i) (bits b (φ g'⁻¹) j m), this]; ring

theorem R_transpose (g : G) (i : Fin n) : R (fun g ↦ (φ g⁻¹)ᵀ) b g i = C φ b g⁻¹ i := rfl
theorem C_transpose (g : G) (i : Fin n) : C (fun g ↦ (φ g⁻¹)ᵀ) b g i = R φ b g⁻¹ i := rfl

theorem dvd2 {q : ℕ} (hm : Mul2 φ b q) (g g' : G) (i j : Fin n) : (q : ℤ) ∣ R φ b g i + C φ b g' j - 3 :=
  ⟨∑ m, bits b (φ g) i m * bits b (φ g') m j - bits b (φ (g * g')) i j, by linear_combination -hm g g' i j⟩

/-- Summing the product rule for the identity along a row. -/
theorem sum_row {q : ℕ} (hm : Mul2 φ b q) (i : Fin n) :
    (q : ℤ) * ∑ m, bits b (φ 1) i m * R φ b 1 m = q * R φ b 1 i + (n * R φ b 1 i + ∑ j, C φ b 1 j - 3 * n) := by
  have e1 : ∑ j, (q : ℤ) * ∑ m, bits b (φ 1) i m * bits b (φ 1) m j
      = q * ∑ m, bits b (φ 1) i m * R φ b 1 m := by
    rw [← Finset.mul_sum, Finset.sum_comm]; simp only [← Finset.mul_sum]; rfl
  rw [← e1, Finset.sum_congr rfl fun j _ ↦ hm 1 1 i j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, one_mul]
  simp [R]; ring

theorem sum_col {q : ℕ} (hm : Mul2 φ b q) (j : Fin n) :
    (q : ℤ) * ∑ m, C φ b 1 m * bits b (φ 1) m j = q * C φ b 1 j + (∑ i, R φ b 1 i + n * C φ b 1 j - 3 * n) := by
  have e1 : ∑ i, (q : ℤ) * ∑ m, bits b (φ 1) i m * bits b (φ 1) m j
      = q * ∑ m, C φ b 1 m * bits b (φ 1) m j := by
    rw [← Finset.mul_sum, Finset.sum_comm]; simp only [← Finset.sum_mul]; rfl
  rw [← e1, Finset.sum_congr rfl fun i _ ↦ hm 1 1 i j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, one_mul]
  simp [C]; ring

theorem sum_entries (h : IsTwoValued φ a b) (g : G) (j : Fin n) :
    ∑ i, φ g i j = C φ b g j * (b - a) + n * a := by
  have : ∀ i, φ g i j = bits b (φ g) i j * (b - a) + a := by
    intro i
    by_cases e : φ g i j = b
    · rw [bits_eq_one.2 e, e]; push_cast; ring
    · rw [(bits_bin b (φ g) i j).resolve_right (fun e' ↦ e (bits_eq_one.1 e')), (h.val g i j).resolve_right e]
      push_cast; ring
  rw [Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [C]

omit [Group G] in
theorem row_zero {g : G} {i : Fin n} (h : R φ b g i = 0) (j : Fin n) : bits b (φ g) i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ bits_nonneg _ _ _ _).1 h j (Finset.mem_univ _)

omit [Group G] in
theorem row_full {g : G} {i : Fin n} (h : R φ b g i = n) (j : Fin n) : bits b (φ g) i j = 1 := by
  have h1 : ∑ m, (1 - bits b (φ g) i m) = 0 := by
    rw [Finset.sum_sub_distrib]; simp only [R] at h; rw [h]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by have := bits_le b (φ g) i m; omega).1 h1 j
    (Finset.mem_univ _)
  omega

omit [Group G] in
theorem col_zero {g : G} {j : Fin n} (h : C φ b g j = 0) (i : Fin n) : bits b (φ g) i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ bits_nonneg _ _ _ _).1 h i (Finset.mem_univ _)

omit [Group G] in
theorem col_full {g : G} {j : Fin n} (h : C φ b g j = n) (i : Fin n) : bits b (φ g) i j = 1 := by
  have h1 : ∑ m, (1 - bits b (φ g) m j) = 0 := by
    rw [Finset.sum_sub_distrib]; simp only [C] at h; rw [h]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by have := bits_le b (φ g) m j; omega).1 h1 i
    (Finset.mem_univ _)
  omega

/-- Constant column sums one: the columns lie in an affine space of dimension `rank - 1`. -/
theorem coords_of_sum_one (h : IsTwoValued φ a b) (hs : ∀ g j, ∑ i, φ g i j = 1) (hn : 0 < n)
    (hr : (φ 1).rank = 3 + 1) :
    ∃ (s : Fin 3 → Fin n) (c0 : Fin n → ℝ) (c : Fin n → Fin 3 → ℝ),
      ∀ y ∈ cols φ, ∀ i, y i = c0 i + ∑ k, c i k * y (s k) := by
  obtain ⟨s, c0, c, hc⟩ := exists_coords_extra (φ 1) hr (fun _ ↦ 1)
    (fun e ↦ one_ne_zero (congrFun e ⟨0, hn⟩)) (by
      have : (fun _ ↦ 1 : Fin n → ℝ) = ∑ i, (φ 1).row i := by
        funext j; rw [Finset.sum_apply]; exact (hs 1 j).symm
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨s, c0, c, fun y hy i ↦ ?_⟩
  rw [hc y (h.fix_col hy) i]
  obtain ⟨g, j, rfl⟩ := hy
  have : (fun _ ↦ 1 : Fin n → ℝ) ⬝ᵥ (φ g).col j = 1 := by
    simp only [dotProduct, one_mul]; exact hs g j
  rw [this, mul_one]

section six

variable {φ : G → Matrix (Fin 6) (Fin 6) ℝ}

/-- Size six, all counts three. -/
theorem six_three (h : IsTwoValued φ a b) (hav : a = -1 / 3) (hbv : b = 2 / 3) (hm : Mul2 φ b 3)
    (hr : (φ 1).rank = 4) (hR : ∀ i, R φ b 1 i = 3) (hC : ∀ j, C φ b 1 j = 3) : EmbedsInSym G 6 := by
  have hC3 : ∀ g j, (3 : ℤ) ∣ C φ b g j := by
    intro g j; have := dvd2 hm 1 g j j; rw [hR] at this; push_cast at this; simpa using this
  have hCg : ∀ g j, C φ b g j = 3 := by
    intro g j
    have hdv := hC3 g j
    have c0 := C_nonneg (φ := φ) (b := b) g j
    have c1 := C_le (φ := φ) (b := b) g j
    have hprod := fun i ↦ hm g⁻¹ g i j
    simp only [inv_mul_cancel] at hprod
    push_cast at c1 hprod
    by_contra hne
    have hcase : C φ b g j = 0 ∨ C φ b g j = 6 := by omega
    rcases hcase with h0 | h6
    · -- a column without high entries: three rows of the inverse vanish and its rank is at most two
      have hz : ∀ i, bits b (φ 1) i j = 1 → R φ b g⁻¹ i = 0 := by
        intro i hi
        have := hprod i
        rw [hi, h0] at this
        simp only [col_zero h0, mul_zero, Finset.sum_const_zero] at this
        omega
      have key : ∀ m, ∃ e : ℤ, ∀ i, bits b (φ g⁻¹) i m = (1 - bits b (φ 1) i j) * e := by
        intro m
        obtain ⟨z, hzm⟩ := hC3 g⁻¹ m
        have hle : ∀ i, bits b (φ g⁻¹) i m ≤ 1 - bits b (φ 1) i j := by
          intro i
          rcases bits_bin b (φ 1) i j with e | e
          · rw [e]; have := bits_le b (φ g⁻¹) i m; omega
          · rw [e, row_zero (hz i e)]; omega
        have hsum : ∑ i, (1 - bits b (φ 1) i j) = 3 := by
          rw [Finset.sum_sub_distrib]
          have : ∑ i, bits b (φ 1) i j = 3 := hC j
          rw [this]; simp
        by_cases hz0 : C φ b g⁻¹ m = 0
        · exact ⟨0, fun i ↦ by rw [col_zero hz0, mul_zero]⟩
        · refine ⟨1, fun i ↦ ?_⟩
          have c2 := C_nonneg (φ := φ) (b := b) g⁻¹ m
          have hd : ∑ i, (1 - bits b (φ 1) i j - bits b (φ g⁻¹) i m) = 3 - C φ b g⁻¹ m := by
            rw [Finset.sum_sub_distrib, hsum]; rfl
          have hd0 : ∑ i, (1 - bits b (φ 1) i j - bits b (φ g⁻¹) i m) = 0 := by
            refine le_antisymm (by rw [hd]; omega) (Finset.sum_nonneg fun i _ ↦ by have := hle i; omega)
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by have := hle i; omega).1 hd0 i (Finset.mem_univ _)
          omega
      choose e he using key
      have hform : φ g⁻¹ = vecMulVec (fun _ ↦ 1) (fun _ ↦ a)
          + vecMulVec (fun i ↦ (1 - bits b (φ 1) i j : ℝ)) (fun m ↦ (e m : ℝ) * (b - a)) := by
        ext i m
        simp only [Matrix.add_apply, vecMulVec_apply]
        have h1 : φ g⁻¹ i m = bits b (φ g⁻¹) i m * (b - a) + a := by
          by_cases e : φ g⁻¹ i m = b
          · rw [bits_eq_one.2 e, e]; push_cast; ring
          · rw [(bits_bin b (φ g⁻¹) i m).resolve_right (fun e' ↦ e (bits_eq_one.1 e')),
              (h.val g⁻¹ i m).resolve_right e]; push_cast; ring
        rw [h1, he m i]; push_cast; ring
      have hrk : (φ g⁻¹).rank ≤ 2 := by
        rw [hform]
        exact (rank_add_le' _ _).trans (add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))
      have : (φ 1).rank ≤ (φ g⁻¹).rank := by
        rw [← inv_mul_cancel g, h.mul]; exact Matrix.rank_mul_le_left _ _
      omega
    · obtain ⟨i, hi⟩ : ∃ i, bits b (φ 1) i j = 0 := by
        by_contra hno
        push Not at hno
        have : C φ b 1 j = 6 := by
          simp only [C, fun i ↦ (bits_bin b (φ 1) i j).resolve_left (hno i)]; simp
        rw [hC] at this; omega
      have := hprod i
      simp only [col_full (φ := φ) (b := b) (n := 6) (by rw [h6]; rfl), mul_one] at this
      rw [hi, h6] at this
      change 3 * R φ b g⁻¹ i = _ at this
      omega
  have hs : ∀ g j, ∑ i, φ g i j = 1 := by
    intro g j; rw [sum_entries h, hCg, hav, hbv]; norm_num
  obtain ⟨s, c0, c, hc⟩ := coords_of_sum_one h hs (by norm_num) hr
  have hab : a ≠ b := by rw [hav, hbv]; norm_num
  by_cases h6 : (cols φ).ncard ≤ 6
  · exact h.embeds_of_cols h6
  · refine h.embeds_of_rows (h.ncard_rows_le_six hab s c0 c hc (fun i ↦ ?_) (by omega))
    by_contra hcon
    push Not at hcon
    have hall : ∀ j, bits b (φ 1) i j = bits b (φ 1) i 0 := by
      intro j
      have : φ 1 i j = φ 1 i 0 := hcon _ ⟨1, j, rfl⟩ _ ⟨1, 0, rfl⟩
      simp only [bits, this]
    have : R φ b 1 i = 6 * bits b (φ 1) i 0 := by simp only [R, hall]; simp
    rw [hR] at this; omega

/-- Size six with row counts in `{1, 4}`. -/
theorem six_one (h : IsTwoValued φ a b) (hab : a ≠ b) (hm : Mul2 φ b 3)
    (hd : ∀ i, bits b (φ 1) i i = 1) (hR : ∀ i, R φ b 1 i = 1 ∨ R φ b 1 i = 4) : EmbedsInSym G 6 := by
  classical
  have hC : ∀ j, C φ b 1 j = 2 := by
    obtain ⟨i, hi⟩ : ∃ i, R φ b 1 i = 1 := by
      by_contra hno
      push Not at hno
      have h4 : ∀ i, R φ b 1 i = 4 := fun i ↦ (hR i).resolve_left (hno i)
      have := sum_row hm 0
      rw [← sum_R_eq_sum_C] at this
      simp only [h4, ← Finset.sum_mul] at this
      have h5 : ∑ m, bits b (φ 1) 0 m = 4 := h4 0
      rw [h5] at this; simp at this
    intro j
    have hrow : ∀ m, m ≠ i → bits b (φ 1) i m = 0 := by
      intro m hmi
      refine (bits_bin _ _ i m).resolve_right fun e ↦ ?_
      have h1 : ∑ x ∈ ({m, i} : Finset (Fin 6)), bits b (φ 1) i x ≤ R φ b 1 i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bits_nonneg _ _ _ _
      rw [Finset.sum_pair hmi, hi, e, hd] at h1; omega
    have := hm 1 1 i j
    rw [Finset.sum_eq_single i (fun m _ hmi ↦ by rw [hrow m hmi, zero_mul]) (by simp), hd, hi, one_mul,
      one_mul] at this
    linarith
  obtain ⟨h0, h1, c⟩ := exists_long h hab (q := 3) (by norm_num) (by norm_num) hm hC
    (fun i ↦ by have := hR i; push_cast; omega)
  exact c.embeds (Or.inl rfl)

theorem six (h : IsTwoValued φ a b) (hav : a = -1 / 3) (hbv : b = 2 / 3) (hm : Mul2 φ b 3)
    (hr : (φ 1).rank = 4) (hd : ∀ i, bits b (φ 1) i i = 1) : EmbedsInSym G 6 := by
  have hab : a ≠ b := by rw [hav, hbv]; norm_num
  have hdv := fun i j ↦ dvd2 hm 1 1 i j
  push_cast at hdv
  have hR1 : ∀ i, 1 ≤ R φ b 1 i := fun i ↦ by
    have := Finset.single_le_sum (f := fun m ↦ bits b (φ 1) i m) (fun _ _ ↦ bits_nonneg _ _ _ _) (Finset.mem_univ i)
    rw [hd] at this; exact this
  have hC1 : ∀ i, 1 ≤ C φ b 1 i := fun i ↦ by
    have := Finset.single_le_sum (f := fun m ↦ bits b (φ 1) m i) (fun _ _ ↦ bits_nonneg _ _ _ _) (Finset.mem_univ i)
    rw [hd] at this; exact this
  have hR6 := fun i ↦ R_le (φ := φ) (b := b) 1 i
  have hC6 := fun i ↦ C_le (φ := φ) (b := b) 1 i
  push_cast at hR6 hC6
  have hmod : C φ b 1 0 % 3 = 0 ∨ C φ b 1 0 % 3 = 1 ∨ C φ b 1 0 % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have r3 : ∀ i, R φ b 1 i = 3 ∨ R φ b 1 i = 6 := fun i ↦ by
      have := hdv i 0; have := hR1 i; have := hR6 i; omega
    have c3 : ∀ j, C φ b 1 j = 3 ∨ C φ b 1 j = 6 := fun j ↦ by
      have := hdv 0 j; have := r3 0; have := hC1 j; have := hC6 j; omega
    have hR3 : ∀ i, R φ b 1 i = 3 := by
      intro i
      refine (r3 i).resolve_right fun h6 ↦ ?_
      have hC3 : ∀ j, C φ b 1 j = 3 := by
        intro j
        have := hm 1 1 i j
        simp only [row_full (φ := φ) (b := b) (n := 6) (by rw [h6]; rfl), one_mul] at this
        rw [h6] at this
        change _ * C φ b 1 j = _ at this
        push_cast at this; omega
      have hs : ∑ i, R φ b 1 i = 18 := by rw [sum_R_eq_sum_C]; simp [hC3]
      have : ∑ i, (R φ b 1 i - 3) = 0 := by rw [Finset.sum_sub_distrib, hs]; simp
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by have := r3 i; omega).1 this i (Finset.mem_univ _)
      omega
    have hC3 : ∀ j, C φ b 1 j = 3 := by
      intro j
      have hs : ∑ i, C φ b 1 i = 18 := by rw [← sum_R_eq_sum_C]; simp [hR3]
      have : ∑ i, (C φ b 1 i - 3) = 0 := by rw [Finset.sum_sub_distrib, hs]; simp
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by have := c3 i; omega).1 this j (Finset.mem_univ _)
      omega
    exact six_three h hav hbv hm hr hR3 hC3
  · -- transpose
    refine six_one h.transpose hab (mul2_transpose hm) (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [inv_one, bits_transpose, Matrix.transpose_apply]; exact hd i
    · rw [R_transpose, inv_one]
      have := hdv 0 0; have := hdv 0 i; have := hC1 i; have := hC6 i; omega
  · exact six_one h hab hm hd fun i ↦ by
      have := hdv i 0; have := hR1 i; have := hR6 i; omega

end six

section eight

variable {φ : G → Matrix (Fin 8) (Fin 8) ℝ}

/-- Size eight, row counts divisible by four. -/
theorem eight_zero (h : IsTwoValued φ a b) (hav : a = -1 / 4) (hbv : b = 3 / 4) (hm : Mul2 φ b 4)
    (hr : 4 ≤ (φ 1).rank) (htr : ∑ i, bits b (φ 1) i i = (φ 1).rank + 2)
    (hR : ∀ i, R φ b 1 i = 0 ∨ R φ b 1 i = 4 ∨ R φ b 1 i = 8) : EmbedsInSym G 8 := by
  classical
  have hC : ∀ j, C φ b 1 j = 3 := by
    obtain ⟨i, hi⟩ : ∃ i, R φ b 1 i ≠ 4 := by
      by_contra hno
      push Not at hno
      have := sum_row hm 0
      rw [← sum_R_eq_sum_C] at this
      simp only [hno, ← Finset.sum_mul] at this
      have h5 : ∑ m, bits b (φ 1) 0 m = 4 := hno 0
      rw [h5] at this; simp at this
    intro j
    have := hm 1 1 i j
    have c0 := C_nonneg (φ := φ) (b := b) 1 j
    rcases hR i with h0 | h4 | h8
    · simp only [mul_one, row_zero h0, zero_mul, Finset.sum_const_zero, mul_zero] at this
      rw [h0] at this; omega
    · exact absurd h4 hi
    · simp only [mul_one, row_full (φ := φ) (b := b) (n := 8) (by rw [h8]; rfl), one_mul] at this
      rw [h8] at this
      change _ * C φ b 1 j = _ at this
      push_cast at this; omega
  have hs : ∑ i, R φ b 1 i = 24 := by rw [sum_R_eq_sum_C]; simp [hC]
  have hz : ∑ i, (if R φ b 1 i = 0 then (1 : ℤ) else 0) = ∑ i, (if R φ b 1 i = 8 then (1 : ℤ) else 0) + 2 := by
    have : ∀ i, R φ b 1 i = 4 - 4 * (if R φ b 1 i = 0 then (1 : ℤ) else 0)
        + 4 * (if R φ b 1 i = 8 then (1 : ℤ) else 0) := by
      intro i; rcases hR i with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs; linarith
  have he : 0 ≤ ∑ i, (if R φ b 1 i = 8 then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have htle : ∑ i, bits b (φ 1) i i ≤ ∑ i, (1 - if R φ b 1 i = 0 then (1 : ℤ) else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h0 : R φ b 1 i = 0
    · rw [ite_eq_left h0, row_zero h0]; norm_num
    · rw [ite_eq_right h0]; have := bits_le b (φ 1) i i; omega
  rw [Finset.sum_sub_distrib, htr] at htle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htle
  have hr4 : (φ 1).rank = 3 + 1 := by push_cast at htle; omega
  obtain ⟨i, hi⟩ : ∃ i, R φ b 1 i = 0 := by
    by_contra hno
    push Not at hno
    simp only [hno, ite_false, Finset.sum_const_zero] at hz; omega
  have hCg : ∀ g j, C φ b g j = 3 := by
    intro g j
    have := hm 1 g i j
    simp only [row_zero hi, zero_mul, Finset.sum_const_zero, mul_zero, one_mul] at this
    rw [hi] at this
    have c0 := C_nonneg (φ := φ) (b := b) g j
    have := bits_bin b (φ g) i j
    push_cast at *; omega
  have hs : ∀ g j, ∑ i, φ g i j = 1 := by
    intro g j; rw [sum_entries h, hCg, hav, hbv]; norm_num
  obtain ⟨s, c0, c, hc⟩ := coords_of_sum_one h hs (by norm_num) hr4
  refine h.embeds_of_cols (h.ncard_cols_le s fun y hy z hz e ↦ funext fun i ↦ ?_)
  rw [hc y hy i, hc z hz i]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [e k]

/-- Size eight, row counts `1` or `5`. -/
theorem eight_one (h : IsTwoValued φ a b) (hab : a ≠ b) (hm : Mul2 φ b 4)
    (hR : ∀ i, R φ b 1 i = 1 ∨ R φ b 1 i = 5) (hC : ∀ j, C φ b 1 j = 2 ∨ C φ b 1 j = 6) :
    EmbedsInSym G 8 := by
  classical
  set L : Finset (Fin 8) := Finset.univ.filter fun j ↦ C φ b 1 j = 6 with hL
  have memL : ∀ j, j ∈ L ↔ C φ b 1 j = 6 := fun j ↦ by simp [hL]
  have hCL : ∀ j, C φ b 1 j = 2 + 4 * if j ∈ L then 1 else 0 := by
    intro j; rcases hC j with e | e <;> simp [memL, e]
  have hsC : ∑ j, C φ b 1 j = 16 + 4 * L.card := by
    simp only [hCL, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]; simp
  have hsR : ∑ i, R φ b 1 i ≤ 40 := by
    refine (Finset.sum_le_sum fun i _ ↦ (by rcases hR i with e | e <;> omega : R φ b 1 i ≤ 5)).trans (by simp)
  have h4 : (4 : ℤ) ∣ L.card := by
    have h1 := sum_col hm 0
    rw [sum_R_eq_sum_C, hsC] at h1
    have h2 : ∑ m, C φ b 1 m * bits b (φ 1) m 0
        = 2 * C φ b 1 0 + 4 * ∑ m, (if m ∈ L then 1 else 0) * bits b (φ 1) m 0 := by
      have : ∀ m, C φ b 1 m * bits b (φ 1) m 0
          = 2 * bits b (φ 1) m 0 + 4 * ((if m ∈ L then 1 else 0) * bits b (φ 1) m 0) := by
        intro m; rw [hCL]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [h2, hCL 0] at h1
    push_cast at h1
    refine ⟨∑ m, (if m ∈ L then 1 else 0) * bits b (φ 1) m 0 - if (0 : Fin 8) ∈ L then 1 else 0, ?_⟩
    linarith
  rw [sum_R_eq_sum_C, hsC] at hsR
  have hcard : L.card = 0 ∨ L.card = 4 := by omega
  rcases hcard with h0 | hL4
  · have hC2 : ∀ j, C φ b 1 j = 2 := fun j ↦ by
      rw [hCL, Finset.card_eq_zero.1 h0]; simp
    obtain ⟨h0, h1, c⟩ := exists_long h hab (q := 4) (by norm_num) (by norm_num) hm hC2
      (fun i ↦ by have := hR i; push_cast; omega)
    exact c.embeds (Or.inr rfl)
  · -- the four columns of count six coincide
    have hzero : ∀ i j, R φ b 1 i = 1 → j ∈ L → bits b (φ 1) i j = 0 := by
      intro i j hi hj
      refine (bits_bin _ _ i j).resolve_right fun e ↦ ?_
      have h1 := hm 1 1 i j
      rw [mul_one, e, hi, (memL j).1 hj] at h1
      have h2 : ∑ m, bits b (φ 1) i m * bits b (φ 1) m j ≤ R φ b 1 i :=
        Finset.sum_le_sum fun m _ ↦ by
          rcases bits_bin b (φ 1) i m with e1 | e1 <;> rw [e1]
          · simp
          · rw [one_mul]; exact bits_le _ _ _ _
      rw [hi] at h2; push_cast at h1; omega
    have hsη : ∑ i, (if R φ b 1 i = 5 then (1 : ℤ) else 0) = 6 := by
      have h1 : ∑ i, R φ b 1 i = 32 := by rw [sum_R_eq_sum_C, hsC, hL4]; norm_num
      have : ∀ i, R φ b 1 i = 1 + 4 * (if R φ b 1 i = 5 then (1 : ℤ) else 0) := by
        intro i; rcases hR i with e | e <;> rw [e] <;> norm_num
      rw [Finset.sum_congr rfl fun i _ ↦ this i, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      push_cast at h1; linarith
    have hcolL : ∀ j ∈ L, ∀ i, bits b (φ 1) i j = if R φ b 1 i = 5 then 1 else 0 := by
      intro j hj i
      have hle : ∀ i, bits b (φ 1) i j ≤ if R φ b 1 i = 5 then 1 else 0 := by
        intro i
        rcases hR i with e | e
        · rw [hzero i j e hj, e]; norm_num
        · rw [e]; exact bits_le _ _ _ _
      have hd : ∑ i, ((if R φ b 1 i = 5 then (1 : ℤ) else 0) - bits b (φ 1) i j) = 0 := by
        rw [Finset.sum_sub_distrib, hsη]
        have : ∑ i, bits b (φ 1) i j = 6 := (memL j).1 hj
        rw [this]; norm_num
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by have := hle i; omega).1 hd i (Finset.mem_univ _)
      omega
    obtain ⟨l0, hl0⟩ : L.Nonempty := Finset.card_pos.1 (by omega)
    have hsame : ∀ g i, ∀ j ∈ L, φ g i j = φ g i l0 := by
      intro g i j hj
      have h1 : (φ 1).col j = (φ 1).col l0 := by
        funext m; exact h.eq_of_bits (by rw [hcolL j hj, hcolL l0 hl0])
      have := congrArg (fun y ↦ (φ g *ᵥ y) i) h1
      simp only [h.mulVec_col, mul_one] at this
      exact this
    let F : Bool × {m // m ∉ L} → (Fin 8 → ℝ) := fun p x ↦
      if x ∈ L then (if p.1 then b else a) else if x = p.2 then b else a
    have hsub : rows φ ⊆ Set.range F := by
      rintro _ ⟨g, i, rfl⟩
      have hRg : R φ b g i = 1 ∨ R φ b g i = 5 := by
        have h1 := dvd2 hm g 1 i 0
        have := R_nonneg (φ := φ) (b := b) g i
        have := R_le (φ := φ) (b := b) g i
        have := hC 0
        push_cast at *; omega
      have hsplit : R φ b g i = 4 * bits b (φ g) i l0 + ∑ m ∈ Lᶜ, bits b (φ g) i m := by
        rw [R, ← Finset.sum_add_sum_compl L]
        congr 1
        rw [Finset.sum_congr rfl fun j hj ↦ (by simp only [bits, hsame g i j hj] :
          bits b (φ g) i j = bits b (φ g) i l0)]
        simp [hL4]
      have hrest : ∑ m ∈ Lᶜ, bits b (φ g) i m = 1 := by
        have h1 := bits_bin b (φ g) i l0
        have h2 : ∑ m ∈ Lᶜ, bits b (φ g) i m ≤ 4 := by
          refine (Finset.sum_le_sum fun m _ ↦ bits_le _ _ _ _).trans ?_
          rw [Finset.sum_const, Finset.card_compl, hL4]; simp
        have h3 : 0 ≤ ∑ m ∈ Lᶜ, bits b (φ g) i m := Finset.sum_nonneg fun _ _ ↦ bits_nonneg _ _ _ _
        omega
      obtain ⟨m0, hm0, hb0⟩ : ∃ m ∈ Lᶜ, bits b (φ g) i m = 1 := by
        by_contra hno
        push Not at hno
        rw [Finset.sum_eq_zero fun m hm ↦ (bits_bin _ _ i m).resolve_right (hno m hm)] at hrest
        omega
      refine ⟨(decide (φ g i l0 = b), ⟨m0, by simpa using hm0⟩), funext fun x ↦ ?_⟩
      change _ = φ g i x
      by_cases hx : x ∈ L
      · simp only [F, hx, ite_true, hsame g i x hx, decide_eq_true_eq]
        by_cases e : φ g i l0 = b
        · rw [ite_eq_left e, e]
        · rw [ite_eq_right e, (h.val g i l0).resolve_right e]
      · simp only [F, hx, ite_false]
        by_cases e : x = m0
        · rw [ite_eq_left e, e]; exact (bits_eq_one.1 hb0).symm
        · rw [ite_eq_right e]
          refine ((h.val g i x).resolve_right fun e' ↦ ?_).symm
          have h1 : ∑ y ∈ ({x, m0} : Finset (Fin 8)), bits b (φ g) i y ≤ ∑ m ∈ Lᶜ, bits b (φ g) i m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ bits_nonneg _ _ _ _
            intro y hy
            rcases Finset.mem_insert.1 hy with rfl | hy
            · simpa using hx
            · rw [Finset.mem_singleton.1 hy]; exact hm0
          rw [Finset.sum_pair e, hrest, hb0, bits_eq_one.2 e'] at h1; omega
    refine h.embeds_of_rows ((Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_)
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype_compl]
    simp [hL4]

theorem eight (h : IsTwoValued φ a b) (hav : a = -1 / 4) (hbv : b = 3 / 4) (hm : Mul2 φ b 4)
    (hr : 4 ≤ (φ 1).rank) (htr : ∑ i, bits b (φ 1) i i = (φ 1).rank + 2) : EmbedsInSym G 8 := by
  have hab : a ≠ b := by rw [hav, hbv]; norm_num
  have hdv := fun i j ↦ dvd2 hm 1 1 i j
  have hR0 := fun i ↦ R_nonneg (φ := φ) (b := b) 1 i
  have hC0 := fun i ↦ C_nonneg (φ := φ) (b := b) 1 i
  have hR8 := fun i ↦ R_le (φ := φ) (b := b) 1 i
  have hC8 := fun i ↦ C_le (φ := φ) (b := b) 1 i
  push_cast at hdv hR8 hC8
  have htr' : ∑ i, bits b (φ 1⁻¹)ᵀ i i = ((φ 1⁻¹)ᵀ).rank + 2 := by
    rw [rank_transpose, inv_one]; exact htr
  have hr' : 4 ≤ ((φ 1⁻¹)ᵀ).rank := by rw [rank_transpose, inv_one]; exact hr
  have hmod : R φ b 1 0 % 4 = 0 ∨ R φ b 1 0 % 4 = 1 ∨ R φ b 1 0 % 4 = 2 ∨ R φ b 1 0 % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact eight_zero h hav hbv hm hr htr fun i ↦ by
      have := hdv 0 0; have := hdv i 0; have := hR0 i; have := hR8 i; omega
  · exact eight_one h hab hm
      (fun i ↦ by have := hdv 0 0; have := hdv i 0; have := hR0 i; have := hR8 i; omega)
      (fun j ↦ by have := hdv 0 j; have := hC0 j; have := hC8 j; omega)
  · refine eight_one h.transpose hab (mul2_transpose hm) (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [R_transpose, inv_one]
      have := hdv 0 i; have := hC0 i; have := hC8 i; omega
    · rw [C_transpose, inv_one]
      have := hdv 0 0; have := hdv i 0; have := hR0 i; have := hR8 i; omega
  · refine eight_zero h.transpose hav hbv (mul2_transpose hm) hr' htr' (fun i ↦ ?_)
    rw [R_transpose, inv_one]
    have := hdv 0 i; have := hC0 i; have := hC8 i; omega

end eight

end TwoValued
