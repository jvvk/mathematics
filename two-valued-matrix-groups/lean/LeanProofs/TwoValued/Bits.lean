import LeanProofs.TwoValued.Arith

/-!
# Counting high entries of all group elements
-/

open Matrix

namespace TwoValued

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- Row count of high entries. -/
noncomputable def R (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (g : G) (i : Fin n) : ℤ := ∑ m, bits b (φ g) i m

/-- Column count of high entries. -/
noncomputable def C (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (g : G) (j : Fin n) : ℤ := ∑ m, bits b (φ g) m j

theorem bits_nonneg (b : ℝ) (E : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : 0 ≤ bits b E i j := by
  rcases bits_bin b E i j with h | h <;> omega

theorem bits_le (b : ℝ) (E : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : bits b E i j ≤ 1 := by
  rcases bits_bin b E i j with h | h <;> omega

omit [Group G] in
theorem R_nonneg (g : G) (i : Fin n) : 0 ≤ R φ b g i := Finset.sum_nonneg fun _ _ ↦ bits_nonneg _ _ _ _
omit [Group G] in
theorem C_nonneg (g : G) (i : Fin n) : 0 ≤ C φ b g i := Finset.sum_nonneg fun _ _ ↦ bits_nonneg _ _ _ _

omit [Group G] in
theorem R_le (g : G) (i : Fin n) : R φ b g i ≤ n :=
  (Finset.sum_le_sum fun _ _ ↦ bits_le _ _ _ _).trans (by simp)
omit [Group G] in
theorem C_le (g : G) (i : Fin n) : C φ b g i ≤ n :=
  (Finset.sum_le_sum fun _ _ ↦ bits_le _ _ _ _).trans (by simp)

omit [Group G] in
theorem sum_R_eq_sum_C (g : G) : ∑ i, R φ b g i = ∑ j, C φ b g j := Finset.sum_comm

namespace IsTwoValued

/-- Two entries of group elements agree as soon as their bits agree. -/
theorem eq_of_bits (h : IsTwoValued φ a b) {g g' : G} {i j i' j' : Fin n}
    (e : bits b (φ g) i j = bits b (φ g') i' j') : φ g i j = φ g' i' j' := by
  have e' : φ g i j = b ↔ φ g' i' j' = b := by rw [← bits_eq_one, ← bits_eq_one, e]
  rcases h.val g i j with e1 | e1 <;> rcases h.val g' i' j' with e2 | e2 <;> rw [e1, e2] at e' ⊢
  · exact e'.2 rfl
  · exact (e'.1 rfl).symm

/-- The product rule for the counts. -/
theorem bits_mul (h : IsTwoValued φ a b) {k l : ℤ} (hn : 0 < n) (ha : (n : ℝ) * k * a = -l)
    (hb : (n : ℝ) * k * b = n - l) (g g' : G) (i j : Fin n) :
    n * ∑ m, bits b (φ g) i m * bits b (φ g') m j
      = n * k * bits b (φ (g * g')) i j + l * (R φ b g i + C φ b g' j - k - l) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ent : ∀ g i j, (n : ℝ) * k * φ g i j = n * bits b (φ g) i j - l := by
    intro g i j
    by_cases e : φ g i j = b
    · rw [bits_eq_one.2 e, e, hb]; simp
    · rw [(bits_bin b (φ g) i j).resolve_right (fun e' ↦ e (bits_eq_one.1 e')),
        (h.val g i j).resolve_right e, ha]; simp
  have h1 : ((n : ℝ) * k) * ((n : ℝ) * k * φ (g * g') i j)
      = ∑ m, ((n : ℝ) * bits b (φ g) i m - l) * (n * bits b (φ g') m j - l) := by
    rw [h.mul, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← ent, ← ent]; ring
  rw [ent] at h1
  have h2 : ∑ m, ((n : ℝ) * bits b (φ g) i m - l) * (n * bits b (φ g') m j - l)
      = n * (n * ∑ m, (bits b (φ g) i m : ℝ) * bits b (φ g') m j) - n * l * (∑ m, (bits b (φ g) i m : ℝ))
        - n * l * (∑ m, (bits b (φ g') m j : ℝ)) + n * l * l := by
    have : ∀ m, ((n : ℝ) * bits b (φ g) i m - l) * (n * bits b (φ g') m j - l)
        = n * (n * ((bits b (φ g) i m : ℝ) * bits b (φ g') m j)) - n * l * (bits b (φ g) i m : ℝ)
          - n * l * (bits b (φ g') m j : ℝ) + l * l := fun m ↦ by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp; ring
  rw [h2] at h1
  have h3 : (n : ℝ) * ∑ m, (bits b (φ g) i m : ℝ) * bits b (φ g') m j
      = n * k * bits b (φ (g * g')) i j
        + l * (∑ m, (bits b (φ g) i m : ℝ) + ∑ m, (bits b (φ g') m j : ℝ) - k - l) :=
    mul_left_cancel₀ hn0 (by linear_combination -h1)
  unfold R C
  exact_mod_cast h3

/-- Coprime case: every column of the group is a column of the identity. -/
theorem embeds_of_coprime (h : IsTwoValued φ a b) {k l : ℤ} (d : Data (φ 1) (bits b (φ 1)) k l)
    (ha : (n : ℝ) * k * a = -l) (hb : (n : ℝ) * k * b = n - l) (hr : 2 ≤ (φ 1).rank)
    (hc : IsCoprime (n : ℤ) l) : EmbedsInSym G n := by
  classical
  obtain ⟨rfl, rfl, hA⟩ := d.coprime (by rw [← h.mul, one_mul]) hr hc
  have hn : 0 < n := by exact_mod_cast d.npos
  have hC : ∀ g j, C φ b g j = 1 := by
    intro g j
    have h1 := h.bits_mul hn ha hb 1 g j j
    have h2 : R φ b 1 j = 1 := by simp [R, hA, Matrix.one_apply]
    have h3 : ∑ m, bits b (φ 1) j m * bits b (φ g) m j = bits b (φ g) j j := by simp [hA, Matrix.one_apply]
    rw [h2, h3, one_mul] at h1
    linarith
  have hsub : cols φ ⊆ Set.range (φ 1).col := by
    rintro _ ⟨g, j, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, bits b (φ g) i j = 1 := by
      by_contra hno
      push Not at hno
      have : C φ b g j = 0 := Finset.sum_eq_zero fun i _ ↦ (bits_bin _ _ i j).resolve_right (hno i)
      rw [hC] at this; omega
    refine ⟨i, funext fun m ↦ ?_⟩
    refine h.eq_of_bits ?_
    rw [hA]
    rcases eq_or_ne m i with rfl | hmi
    · rw [Matrix.one_apply_eq, hi]
    · rw [Matrix.one_apply_ne hmi]
      refine ((bits_bin _ _ m j).resolve_right fun e ↦ ?_).symm
      have h1 : ∑ x ∈ ({m, i} : Finset (Fin n)), bits b (φ g) x j ≤ C φ b g j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bits_nonneg _ _ _ _
      rw [Finset.sum_pair hmi, hC, e, hi] at h1; omega
  refine h.embeds_of_cols ((Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_)
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

end IsTwoValued

end TwoValued
