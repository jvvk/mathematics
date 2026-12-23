import LeanProofs.GracefulSpectrum.Vote

/-!
# One isometry for each good shift (Section 5, Step 2)

Isometries of the integers form the group `ℤ ≃ᵢ ℤ`.
-/

namespace GracefulSpectrum

open Finset Classical

/-- An integer is determined by its distances to two distinct integers. -/
lemma pin {w w' s t : ℤ} (hst : s ≠ t) (h1 : |w - s| = |w' - s|) (h2 : |w - t| = |w' - t|) :
    w = w' := by
  rcases abs_cases (w - s) with a | a <;> rcases abs_cases (w' - s) with b | b <;>
    rcases abs_cases (w - t) with c | c <;> rcases abs_cases (w' - t) with d | d <;> omega

lemma abs_iso (R : ℤ ≃ᵢ ℤ) (x y : ℤ) : |R x - R y| = |x - y| := by
  have := R.isometry.dist_eq x y
  rw [Int.dist_eq, Int.dist_eq] at this
  exact_mod_cast this

/-- Two isometries that agree at two distinct integers are equal. -/
lemma iso_ext {R R' : ℤ ≃ᵢ ℤ} {s t : ℤ} (hst : s ≠ t) (hs : R s = R' s) (ht : R t = R' t) :
    R = R' := by
  ext z
  refine pin (s := R s) (t := R t) (R.injective.ne hst) ?_ ?_
  · rw [abs_iso, hs, abs_iso]
  · rw [abs_iso, ht, abs_iso]

/-- The translation by `e`. -/
def trans (e : ℤ) : ℤ ≃ᵢ ℤ := IsometryEquiv.addRight e

/-- The reflection `z ↦ e - z`. -/
def refl (e : ℤ) : ℤ ≃ᵢ ℤ := IsometryEquiv.subLeft e

@[simp] lemma trans_apply (e z : ℤ) : trans e z = z + e := rfl
@[simp] lemma refl_apply (e z : ℤ) : refl e z = e - z := rfl

/-- Every isometry of the integers is a translation or a reflection. -/
lemma iso_cases (R : ℤ ≃ᵢ ℤ) : (∃ e, R = trans e) ∨ ∃ e, R = refl e := by
  have h := abs_iso R 1 0
  have : R 1 = R 0 + 1 ∨ R 1 = R 0 - 1 := by
    rcases abs_cases (R 1 - R 0) with h' | h' <;> simp at h <;> omega
  rcases this with h1 | h1
  · exact .inl ⟨R 0, iso_ext (s := 0) (t := 1) (by norm_num) (by simp) (by simp [h1]; ring)⟩
  · exact .inr ⟨R 0, iso_ext (s := 0) (t := 1) (by norm_num) (by simp) (by simp [h1])⟩

lemma trans_zpow (e n z : ℤ) : (trans e ^ n) z = z + e * n := by
  have hnat : ∀ (k : ℕ) (z : ℤ), (trans e ^ k) z = z + e * k := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ, IsometryEquiv.mul_apply, ih, trans_apply]; push_cast; ring
  rcases n with k | k
  · simpa using hnat k z
  · rw [zpow_negSucc]
    apply (trans e ^ (k + 1)).injective
    rw [IsometryEquiv.apply_inv_self, hnat]
    push_cast [Int.negSucc_eq]; ring

/-- A power of a reflection takes a point to one of two values. -/
lemma refl_zpow (e n z : ℤ) : (refl e ^ n) z = z ∨ (refl e ^ n) z = e - z := by
  have h2 : refl e * refl e = 1 := by ext z; simp
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left; rw [zpow_mul, zpow_two, h2, one_zpow]; rfl
  · right; rw [zpow_add, zpow_mul, zpow_two, h2, one_zpow, one_mul, zpow_one]; rfl

/-- Step 2. Two finite sets of points `p i`, `q j` are moved to `p' i`, `q' j` so that most mutual
distances survive. Then one isometry moves most of the points. -/
theorem exists_isometry {P Q : Finset ℤ} {p p' q q' : ℤ → ℤ} {K α c : ℝ}
    (hp : Set.InjOn p P) (hq : Set.InjOn q Q) (hα : 0 < α) (hαc : 8 * α ≤ c) (hK : 8 ≤ c * K)
    (hK0 : 0 < K) (hP : c * K ≤ #P) (hQ : c * K ≤ #Q)
    (hF : (#((P ×ˢ Q).filter fun z ↦ |q' z.2 - p' z.1| ≠ |q z.2 - p z.1|) : ℝ) ≤ α ^ 2 * K ^ 2) :
    ∃ R : ℤ ≃ᵢ ℤ, (#(P.filter fun i ↦ p' i ≠ R (p i)) : ℝ) ≤ α * K ∧
      (#(Q.filter fun j ↦ q' j ≠ R (q j)) : ℝ) ≤ 2 * α * K := by
  let f : ℤ → ℤ → Prop := fun i j ↦ |q' j - p' i| ≠ |q j - p i|
  have hαK : 0 < α * K := mul_pos hα hK0
  have hαcK : 8 * (α * K) ≤ c * K := by nlinarith
  -- the points of `P` with many failures
  set P₁ := P.filter fun i ↦ ¬(#(Q.filter (f i)) : ℝ) ≤ α * K with hP₁
  have hP₁c : (#P₁ : ℝ) ≤ α * K := by
    have h2 : (#P₁ : ℝ) * (α * K) ≤ (α * K) * (α * K) := by
      refine le_trans ?_ (hF.trans (le_of_eq (by ring)))
      convert few_many (s := P) Q f (s' := P₁) (filter_subset _ _) (τ := α * K)
        (fun i hi ↦ by convert (not_le.1 (mem_filter.1 hi).2).le)
    exact le_of_mul_le_mul_right h2 hαK
  have hgood : (1 : ℝ) < #(P \ P₁) := by
    have h1 : (#P : ℝ) ≤ #(P \ P₁) + #P₁ := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := P) (t := P₁))
    linarith
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := one_lt_card.1 (by exact_mod_cast hgood : 1 < #(P \ P₁))
  have hgi : ∀ i ∈ P \ P₁, i ∈ P ∧ (#(Q.filter (f i)) : ℝ) ≤ α * K := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 (mem_filter.2 ⟨h1, h⟩)
  obtain ⟨hi₁P, hi₁f⟩ := hgi _ hi₁
  obtain ⟨hi₂P, hi₂f⟩ := hgi _ hi₂
  -- the common good partners
  set J := Q.filter fun j ↦ ¬f i₁ j ∧ ¬f i₂ j with hJ
  have hQJ : (#(Q \ J) : ℝ) ≤ 2 * α * K := by
    have hsub : Q \ J ⊆ Q.filter (f i₁) ∪ Q.filter (f i₂) := by
      intro j hj
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
      rw [mem_union, mem_filter, mem_filter]
      by_contra hcon
      push Not at hcon
      exact h2 (mem_filter.2 ⟨h1, hcon.1 h1, hcon.2 h1⟩)
    have : (#(Q \ J) : ℝ) ≤ #(Q.filter (f i₁)) + #(Q.filter (f i₂)) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  have hJQ : J ⊆ Q := filter_subset _ _
  have hJc : c * K - 2 * (α * K) ≤ #J := by
    have h1 : (#Q : ℝ) ≤ #(Q \ J) + #J := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := Q) (t := J))
    linarith
  have hJf : ∀ j ∈ J, |q' j - p' i₁| = |q j - p i₁| ∧ |q' j - p' i₂| = |q j - p i₂| := by
    intro j hj
    have := (mem_filter.1 hj).2
    simpa [f] using this
  have hs : p i₁ ≠ p i₂ := hp.ne hi₁P hi₂P h12
  have hJ3 : 2 < #J := by
    have : (2 : ℝ) < #J := by linarith
    exact_mod_cast this
  obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, n12, n13, n23⟩ := two_lt_card.1 hJ3
  have key : p' i₁ - p i₁ = p' i₂ - p i₂ ∨ p' i₁ + p i₁ = p' i₂ + p i₂ := by
    have four : ∀ j ∈ J, (p' i₁ - p i₁ = p' i₂ - p i₂ ∨ p' i₁ + p i₁ = p' i₂ + p i₂) ∨
        2 * q j = p i₁ + p i₂ + p' i₂ - p' i₁ ∨ 2 * q j = p i₁ + p i₂ + p' i₁ - p' i₂ := by
      intro j hj
      obtain ⟨h1, h2⟩ := hJf j hj
      rcases abs_cases (q' j - p' i₁) with a | a <;> rcases abs_cases (q j - p i₁) with b | b <;>
        rcases abs_cases (q' j - p' i₂) with c | c <;>
          rcases abs_cases (q j - p i₂) with d | d <;> omega
    have m12 := hq.ne (hJQ hj₁) (hJQ hj₂) n12
    have m13 := hq.ne (hJQ hj₁) (hJQ hj₃) n13
    have m23 := hq.ne (hJQ hj₂) (hJQ hj₃) n23
    rcases four _ hj₁ with h | h
    · exact h
    rcases four _ hj₂ with h' | h'
    · exact h'
    rcases four _ hj₃ with h'' | h''
    · exact h''
    omega
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℤ ≃ᵢ ℤ, R (p i₁) = p' i₁ ∧ R (p i₂) = p' i₂ := by
    rcases key with h | h
    · exact ⟨trans (p' i₁ - p i₁), by simp, by rw [trans_apply]; omega⟩
    · exact ⟨refl (p' i₁ + p i₁), by simp, by rw [refl_apply]; omega⟩
  have hRJ : ∀ j ∈ J, q' j = R (q j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hJf j hj
    refine pin (s := p' i₁) (t := p' i₂) ?_ ?_ ?_
    · rw [← hR1, ← hR2]; exact R.injective.ne hs
    · rw [h1, ← hR1, abs_iso]
    · rw [h2, ← hR2, abs_iso]
  refine ⟨R, ?_, ?_⟩
  · refine le_trans ?_ hP₁c
    have : P.filter (fun i ↦ p' i ≠ R (p i)) ⊆ P₁ := by
      intro i hi
      obtain ⟨hiP, hine⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨hiP, fun hfi ↦ hine ?_⟩
      have h1 : (#J : ℝ) ≤ #(J \ Q.filter (f i)) + #(Q.filter (f i)) := by
        exact_mod_cast (card_le_card_sdiff_add_card (s := J) (t := Q.filter (f i)))
      have h2 : (1 : ℝ) < #(J \ Q.filter (f i)) := by linarith
      obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ :=
        one_lt_card.1 (by exact_mod_cast h2 : 1 < #(J \ Q.filter (f i)))
      have hk' : ∀ k ∈ J \ Q.filter (f i), k ∈ J ∧ |R (q k) - p' i| = |q k - p i| := by
        intro k hk
        obtain ⟨h3, h4⟩ := mem_sdiff.1 hk
        refine ⟨h3, ?_⟩
        rw [← hRJ k h3]
        by_contra h
        exact h4 (mem_filter.2 ⟨hJQ h3, h⟩)
      obtain ⟨a1, b1⟩ := hk' _ hk₁
      obtain ⟨a2, b2⟩ := hk' _ hk₂
      refine pin (s := R (q k₁)) (t := R (q k₂))
        (R.injective.ne (hq.ne (hJQ a1) (hJQ a2) hk)) ?_ ?_
      · rw [abs_sub_comm, b1, abs_iso, abs_sub_comm]
      · rw [abs_sub_comm, b2, abs_iso, abs_sub_comm]
    exact_mod_cast card_le_card this
  · refine le_trans ?_ hQJ
    have : Q.filter (fun j ↦ q' j ≠ R (q j)) ⊆ Q \ J := by
      intro j hj
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      exact mem_sdiff.2 ⟨h1, fun h ↦ h2 (hRJ j h)⟩
    exact_mod_cast card_le_card this

end GracefulSpectrum
