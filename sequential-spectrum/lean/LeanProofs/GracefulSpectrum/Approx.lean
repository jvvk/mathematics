import LeanProofs.GracefulSpectrum.Isometry

/-!
# Small error forces an affine shape (Section 5)

`Dense` collects the counting facts of Lemma 3.1 that are used. The theorem `affine_of_few` is
Proposition 5.1 with the error terms `o(·)` replaced by constants: for every `ε` there is an `η` such
that `η ρ² N²` exceptional pairs force an affine shape with at most `ε ρ N` exceptions on each side.
-/

namespace GracefulSpectrum

open Finset Classical

/-- The counting facts of Lemma 3.1 about `A` and `B`. -/
structure Dense (A B : Finset ℤ) (N : ℤ) (ρ c C : ℝ) : Prop where
  subA : A ⊆ Icc 0 (N - 1)
  subB : B ⊆ Icc 0 (N - 1)
  cardA : (#A : ℝ) ≤ C * (ρ * N)
  cardB : (#B : ℝ) ≤ C * (ρ * N)
  intA : ∀ p l : ℤ, 0 ≤ p → p + l ≤ N → N ≤ 100 * l →
    c * (ρ * N) ≤ #(A.filter fun i ↦ p ≤ i ∧ i < p + l)
  intB : ∀ p l : ℤ, 0 ≤ p → p + l ≤ N → N ≤ 100 * l →
    c * (ρ * N) ≤ #(B.filter fun i ↦ p ≤ i ∧ i < p + l)
  leA : ∀ h : ℤ, h ≠ 0 → (#(A.filter fun i ↦ i + h ∈ A) : ℝ) ≤ C * (ρ ^ 2 * N)
  leB : ∀ h : ℤ, h ≠ 0 → (#(B.filter fun i ↦ i + h ∈ B) : ℝ) ≤ C * (ρ ^ 2 * N)
  geA : ∀ h : ℤ, h ≠ 0 → 2 * |h| ≤ N → c * (ρ ^ 2 * N) ≤ #(A.filter fun i ↦ i + h ∈ A)
  geB : ∀ h : ℤ, h ≠ 0 → 2 * |h| ≤ N → c * (ρ ^ 2 * N) ≤ #(B.filter fun i ↦ i + h ∈ B)
  tri : ∀ h l : ℤ, h ≠ 0 → l ≠ 0 → h ≠ l → 2 * |h| ≤ N → 2 * |l| ≤ N → 2 * |h - l| ≤ N →
    c * (ρ ^ 3 * N) ≤ #(A.filter fun i ↦ i + h ∈ A ∧ i + l ∈ A)
  diag : ∀ d : ℤ, (#((A ×ˢ B).filter fun z ↦ z.2 - z.1 = d) : ℝ) ≤ C * (ρ ^ 2 * N)

/-- The pairs whose distance is not the one assigned to their difference. -/
noncomputable def exc (A B : Finset ℤ) (u v ℓ : ℤ → ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter fun z ↦ |v z.2 - u z.1| ≠ ℓ (z.2 - z.1)

/-- The number of pairs whose distance changes under the shift `h`. -/
noncomputable def fail (A B : Finset ℤ) (u v : ℤ → ℤ) (h : ℤ) : ℕ :=
  #(((A.filter fun i ↦ i + h ∈ A) ×ˢ (B.filter fun j ↦ j + h ∈ B)).filter fun z ↦
    |v (z.2 + h) - u (z.1 + h)| ≠ |v z.2 - u z.1|)

/-- The number of points of `A` that the shift `h` moves differently from `R h`. -/
noncomputable def off (A : Finset ℤ) (u : ℤ → ℤ) (R : ℤ → ℤ ≃ᵢ ℤ) (h : ℤ) : ℕ :=
  #(A.filter fun i ↦ i + h ∈ A ∧ u (i + h) ≠ R h (u i))

section Step1

variable {A B : Finset ℤ} {u v ℓ : ℤ → ℤ}

lemma sum_shift_le (E : Finset (ℤ × ℤ)) (I : Finset ℤ) {D : ℝ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hD : ∀ d : ℤ, (#((A ×ˢ B).filter fun z ↦ z.2 - z.1 = d) : ℝ) ≤ D) :
    ∑ h ∈ I, (#(E.filter fun z ↦ z.1 + s * h ∈ A ∧ z.2 + s * h ∈ B) : ℝ) ≤ #E * D := by
  have h1 := (card_pairs' I E fun h z ↦ z.1 + s * h ∈ A ∧ z.2 + s * h ∈ B).symm.trans
    (card_pairs I E fun h z ↦ z.1 + s * h ∈ A ∧ z.2 + s * h ∈ B)
  have h2 : ∑ h ∈ I, (#(E.filter fun z ↦ z.1 + s * h ∈ A ∧ z.2 + s * h ∈ B) : ℝ) =
      ∑ z ∈ E, (#(I.filter fun h ↦ z.1 + s * h ∈ A ∧ z.2 + s * h ∈ B) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    convert h1.symm
  rw [h2, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun z _ ↦ le_trans ?_ (hD (z.2 - z.1))
  exact_mod_cast card_le_card_of_injOn (fun h ↦ (z.1 + s * h, z.2 + s * h))
    (fun h hh ↦ by
      have := (mem_filter.1 hh).2
      exact mem_filter.2 ⟨mem_product.2 this, by simp only; ring⟩)
    (by
      intro h _ h' _ hhh
      simp only [Prod.mk.injEq] at hhh
      rcases hs with rfl | rfl <;> omega)

/-- Step 1: the total number of failures over all shifts. -/
lemma sum_fail_le (ℓ : ℤ → ℤ) (I : Finset ℤ) {D : ℝ}
    (hD : ∀ d : ℤ, (#((A ×ˢ B).filter fun z ↦ z.2 - z.1 = d) : ℝ) ≤ D) :
    ∑ h ∈ I, (fail A B u v h : ℝ) ≤ 2 * (#(exc A B u v ℓ) * D) := by
  set E := exc A B u v ℓ with hE
  have h1 := sum_shift_le (A := A) (B := B) E I (s := 1) (.inl rfl) hD
  have h2 := sum_shift_le (A := A) (B := B) E I (s := -1) (.inr rfl) hD
  have key : ∀ h ∈ I, (fail A B u v h : ℝ) ≤
      #(E.filter fun z ↦ z.1 + 1 * h ∈ A ∧ z.2 + 1 * h ∈ B) +
        #(E.filter fun z ↦ z.1 + -1 * h ∈ A ∧ z.2 + -1 * h ∈ B) := by
    intro h _
    have hsub : (((A.filter fun i ↦ i + h ∈ A) ×ˢ (B.filter fun j ↦ j + h ∈ B)).filter fun z ↦
        |v (z.2 + h) - u (z.1 + h)| ≠ |v z.2 - u z.1|) ⊆
        (E.filter fun z ↦ z.1 + 1 * h ∈ A ∧ z.2 + 1 * h ∈ B) ∪
        (E.filter fun z ↦ z.1 + -1 * h ∈ A ∧ z.2 + -1 * h ∈ B).image
          fun z ↦ (z.1 - h, z.2 - h) := by
      rintro ⟨i, j⟩ hz
      simp only [mem_filter, mem_product] at hz
      obtain ⟨⟨⟨hi, hih⟩, hj, hjh⟩, hne⟩ := hz
      rw [mem_union]
      by_cases hij : |v j - u i| = ℓ (j - i)
      · right
        refine mem_image.2 ⟨(i + h, j + h), mem_filter.2 ⟨mem_filter.2
          ⟨mem_product.2 ⟨hih, hjh⟩, ?_⟩, ?_⟩, by simp⟩
        · simp only
          rw [show j + h - (i + h) = j - i by ring, ← hij]
          exact hne
        · simp only
          rw [show i + h + -1 * h = i by ring, show j + h + -1 * h = j by ring]
          exact ⟨hi, hj⟩
      · left
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hi, hj⟩, hij⟩, ?_⟩
        simp only [one_mul]
        exact ⟨hih, hjh⟩
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    unfold fail
    exact_mod_cast this
  have h3 := sum_le_sum key
  rw [sum_add_distrib] at h3
  linarith

end Step1

/-- Real arithmetic for Step 2: shifts that are not good are few. -/
lemma sum_off_bound {I : Finset ℤ} {t F : ℤ → ℝ} {α C K M : ℝ} (hα : 0 < α) (hC : 1 ≤ C)
    (hK : 0 < K) (hM : 0 ≤ M) (hI : (#I : ℝ) ≤ 2 * M) (hF0 : ∀ h ∈ I, 0 ≤ F h)
    (hF : ∑ h ∈ I, F h ≤ 2 * (α ^ 3 * (K * M) * (C * K)))
    (h1 : ∀ h ∈ I, F h ≤ α ^ 2 * K ^ 2 → t h ≤ 2 * α * K) (h2 : ∀ h ∈ I, t h ≤ C * K) :
    ∑ h ∈ I, t h ≤ 6 * C ^ 2 * α * (K * M) := by
  set Z := I.filter fun h ↦ α ^ 2 * K ^ 2 < F h with hZ
  have hZc : (#Z : ℝ) ≤ 2 * C * α * M := by
    have := (few_large hF0 (α ^ 2 * K ^ 2)).trans hF
    have h3 : (#Z : ℝ) * (α ^ 2 * K ^ 2) ≤ 2 * C * α * M * (α ^ 2 * K ^ 2) := by
      calc _ ≤ _ := this
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have h3 : ∀ h ∈ I, t h ≤ 2 * α * K + if α ^ 2 * K ^ 2 < F h then C * K else 0 := by
    intro h hh
    split_ifs with hlt
    · have := h2 h hh
      have : 0 < α * K := mul_pos hα hK
      linarith
    · rw [add_zero]; exact h1 h hh (not_lt.1 hlt)
  have h4 := sum_le_sum h3
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at h4
  have h5 : (#I : ℝ) * (2 * α * K) ≤ 2 * M * (2 * α * K) := by gcongr
  have h6 : (#Z : ℝ) * (C * K) ≤ 2 * C * α * M * (C * K) := by gcongr
  have h7 : α * (K * M) ≤ C ^ 2 * (α * (K * M)) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
  calc _ ≤ _ := h4
    _ ≤ 2 * M * (2 * α * K) + 2 * C * α * M * (C * K) := add_le_add h5 h6
    _ = 4 * (α * (K * M)) + 2 * (C ^ 2 * (α * (K * M))) := by ring
    _ ≤ 6 * (C ^ 2 * (α * (K * M))) := by linarith
    _ = _ := by ring

/-- Steps 1 and 2 together: a family of isometries with few failures in total. -/
lemma exists_family {A B : Finset ℤ} {u v ℓ : ℤ → ℤ} {N M : ℤ} {ρ c C α : ℝ}
    (hNM : N = 2 * M) (hM : 1 ≤ M) (hd : Dense A B N ρ c C) (hρ : 0 < ρ)
    (hu : Set.InjOn u A) (hv : Set.InjOn v B) (hα : 0 < α) (hαc : 8 * α ≤ c) (hC : 1 ≤ C)
    (hK : 8 ≤ c * (ρ ^ 2 * N))
    (hE : (#(exc A B u v ℓ) : ℝ) ≤ α ^ 3 * (ρ ^ 2 * N * N)) :
    ∃ R : ℤ → ℤ ≃ᵢ ℤ, R 0 = 1 ∧
      ∑ h ∈ Icc (-M) M, (off A u R h : ℝ) ≤ 6 * C ^ 2 * α * (ρ ^ 2 * N * N) ∧
      ∑ h ∈ Icc (-M) M, (off B v R h : ℝ) ≤ 6 * C ^ 2 * α * (ρ ^ 2 * N * N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show (2 : ℤ) ≤ N by omega)
  set K := ρ ^ 2 * (N : ℝ) with hKdef
  have hK0 : 0 < K := by positivity
  have hchoice : ∀ h : ℤ, ∃ R : ℤ ≃ᵢ ℤ, (h = 0 → R = 1) ∧
      (h ≠ 0 → |h| ≤ M → (fail A B u v h : ℝ) ≤ α ^ 2 * K ^ 2 →
        (#((A.filter fun i ↦ i + h ∈ A).filter fun i ↦ u (i + h) ≠ R (u i)) : ℝ) ≤ α * K ∧
        (#((B.filter fun i ↦ i + h ∈ B).filter fun i ↦ v (i + h) ≠ R (v i)) : ℝ) ≤
          2 * α * K) := by
    intro h
    by_cases hgood : h ≠ 0 ∧ |h| ≤ M ∧ (fail A B u v h : ℝ) ≤ α ^ 2 * K ^ 2
    · obtain ⟨h0, hhM, hf⟩ := hgood
      obtain ⟨R, hR⟩ := exists_isometry (P := A.filter fun i ↦ i + h ∈ A)
        (Q := B.filter fun i ↦ i + h ∈ B) (p := u) (p' := fun i ↦ u (i + h)) (q := v)
        (q' := fun i ↦ v (i + h)) (K := K) (α := α) (c := c)
        (hu.mono (coe_subset.2 (filter_subset _ _))) (hv.mono (coe_subset.2 (filter_subset _ _))) hα hαc hK hK0
        (hd.geA h h0 (by omega)) (hd.geB h h0 (by omega)) hf
      exact ⟨R, fun h ↦ absurd h h0, fun _ _ _ ↦ hR⟩
    · refine ⟨1, fun _ ↦ rfl, fun h0 h1 h2 ↦ absurd ⟨h0, h1, h2⟩ hgood⟩
  choose R hR0 hR using hchoice
  have hIc : (#(Icc (-M) M) : ℝ) ≤ 2 * N := by
    have : (#(Icc (-M) M) : ℤ) ≤ 2 * N := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hsum : ∑ h ∈ Icc (-M) M, (fail A B u v h : ℝ) ≤
      2 * (α ^ 3 * (K * N) * (C * K)) := by
    refine (sum_fail_le ℓ _ hd.diag).trans ?_
    gcongr
  have hCK : 0 ≤ C * K := by positivity
  have hαK : 0 < α * K := by positivity
  refine ⟨R, hR0 0 rfl, ?_, ?_⟩
  · refine sum_off_bound (F := fun h ↦ (fail A B u v h : ℝ)) hα hC hK0 (by linarith) hIc
      (fun _ _ ↦ Nat.cast_nonneg _) hsum ?_ ?_
    · intro h hh hf
      by_cases h0 : h = 0
      · have : off A u R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; linarith
      · have := (hR h h0 (abs_le.2 (mem_Icc.1 hh)) hf).1
        rw [filter_filter] at this
        unfold off
        linarith
    · intro h _
      by_cases h0 : h = 0
      · have : off A u R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; exact hCK
      · refine le_trans ?_ (hd.leA h h0)
        exact_mod_cast card_le_card (fun i hi ↦ by
          rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
  · refine sum_off_bound (F := fun h ↦ (fail A B u v h : ℝ)) hα hC hK0 (by linarith) hIc
      (fun _ _ ↦ Nat.cast_nonneg _) hsum ?_ ?_
    · intro h hh hf
      by_cases h0 : h = 0
      · have : off B v R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; linarith
      · have := (hR h h0 (abs_le.2 (mem_Icc.1 hh)) hf).2
        rw [filter_filter] at this
        exact this
    · intro h _
      by_cases h0 : h = 0
      · have : off B v R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; exact hCK
      · refine le_trans ?_ (hd.leB h h0)
        exact_mod_cast card_le_card (fun i hi ↦ by
          rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)

/-- Step 3: the isometries compose correctly for most pairs of shifts. -/
lemma compose_mostly {A B : Finset ℤ} {u : ℤ → ℤ} {N M : ℤ} {ρ c C ω : ℝ} {R : ℤ → ℤ ≃ᵢ ℤ}
    (hNM : N = 2 * M) (hM : 1 ≤ M) (hd : Dense A B N ρ c C) (hρ : 0 < ρ) (hu : Set.InjOn u A)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hR0 : R 0 = 1) (ht : 2 ≤ c * (ρ ^ 3 * N))
    (hωN : 2 ≤ ω * N) (hω : 0 < ω)
    (hW : ∑ h ∈ Icc (-M) M, (off A u R h : ℝ) ≤ ω * (ρ ^ 2 * N * N)) :
    (#(((Icc (-M) M) ×ˢ (Icc (-M) M)).filter fun z ↦
      |z.1 + z.2| ≤ M ∧ R (z.1 + z.2) ≠ R z.2 * R z.1) : ℝ) ≤ 7 * ω * C / c * (N : ℝ) ^ 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show (2 : ℤ) ≤ N by omega)
  set I := Icc (-M) M with hI
  set W := (I ×ˢ A).filter fun z ↦ z.2 + z.1 ∈ A ∧ u (z.2 + z.1) ≠ R z.1 (u z.2) with hWdef
  have hWc : (#W : ℝ) ≤ ω * (ρ ^ 2 * N * N) := by
    refine le_trans (le_of_eq ?_) hW
    have := card_pairs I A fun h i ↦ i + h ∈ A ∧ u (i + h) ≠ R h (u i)
    rw [hWdef]
    unfold off
    exact_mod_cast this
  set P := (I ×ˢ I).filter fun z ↦ |z.1 + z.2| ≤ M ∧ R (z.1 + z.2) ≠ R z.2 * R z.1 with hP
  set P' := P.filter fun z ↦ z.1 + z.2 ≠ 0 with hP'
  -- a spoiled triple
  let sp : ℤ × ℤ → ℤ → Prop := fun z i ↦ (i + z.1 ∈ A ∧ i + (z.1 + z.2) ∈ A) ∧ |z.1 + z.2| ≤ M ∧
    (u (i + z.1) ≠ R z.1 (u i) ∨ u (i + z.1 + z.2) ≠ R z.2 (u (i + z.1)) ∨
      u (i + (z.1 + z.2)) ≠ R (z.1 + z.2) (u i))
  have hrow : ∀ z ∈ P', c * (ρ ^ 3 * N) / 2 ≤ #(A.filter (sp z)) := by
    rintro ⟨h, l⟩ hz
    obtain ⟨hz, hne0⟩ := mem_filter.1 hz
    obtain ⟨hz, hle, hne⟩ := mem_filter.1 hz
    obtain ⟨hh, hl⟩ := mem_product.1 hz
    simp only at hne0 hle hne hh hl
    have hh' := abs_le.2 (mem_Icc.1 hh)
    have hl' := abs_le.2 (mem_Icc.1 hl)
    have h0 : h ≠ 0 := by
      rintro rfl; apply hne; rw [hR0, zero_add, mul_one]
    have l0 : l ≠ 0 := by
      rintro rfl; apply hne; rw [hR0, add_zero, one_mul]
    have htri := hd.tri h (h + l) h0 hne0 (by omega) (by omega) (by omega)
      (by rw [show h - (h + l) = -l by ring, abs_neg]; omega)
    set T := A.filter fun i ↦ i + h ∈ A ∧ i + (h + l) ∈ A with hT
    have hone : #(T \ A.filter (sp (h, l))) ≤ 1 := by
      rw [card_le_one]
      have good : ∀ i ∈ T \ A.filter (sp (h, l)), i ∈ A ∧ R (h + l) (u i) = (R l * R h) (u i) := by
        intro i hi
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
        obtain ⟨hiA, h3⟩ := mem_filter.1 h1
        refine ⟨hiA, ?_⟩
        have h4 : ¬sp (h, l) i := fun h5 ↦ h2 (mem_filter.2 ⟨hiA, h5⟩)
        simp only [sp, not_and, not_or, not_not] at h4
        obtain ⟨e1, e2, e3⟩ := h4 h3 hle
        rw [IsometryEquiv.mul_apply, ← e1, ← e2, ← e3, add_assoc]
      intro i hi j hj
      by_contra hij
      obtain ⟨hiA, ei⟩ := good i hi
      obtain ⟨hjA, ej⟩ := good j hj
      exact hne (iso_ext (hu.ne hiA hjA hij) ei ej)
    have h5 : (#T : ℝ) ≤ #(T \ A.filter (sp (h, l))) + #(A.filter (sp (h, l))) := by
      exact_mod_cast card_le_card_sdiff_add_card (s := T) (t := A.filter (sp (h, l)))
    have h6 : (#(T \ A.filter (sp (h, l))) : ℝ) ≤ 1 := by exact_mod_cast hone
    linarith
  -- all spoiled triples
  have hZ : #(((I ×ˢ I) ×ˢ A).filter fun z ↦ sp z.1 z.2) ≤ 3 * (#W * #A) := by
    have hsub : (((I ×ˢ I) ×ˢ A).filter fun z ↦ sp z.1 z.2) ⊆
        (((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.1, z.2) ∈ W ∧ z.2 + (z.1.1 + z.1.2) ∈ A) ∪
        ((((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.2, z.2 + z.1.1) ∈ W ∧ z.2 ∈ A) ∪
        (((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.1 + z.1.2, z.2) ∈ W ∧ z.2 + z.1.1 ∈ A)) := by
      rintro ⟨⟨h, l⟩, i⟩ hz
      obtain ⟨hz, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 hz
      obtain ⟨hz', hi⟩ := mem_product.1 hz
      obtain ⟨hh, hl⟩ := mem_product.1 hz'
      simp only at h1 h2 h3 h4 hh hl hi
      have hhl : h + l ∈ I := mem_Icc.2 (abs_le.1 h3)
      rw [mem_union, mem_union]
      rcases h4 with h4 | h4 | h4
      · exact .inl (mem_filter.2 ⟨hz, mem_filter.2 ⟨mem_product.2 ⟨hh, hi⟩, h1, h4⟩, h2⟩)
      · exact .inr (.inl (mem_filter.2 ⟨hz, mem_filter.2
          ⟨mem_product.2 ⟨hl, h1⟩, by simp only; rw [add_assoc]; exact h2, h4⟩, hi⟩))
      · exact .inr (.inr (mem_filter.2 ⟨hz, mem_filter.2 ⟨mem_product.2 ⟨hhl, hi⟩, h2, h4⟩, h1⟩))
    have c1 : #(((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.1, z.2) ∈ W ∧ z.2 + (z.1.1 + z.1.2) ∈ A) ≤
        #(W ×ˢ A) :=
      card_le_card_of_injOn (fun z ↦ ((z.1.1, z.2), z.2 + (z.1.1 + z.1.2)))
        (fun z hz ↦ mem_product.2 (mem_filter.1 hz).2) (by
          rintro ⟨⟨h, l⟩, i⟩ - ⟨⟨h', l'⟩, i'⟩ - he
          simp only [Prod.mk.injEq] at he ⊢; omega)
    have c2 : #(((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.2, z.2 + z.1.1) ∈ W ∧ z.2 ∈ A) ≤
        #(W ×ˢ A) :=
      card_le_card_of_injOn (fun z ↦ ((z.1.2, z.2 + z.1.1), z.2))
        (fun z hz ↦ mem_product.2 (mem_filter.1 hz).2) (by
          rintro ⟨⟨h, l⟩, i⟩ - ⟨⟨h', l'⟩, i'⟩ - he
          simp only [Prod.mk.injEq] at he ⊢; omega)
    have c3 : #(((I ×ˢ I) ×ˢ A).filter fun z ↦ (z.1.1 + z.1.2, z.2) ∈ W ∧ z.2 + z.1.1 ∈ A) ≤
        #(W ×ˢ A) :=
      card_le_card_of_injOn (fun z ↦ ((z.1.1 + z.1.2, z.2), z.2 + z.1.1))
        (fun z hz ↦ mem_product.2 (mem_filter.1 hz).2) (by
          rintro ⟨⟨h, l⟩, i⟩ - ⟨⟨h', l'⟩, i'⟩ - he
          simp only [Prod.mk.injEq] at he ⊢; omega)
    rw [card_product] at c1 c2 c3
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  have hP'c : (#P' : ℝ) ≤ 6 * ω * C / c * (N : ℝ) ^ 2 := by
    have h1 : (#P' : ℝ) * (c * (ρ ^ 3 * N) / 2) ≤
        #(((I ×ˢ I) ×ˢ A).filter fun z ↦ sp z.1 z.2) := by
      convert few_many (s := I ×ˢ I) (s' := P') A sp
        ((filter_subset _ _).trans (filter_subset _ _)) (τ := c * (ρ ^ 3 * N) / 2)
        (fun z hz ↦ by convert hrow z hz)
    have h2 : (#(((I ×ˢ I) ×ˢ A).filter fun z ↦ sp z.1 z.2) : ℝ) ≤ 3 * (#W * #A) := by
      exact_mod_cast hZ
    have h3 : (#W : ℝ) * #A ≤ ω * (ρ ^ 2 * N * N) * (C * (ρ * N)) :=
      mul_le_mul hWc hd.cardA (Nat.cast_nonneg _) (by positivity)
    have h4 : (#P' : ℝ) * (c * (ρ ^ 3 * N) / 2) ≤
        6 * ω * C / c * (N : ℝ) ^ 2 * (c * (ρ ^ 3 * N) / 2) := by
      calc _ ≤ 3 * (ω * (ρ ^ 2 * N * N) * (C * (ρ * N))) := by linarith
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_right h4 (by linarith)
  have hP0 : #(P.filter fun z ↦ ¬z.1 + z.2 ≠ 0) ≤ #I :=
    card_le_card_of_injOn (fun z ↦ z.1)
      (fun z hz ↦ (mem_product.1 (mem_filter.1 (mem_filter.1 hz).1).1).1) (by
        rintro ⟨h, l⟩ hz ⟨h', l'⟩ hz' he
        have h1 := (mem_filter.1 hz).2
        have h2 := (mem_filter.1 hz').2
        simp only [not_not, Prod.mk.injEq] at h1 h2 he ⊢; omega)
  have hIc : (#I : ℝ) ≤ 2 * N := by
    have : (#I : ℤ) ≤ 2 * N := by rw [hI, Int.card_Icc]; omega
    exact_mod_cast this
  have h0 : (#(P.filter fun z ↦ ¬z.1 + z.2 ≠ 0) : ℝ) ≤ #I := by exact_mod_cast hP0
  have hsplit : (#P : ℝ) = #P' + #(P.filter fun z ↦ ¬z.1 + z.2 ≠ 0) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := P) fun z ↦ z.1 + z.2 ≠ 0).symm
  have h7 : 2 * (N : ℝ) ≤ ω * C / c * (N : ℝ) ^ 2 := by
    have h8 : ω ≤ ω * C / c := by
      rw [le_div_iff₀ hc]
      have : ω * c ≤ ω * 1 := by gcongr
      have : ω * 1 ≤ ω * C := by gcongr
      linarith
    calc 2 * (N : ℝ) ≤ ω * N * N := by gcongr
      _ = ω * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc (#P : ℝ) ≤ 6 * ω * C / c * (N : ℝ) ^ 2 + ω * C / c * (N : ℝ) ^ 2 := by linarith
    _ = _ := by ring

/-- Step 5, on one interval: most points of `A` in it are obtained from one of them by powers of
`U`. -/
lemma local_point {A : Finset ℤ} {u : ℤ → ℤ} {U : ℤ ≃ᵢ ℤ} {q p : ℤ} {V r c : ℝ} (hc : 0 < c)
    (hr : 0 < r)
    (hV : ∑ h ∈ Icc (-q) q, (off A u (fun h ↦ U ^ h) h : ℝ) ≤ V * r)
    (hA : c * r ≤ #(A.filter fun i ↦ p ≤ i ∧ i < p + q)) :
    ∃ i₀ ∈ A.filter (fun i ↦ p ≤ i ∧ i < p + q),
      (#((A.filter fun i ↦ p ≤ i ∧ i < p + q).filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) : ℝ) ≤
        V / c := by
  set L := A.filter fun i ↦ p ≤ i ∧ i < p + q with hL
  have hcr : 0 < c * r := mul_pos hc hr
  have hne : L.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #L := lt_of_lt_of_le hcr hA
    exact_mod_cast this
  obtain ⟨i₀, hi₀, hfew⟩ := exists_few hne L fun i₀ i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)
  refine ⟨i₀, hi₀, ?_⟩
  have h1 : #((L ×ˢ L).filter fun z ↦ u z.2 ≠ (U ^ (z.2 - z.1)) (u z.1)) ≤
      #((Icc (-q) q ×ˢ A).filter fun z ↦ z.2 + z.1 ∈ A ∧ u (z.2 + z.1) ≠ (U ^ z.1) (u z.2)) := by
    refine card_le_card_of_injOn (fun z ↦ (z.2 - z.1, z.1)) ?_ ?_
    · rintro ⟨i, j⟩ hz
      obtain ⟨hz, hne⟩ := mem_filter.1 hz
      obtain ⟨hi, hj⟩ := mem_product.1 hz
      obtain ⟨hiA, hi⟩ := mem_filter.1 hi
      obtain ⟨hjA, hj⟩ := mem_filter.1 hj
      simp only at hne hi hj hiA hjA
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 (by simp only; omega), hiA⟩, ?_⟩
      simp only
      rw [show i + (j - i) = j by ring]
      exact ⟨hjA, hne⟩
    · rintro ⟨i, j⟩ - ⟨i', j'⟩ - he
      simp only [Prod.mk.injEq] at he ⊢; omega
  have h2 := card_pairs (Icc (-q) q) A fun h i ↦ i + h ∈ A ∧ u (i + h) ≠ (U ^ h) (u i)
  have h3 : (#((Icc (-q) q ×ˢ A).filter fun z ↦ z.2 + z.1 ∈ A ∧
      u (z.2 + z.1) ≠ (U ^ z.1) (u z.2)) : ℝ) ≤ V * r := by
    refine le_trans (le_of_eq ?_) hV
    unfold off
    exact_mod_cast h2
  have h4 : (#L : ℝ) * #(L.filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) ≤ V * r := by
    refine le_trans ?_ h3
    exact_mod_cast le_trans (by convert hfew) h1
  rw [le_div_iff₀ hc]
  have h5 : (#(L.filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) : ℝ) * c * r ≤ V * r := by
    calc _ = c * r * #(L.filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) := by ring
      _ ≤ #L * #(L.filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) := by gcongr
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right h5 hr

/-- The isometry `U` is a translation by a non-zero integer. -/
lemma is_trans {A : Finset ℤ} {u : ℤ → ℤ} {U : ℤ ≃ᵢ ℤ} {q p : ℤ} {V r c : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hu : Set.InjOn u A)
    (hV : ∑ h ∈ Icc (-q) q, (off A u (fun h ↦ U ^ h) h : ℝ) ≤ V * r)
    (hA : c * r ≤ #(A.filter fun i ↦ p ≤ i ∧ i < p + q)) (hsmall : V / c + 2 < c * r) :
    ∃ a : ℤ, a ≠ 0 ∧ U = trans a := by
  by_contra hcon
  have htwo : ∃ e : ℤ, ∀ h z : ℤ, (U ^ h) z = z ∨ (U ^ h) z = e - z := by
    rcases iso_cases U with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · have : e = 0 := by
        by_contra h; exact hcon ⟨e, h, rfl⟩
      subst this
      exact ⟨0, fun h z ↦ .inl (by rw [trans_zpow]; ring)⟩
    · exact ⟨e, refl_zpow e⟩
  obtain ⟨e, he⟩ := htwo
  obtain ⟨i₀, -, hi₀⟩ := local_point hc hr hV hA
  set L := A.filter fun i ↦ p ≤ i ∧ i < p + q with hL
  have hsub : #(L.filter fun i ↦ ¬u i ≠ (U ^ (i - i₀)) (u i₀)) ≤ #({u i₀, e - u i₀} : Finset ℤ) :=
    card_le_card_of_injOn u (fun i hi ↦ by
      have h1 := not_not.1 (mem_filter.1 hi).2
      rw [h1]
      rcases he (i - i₀) (u i₀) with h | h <;> rw [h] <;> simp)
      (hu.mono (coe_subset.2 ((filter_subset _ _).trans (filter_subset _ _))))
  have h2 : (#(L.filter fun i ↦ ¬u i ≠ (U ^ (i - i₀)) (u i₀)) : ℝ) ≤ 2 := by
    exact_mod_cast hsub.trans card_le_two
  have h3 : (#L : ℝ) = #(L.filter fun i ↦ u i ≠ (U ^ (i - i₀)) (u i₀)) +
      #(L.filter fun i ↦ ¬u i ≠ (U ^ (i - i₀)) (u i₀)) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := L) _).symm
  linarith

/-- Step 5: one side is affine with few exceptions, once `U` is known to be a translation. The
interval `[0, 200 n)` is covered by `39` intervals of length `10 n`, each meeting the next in an
interval of length `5 n`. -/
lemma affine_side {A : Finset ℤ} {u : ℤ → ℤ} {n a : ℤ} {V r c : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hr : 0 < r) (hsub : A ⊆ Icc 0 (200 * n - 1))
    (hint : ∀ p l : ℤ, 0 ≤ p → p + l ≤ 200 * n → 200 * n ≤ 100 * l →
      c * r ≤ #(A.filter fun i ↦ p ≤ i ∧ i < p + l))
    (hV : ∑ h ∈ Icc (-(10 * n)) (10 * n), (off A u (fun h ↦ trans a ^ h) h : ℝ) ≤ V * r)
    (hsmall : 2 * (V / c) < c * r) :
    ∃ b : ℤ, (#(A.filter fun i ↦ u i ≠ a * i + b) : ℝ) ≤ 39 * (V / c) := by
  have hloc : ∀ j : ℕ, j < 39 → ∃ b : ℤ,
      (#((A.filter fun i ↦ 5 * n * j ≤ i ∧ i < 5 * n * j + 10 * n).filter
        fun i ↦ u i ≠ a * i + b) : ℝ) ≤ V / c := by
    intro j hj
    have hj' : (j : ℤ) ≤ 38 := by omega
    obtain ⟨i₀, -, hi₀⟩ := local_point hc hr hV
      (hint (5 * n * j) (10 * n) (by positivity) (by nlinarith) (by omega))
    refine ⟨u i₀ - a * i₀, ?_⟩
    convert hi₀ using 6 with i
    rw [trans_zpow]; ring
  choose! b hb using hloc
  have hstep : ∀ j : ℕ, j + 1 < 39 → b (j + 1) = b j := by
    intro j hj
    have hj' : (j : ℤ) ≤ 37 := by omega
    have h1 := hb j (by omega)
    have h2 := hb (j + 1) hj
    have h3 := hint (5 * n * (j + 1)) (5 * n) (by positivity) (by nlinarith) (by omega)
    by_contra hne
    have hcov : (A.filter fun i ↦ 5 * n * (j + 1) ≤ i ∧ i < 5 * n * (j + 1) + 5 * n) ⊆
        ((A.filter fun i ↦ 5 * n * j ≤ i ∧ i < 5 * n * j + 10 * n).filter
          fun i ↦ u i ≠ a * i + b j) ∪
        ((A.filter fun i ↦ 5 * n * (j + 1 : ℕ) ≤ i ∧ i < 5 * n * (j + 1 : ℕ) + 10 * n).filter
          fun i ↦ u i ≠ a * i + b (j + 1)) := by
      intro i hi
      obtain ⟨hiA, h4, h5⟩ := mem_filter.1 hi
      rw [mul_add] at h4 h5
      rw [mem_union, mem_filter, mem_filter, mem_filter, mem_filter]
      push_cast
      rw [mul_add]
      by_cases h6 : u i = a * i + b j
      · right
        exact ⟨⟨hiA, by omega, by omega⟩, by omega⟩
      · left
        exact ⟨⟨hiA, by omega, by omega⟩, h6⟩
    have h7 := (card_le_card hcov).trans (card_union_le _ _)
    have h8 : (#(A.filter fun i ↦ 5 * n * (j + 1) ≤ i ∧ i < 5 * n * (j + 1) + 5 * n) : ℝ) ≤
        #((A.filter fun i ↦ 5 * n * j ≤ i ∧ i < 5 * n * j + 10 * n).filter
          fun i ↦ u i ≠ a * i + b j) +
        #((A.filter fun i ↦ 5 * n * (j + 1 : ℕ) ≤ i ∧ i < 5 * n * (j + 1 : ℕ) + 10 * n).filter
          fun i ↦ u i ≠ a * i + b (j + 1)) := by exact_mod_cast h7
    linarith
  have hconst : ∀ j : ℕ, j < 39 → b j = b 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [hstep j hj, ih (by omega)]
  refine ⟨b 0, ?_⟩
  have hcov : (A.filter fun i ↦ u i ≠ a * i + b 0) ⊆ (range 39).biUnion fun j ↦
      ((A.filter fun i ↦ 5 * n * j ≤ i ∧ i < 5 * n * j + 10 * n).filter
        fun i ↦ u i ≠ a * i + b j) := by
    intro i hi
    obtain ⟨hiA, hne⟩ := mem_filter.1 hi
    have hi' := mem_Icc.1 (hsub hiA)
    have hdiv := Int.emod_add_mul_ediv i (5 * n)
    have hmod := Int.emod_nonneg i (show 5 * n ≠ 0 by omega)
    have hmod' := Int.emod_lt_of_pos i (show 0 < 5 * n by omega)
    set k := i / (5 * n) with hk
    have hk0 : 0 ≤ k := Int.ediv_nonneg hi'.1 (by omega)
    have hk40 : k < 40 := by
      by_contra h
      have : 5 * n * 40 ≤ 5 * n * k := by gcongr; omega
      omega
    rw [mem_biUnion]
    rcases (show k ≤ 38 ∨ k = 39 by omega) with h | h
    · refine ⟨k.toNat, mem_range.2 (by omega), ?_⟩
      rw [mem_filter, mem_filter, hconst _ (by omega), Int.toNat_of_nonneg hk0]
      exact ⟨⟨hiA, by omega, by omega⟩, hne⟩
    · refine ⟨38, by simp, ?_⟩
      rw [mem_filter, mem_filter, hconst _ (by omega)]
      rw [h] at hdiv
      push_cast
      exact ⟨⟨hiA, by omega, by omega⟩, hne⟩
  have h1 : (#(A.filter fun i ↦ u i ≠ a * i + b 0) : ℝ) ≤ ∑ j ∈ range 39,
      (#((A.filter fun i ↦ 5 * n * j ≤ i ∧ i < 5 * n * j + 10 * n).filter
        fun i ↦ u i ≠ a * i + b j) : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  refine h1.trans ((sum_le_card_nsmul _ _ (V / c) fun j hj ↦ hb j (mem_range.1 hj)).trans ?_)
  rw [card_range, nsmul_eq_mul]; norm_num

/-- Replacing `R h` by the powers of `U` for short shifts costs little. -/
lemma off_pow_le {A : Finset ℤ} {u : ℤ → ℤ} {R : ℤ → ℤ ≃ᵢ ℤ} {U : ℤ ≃ᵢ ℤ} {q M : ℤ} {D W κ : ℝ}
    (hqM : q ≤ M) (hD : 0 ≤ D) (hR0 : R 0 = 1)
    (hA : ∀ h : ℤ, h ≠ 0 → (#(A.filter fun i ↦ i + h ∈ A) : ℝ) ≤ D)
    (hW : ∑ h ∈ Icc (-M) M, (off A u R h : ℝ) ≤ W)
    (hU : (#((Icc (-q) q).filter fun a ↦ R a ≠ U ^ a) : ℝ) ≤ κ) :
    ∑ h ∈ Icc (-q) q, (off A u (fun h ↦ U ^ h) h : ℝ) ≤ W + κ * D := by
  have h1 : ∀ h ∈ Icc (-q) q, (off A u (fun h ↦ U ^ h) h : ℝ) ≤
      off A u R h + if R h ≠ U ^ h then D else 0 := by
    intro h _
    split_ifs with hne
    · have h0 : h ≠ 0 := by
        rintro rfl; apply hne; rw [hR0, zpow_zero]
      have : (off A u (fun h ↦ U ^ h) h : ℝ) ≤ D := by
        refine le_trans ?_ (hA h h0)
        unfold off
        exact_mod_cast card_le_card (fun i hi ↦ by
          rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
      have h2 : (0 : ℝ) ≤ off A u R h := Nat.cast_nonneg _
      linarith
    · rw [not_not] at hne
      unfold off
      rw [hne, add_zero]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  refine add_le_add (le_trans ?_ hW) (by gcongr)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) hqM)
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- Proposition 5.1. If all but `η ρ² N²` of the pairs in `A × B` have a distance that depends only
on their difference, then `u` and `v` are affine with the same non-zero slope, with at most `ε ρ N`
exceptions on each side. Here `η` depends only on `ε` and on the constants `c`, `C` of `Dense`. -/
theorem affine_of_few {c C ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℤ) (ρ : ℝ) (A B : Finset ℤ) (u v ℓ : ℤ → ℤ), 1 ≤ n → 0 < ρ → ρ ≤ 1 →
      1 ≤ η * (ρ ^ 3 * (200 * n : ℤ)) → Dense A B (200 * n) ρ c C →
      Set.InjOn u A → Set.InjOn v B →
      (#(exc A B u v ℓ) : ℝ) ≤ η * (ρ ^ 2 * (200 * n : ℤ) * (200 * n : ℤ)) →
      ∃ a b b' : ℤ, a ≠ 0 ∧
        (#(A.filter fun i ↦ u i ≠ a * i + b) : ℝ) ≤ ε * (ρ * (200 * n : ℤ)) ∧
        (#(B.filter fun j ↦ v j ≠ a * j + b') : ℝ) ≤ ε * (ρ * (200 * n : ℤ)) := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hC0 : 0 < C := by linarith
  set α := c ^ 3 * δ / (100000 * C ^ 4) with hα
  have hα0 : 0 < α := by positivity
  have hαC : α * C ^ 4 = c ^ 3 * δ / 100000 := by rw [hα]; field_simp
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hc3 : c ^ 3 * δ ≤ c := by
    have : c ^ 3 * δ ≤ c ^ 3 * 1 := by gcongr
    have : c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
    linarith [pow_one c]
  have hαc : 100000 * α ≤ c := by
    have : α * 1 ≤ α * C ^ 4 := by gcongr
    linarith
  refine ⟨α ^ 3, by positivity, ?_⟩
  intro n ρ A B u v ℓ hn hρ hρ1 hbig hd hu hv hE
  set N : ℤ := 200 * n with hN
  have hNr : (200 : ℝ) ≤ N := by exact_mod_cast (show (200 : ℤ) ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  -- sizes
  have ht : 100000 ≤ c * (ρ ^ 3 * N) := by
    have h1 : α ^ 3 ≤ α ^ 1 := pow_le_pow_of_le_one hα0.le (by linarith) (by norm_num)
    have h2 : α ^ 3 * (ρ ^ 3 * N) ≤ α * (ρ ^ 3 * N) := by
      rw [pow_one] at h1; gcongr
    have h3 : 100000 * α * (ρ ^ 3 * N) ≤ c * (ρ ^ 3 * N) := by gcongr
    linarith
  have hαN : 1 ≤ α * N := by
    have h1 : α ^ 3 ≤ α ^ 1 := pow_le_pow_of_le_one hα0.le (by linarith) (by norm_num)
    have h2 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ.le hρ1
    calc (1 : ℝ) ≤ α ^ 3 * (ρ ^ 3 * N) := hbig
      _ ≤ α ^ 1 * (1 * N) := by gcongr
      _ = α * N := by ring
  have hs : 100000 ≤ c * (ρ ^ 2 * N) := by
    refine ht.trans ?_
    have : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
    gcongr
  have hr1 : 100000 ≤ c * (ρ * N) := by
    refine hs.trans ?_
    have : ρ ^ 2 ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
    rw [pow_one] at this
    gcongr
  -- Steps 1 and 2
  obtain ⟨R, hR0, hWA, hWB⟩ := exists_family (M := 100 * n) (α := α) (ℓ := ℓ) (by omega)
    (by omega) hd hρ hu hv hα0 (by linarith) hC (by linarith) hE
  set ω := 6 * C ^ 2 * α with hω
  have hω0 : 0 < ω := by positivity
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hωN : 2 ≤ ω * N := by
    calc (2 : ℝ) ≤ 6 * (1 * (α * N)) := by linarith
      _ ≤ 6 * (C ^ 2 * (α * N)) := by gcongr
      _ = ω * N := by rw [hω]; ring
  -- Step 3
  have hcomp := compose_mostly (M := 100 * n) (by omega) (by omega) hd hρ hu hc hc1 hC hR0
    (by linarith) hωN hω0 hWA
  -- Step 4
  set κ := 2800 * ω * C / c with hκ
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one hc, hω]
    have h1 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    calc 2800 * (6 * C ^ 2 * α) * C = 16800 * (α * C ^ 3) := by ring
      _ ≤ 16800 * (α * C ^ 4) := by gcongr
      _ ≤ c := by rw [hαC]; linarith
  obtain ⟨U, hU⟩ := exact_of_mostly R (q := 10 * n) (κ := κ) (by omega) hκ1 (by
    rw [show 10 * (10 * n) = 100 * n by ring]
    refine hcomp.trans (le_of_eq ?_)
    rw [hκ, hN]; push_cast; ring)
  -- Step 5
  set θ := ω + κ * C / 20 with hθ
  have hD0 : 0 ≤ C * (ρ ^ 2 * N) := by positivity
  have hθV : ω * (ρ ^ 2 * N * N) + κ * (10 * n : ℤ) * (C * (ρ ^ 2 * N)) =
      θ * (ρ * N) * (ρ * N) := by
    have : ((10 * n : ℤ) : ℝ) = N / 20 := by rw [hN]; push_cast; ring
    rw [this, hθ]; ring
  have hVA := off_pow_le (q := 10 * n) (M := 100 * n) (by omega) hD0 hR0 hd.leA hWA hU
  have hVB := off_pow_le (q := 10 * n) (M := 100 * n) (by omega) hD0 hR0 hd.leB hWB hU
  rw [hθV] at hVA hVB
  have hθc : θ / c ≤ c * δ / 100 := by
    rw [div_le_iff₀ hc]
    have h1 : c ≤ C ^ 2 := by linarith
    have h2 : ω ≤ ω * C ^ 2 / c := by
      rw [le_div_iff₀ hc]; gcongr
    have h3 : θ ≤ 141 * (ω * C ^ 2 / c) := by
      have : κ * C / 20 = 140 * (ω * C ^ 2 / c) := by rw [hκ]; ring
      rw [hθ, this]; linarith
    have h4 : ω * C ^ 2 / c = 6 * (c ^ 2 * δ / 100000) := by
      have : ω * C ^ 2 = 6 * (α * C ^ 4) := by rw [hω]; ring
      rw [this, hαC]; field_simp
    have h5 : 0 < c ^ 2 * δ := by positivity
    calc θ ≤ 141 * (6 * (c ^ 2 * δ / 100000)) := by rw [← h4]; exact h3
      _ ≤ c ^ 2 * δ / 100 := by linarith
      _ = _ := by ring
  have hr0 : 0 < ρ * N := by positivity
  have hVc : θ * (ρ * N) / c ≤ c * (ρ * N) / 100 ∧ 39 * (θ * (ρ * N) / c) ≤ ε * (ρ * N) := by
    have e : θ * (ρ * N) / c = θ / c * (ρ * N) := by ring
    have h1 : θ / c * (ρ * N) ≤ c * δ / 100 * (ρ * N) := by gcongr
    have h2 : c * δ ≤ c * 1 := by gcongr
    have h3 : c * δ ≤ 1 * δ := by gcongr
    have h4 : c * δ * (ρ * N) ≤ c * (ρ * N) := by
      have := mul_le_mul_of_nonneg_right h2 hr0.le; linarith
    have h5 : c * δ * (ρ * N) ≤ ε * (ρ * N) := by
      have := mul_le_mul_of_nonneg_right (h3.trans (by linarith : 1 * δ ≤ ε)) hr0.le; linarith
    have h6 : 0 < ε * (ρ * N) := by positivity
    rw [e]
    constructor <;> linarith
  obtain ⟨a, ha, rfl⟩ := is_trans (p := 0) hc hr0 hu hVA
    (hd.intA 0 (10 * n) le_rfl (by omega) (by omega)) (by linarith)
  obtain ⟨b, hb⟩ := affine_side hn hc hr0 hd.subA hd.intA hVA (by linarith)
  obtain ⟨b', hb'⟩ := affine_side hn hc hr0 hd.subB hd.intB hVB (by linarith)
  exact ⟨a, b, b', ha, hb.trans hVc.2, hb'.trans hVc.2⟩

end GracefulSpectrum

