/-
Steps 1 to 5 of Proposition 4.3, with sets that contain no two points at distance at most `g`.
Follows `LeanProofs.GracefulSpectrum.Approx`, where all non-zero shifts were available; the shifts of
length at most `g` are treated as failures. The lemmas that need no lower bound are imported.
-/
import LeanProofs.GracefulSpectrum.Approx

namespace SlaterSeq

open Finset Classical GracefulSpectrum

/-- The counting facts of Lemma 3.1 about `A` and `B`; the lower bounds need shifts longer
than `g`. -/
structure GapDense (A B : Finset ℤ) (N g : ℤ) (ρ c C : ℝ) : Prop where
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
  geA : ∀ h : ℤ, g < |h| → 2 * |h| ≤ N → c * (ρ ^ 2 * N) ≤ #(A.filter fun i ↦ i + h ∈ A)
  geB : ∀ h : ℤ, g < |h| → 2 * |h| ≤ N → c * (ρ ^ 2 * N) ≤ #(B.filter fun i ↦ i + h ∈ B)
  tri : ∀ h l : ℤ, g < |h| → g < |l| → g < |h - l| → 2 * |h| ≤ N → 2 * |l| ≤ N → 2 * |h - l| ≤ N →
    c * (ρ ^ 3 * N) ≤ #(A.filter fun i ↦ i + h ∈ A ∧ i + l ∈ A)
  diag : ∀ d : ℤ, (#((A ×ˢ B).filter fun z ↦ z.2 - z.1 = d) : ℝ) ≤ C * (ρ ^ 2 * N)

/-- Steps 1 and 2 together: a family of isometries with few failures in total. -/
lemma exists_family_gap {A B : Finset ℤ} {u v ℓ : ℤ → ℤ} {N M g : ℤ} {ρ c C α : ℝ}
    (hNM : N = 2 * M) (hM : 1 ≤ M) (hd : GapDense A B N g ρ c C) (hρ : 0 < ρ)
    (hu : Set.InjOn u A) (hv : Set.InjOn v B) (hα : 0 < α) (hαc : 8 * α ≤ c) (hC : 1 ≤ C)
    (hK : 8 ≤ c * (ρ ^ 2 * N))
    (hE : (#(exc A B u v ℓ) : ℝ) ≤ α ^ 3 / 2 * (ρ ^ 2 * N * N))
    (hg0 : 0 ≤ g) (hg : 2 * (2 * (g : ℝ) + 1) ≤ α * N) :
    ∃ R : ℤ → ℤ ≃ᵢ ℤ, R 0 = 1 ∧
      ∑ h ∈ Icc (-M) M, (off A u R h : ℝ) ≤ 6 * C ^ 2 * α * (ρ ^ 2 * N * N) ∧
      ∑ h ∈ Icc (-M) M, (off B v R h : ℝ) ≤ 6 * C ^ 2 * α * (ρ ^ 2 * N * N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show (2 : ℤ) ≤ N by omega)
  set K := ρ ^ 2 * (N : ℝ) with hKdef
  have hK0 : 0 < K := by positivity
  have hchoice : ∀ h : ℤ, ∃ R : ℤ ≃ᵢ ℤ, (h = 0 → R = 1) ∧
      (g < |h| → |h| ≤ M → (fail A B u v h : ℝ) ≤ α ^ 2 * K ^ 2 →
        (#((A.filter fun i ↦ i + h ∈ A).filter fun i ↦ u (i + h) ≠ R (u i)) : ℝ) ≤ α * K ∧
        (#((B.filter fun i ↦ i + h ∈ B).filter fun i ↦ v (i + h) ≠ R (v i)) : ℝ) ≤
          2 * α * K) := by
    intro h
    by_cases hgood : g < |h| ∧ |h| ≤ M ∧ (fail A B u v h : ℝ) ≤ α ^ 2 * K ^ 2
    · obtain ⟨h0, hhM, hf⟩ := hgood
      obtain ⟨R, hR⟩ := exists_isometry (P := A.filter fun i ↦ i + h ∈ A)
        (Q := B.filter fun i ↦ i + h ∈ B) (p := u) (p' := fun i ↦ u (i + h)) (q := v)
        (q' := fun i ↦ v (i + h)) (K := K) (α := α) (c := c)
        (hu.mono (coe_subset.2 (filter_subset _ _))) (hv.mono (coe_subset.2 (filter_subset _ _))) hα hαc hK hK0
        (hd.geA h h0 (by omega)) (hd.geB h h0 (by omega)) hf
      exact ⟨R, fun h ↦ absurd h (by rintro rfl; simp at h0; omega), fun _ _ _ ↦ hR⟩
    · refine ⟨1, fun _ ↦ rfl, fun h0 h1 h2 ↦ absurd ⟨h0, h1, h2⟩ hgood⟩
  choose R hR0 hR using hchoice
  have hIc : (#(Icc (-M) M) : ℝ) ≤ 2 * N := by
    have : (#(Icc (-M) M) : ℤ) ≤ 2 * N := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hsum : ∑ h ∈ Icc (-M) M, (fail A B u v h : ℝ) ≤
      α ^ 3 * (K * N) * (C * K) := by
    refine (sum_fail_le ℓ _ hd.diag).trans ?_
    calc _ ≤ 2 * (α ^ 3 / 2 * (K * N) * (C * K)) := by gcongr
      _ = _ := by ring
  let F : ℤ → ℝ := fun h ↦ fail A B u v h + if |h| ≤ g then 2 * (α ^ 2 * K ^ 2) else 0
  have hF0 : ∀ h ∈ Icc (-M) M, 0 ≤ F h := fun h _ ↦ by
    simp only [F]; split_ifs <;> positivity
  have hFs : ∑ h ∈ Icc (-M) M, F h ≤ 2 * (α ^ 3 * (K * N) * (C * K)) := by
    simp only [F]
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    have h1 : (#((Icc (-M) M).filter fun h ↦ |h| ≤ g) : ℝ) ≤ 2 * g + 1 := by
      have h2 : #((Icc (-M) M).filter fun h ↦ |h| ≤ g) ≤ #(Icc (-g) g) :=
        card_le_card fun h hh ↦ mem_Icc.2 (abs_le.1 (mem_filter.1 hh).2)
      have h3 : (#(Icc (-g) g) : ℤ) = 2 * g + 1 := by rw [Int.card_Icc]; omega
      have h4 : (#((Icc (-M) M).filter fun h ↦ |h| ≤ g) : ℤ) ≤ 2 * g + 1 := by
        rw [← h3]; exact_mod_cast h2
      exact_mod_cast h4
    have h2 : (#((Icc (-M) M).filter fun h ↦ |h| ≤ g) : ℝ) * (2 * (α ^ 2 * K ^ 2)) ≤
        α ^ 3 * (K * N) * (C * K) := by
      calc _ ≤ (2 * g + 1) * (2 * (α ^ 2 * K ^ 2)) := by gcongr
        _ = 2 * (2 * (g : ℝ) + 1) * (α ^ 2 * K ^ 2) := by ring
        _ ≤ α * N * (α ^ 2 * K ^ 2) := by gcongr
        _ = 1 * (α ^ 3 * (K * N) * K) := by ring
        _ ≤ C * (α ^ 3 * (K * N) * K) := by gcongr
        _ = _ := by ring
    linarith
  have hFg : ∀ h, F h ≤ α ^ 2 * K ^ 2 → g < |h| ∧ (fail A B u v h : ℝ) ≤ α ^ 2 * K ^ 2 := by
    intro h hh
    have h0 : (0 : ℝ) ≤ fail A B u v h := Nat.cast_nonneg _
    have h1 : 0 < α ^ 2 * K ^ 2 := by positivity
    simp only [F] at hh
    split_ifs at hh with hc'
    · linarith
    · exact ⟨not_le.1 hc', by linarith⟩
  have hCK : 0 ≤ C * K := by positivity
  have hαK : 0 < α * K := by positivity
  refine ⟨R, hR0 0 rfl, ?_, ?_⟩
  · refine sum_off_bound (F := F) hα hC hK0 (by linarith) hIc
      hF0 hFs ?_ ?_
    · intro h hh hf
      by_cases h0 : h = 0
      · have : off A u R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; linarith
      · have := (hR h (hFg h hf).1 (abs_le.2 (mem_Icc.1 hh)) (hFg h hf).2).1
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
  · refine sum_off_bound (F := F) hα hC hK0 (by linarith) hIc
      hF0 hFs ?_ ?_
    · intro h hh hf
      by_cases h0 : h = 0
      · have : off B v R h = 0 := by
          subst h0; simp [off, hR0 0 rfl]
        rw [this]; push_cast; linarith
      · have := (hR h (hFg h hf).1 (abs_le.2 (mem_Icc.1 hh)) (hFg h hf).2).2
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
lemma compose_mostly_gap {A B : Finset ℤ} {u : ℤ → ℤ} {N M g : ℤ} {ρ c C ω : ℝ} {R : ℤ → ℤ ≃ᵢ ℤ}
    (hNM : N = 2 * M) (hM : 1 ≤ M) (hd : GapDense A B N g ρ c C) (hρ : 0 < ρ)
    (hu : Set.InjOn u A)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (ht : 2 ≤ c * (ρ ^ 3 * N))
    (hg0 : 0 ≤ g) (hωN : 6 * (2 * (g : ℝ) + 1) ≤ ω * N) (hω : 0 < ω)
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
  set P' := P.filter fun z ↦ g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2| with hP'
  -- a spoiled triple
  let sp : ℤ × ℤ → ℤ → Prop := fun z i ↦ (i + z.1 ∈ A ∧ i + (z.1 + z.2) ∈ A) ∧ |z.1 + z.2| ≤ M ∧
    (u (i + z.1) ≠ R z.1 (u i) ∨ u (i + z.1 + z.2) ≠ R z.2 (u (i + z.1)) ∨
      u (i + (z.1 + z.2)) ≠ R (z.1 + z.2) (u i))
  have hrow : ∀ z ∈ P', c * (ρ ^ 3 * N) / 2 ≤ #(A.filter (sp z)) := by
    rintro ⟨h, l⟩ hz
    obtain ⟨hz, h0, l0, hne0⟩ := mem_filter.1 hz
    obtain ⟨hz, hle, hne⟩ := mem_filter.1 hz
    obtain ⟨hh, hl⟩ := mem_product.1 hz
    simp only at h0 l0 hne0 hle hne hh hl
    have hh' := abs_le.2 (mem_Icc.1 hh)
    have hl' := abs_le.2 (mem_Icc.1 hl)
    have htri := hd.tri h (h + l) h0 hne0 (by rw [show h - (h + l) = -l by ring, abs_neg]; exact l0) (by omega) (by omega)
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
  have hIc : (#I : ℝ) ≤ 2 * N := by
    have : (#I : ℤ) ≤ 2 * N := by rw [hI, Int.card_Icc]; omega
    exact_mod_cast this
  set G := Icc (-g) g with hG
  have hGc : (#G : ℝ) = 2 * g + 1 := by
    have : (#G : ℤ) = 2 * g + 1 := by rw [hG, Int.card_Icc]; omega
    exact_mod_cast this
  have h0 : (#(P.filter fun z ↦ ¬(g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2|)) : ℝ) ≤
      3 * (#G * #I) := by
    have hsub : (P.filter fun z ↦ ¬(g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2|)) ⊆
        (G ×ˢ I) ∪ (((G ×ˢ I).image fun z ↦ (z.2, z.1)) ∪
          (G ×ˢ I).image fun z ↦ (z.2, z.1 - z.2)) := by
      rintro ⟨h, l⟩ hz
      obtain ⟨hz, hn⟩ := mem_filter.1 hz
      obtain ⟨hh, hl⟩ := mem_product.1 (mem_filter.1 hz).1
      simp only at hn hh hl
      rw [mem_union, mem_union]
      by_cases a1 : g < |h|
      · by_cases a2 : g < |l|
        · have a3 : |h + l| ≤ g := by
            by_contra a3; exact hn ⟨a1, a2, not_le.1 a3⟩
          exact .inr (.inr (mem_image.2 ⟨(h + l, h),
            mem_product.2 ⟨mem_Icc.2 (abs_le.1 a3), hh⟩, by simp⟩))
        · exact .inr (.inl (mem_image.2 ⟨(l, h),
            mem_product.2 ⟨mem_Icc.2 (abs_le.1 (not_lt.1 a2)), hh⟩, rfl⟩))
      · exact .inl (mem_product.2 ⟨mem_Icc.2 (abs_le.1 (not_lt.1 a1)), hl⟩)
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
    rw [card_product] at h1
    have h2 : #(P.filter fun z ↦ ¬(g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2|)) ≤
      3 * (#G * #I) := by omega
    exact_mod_cast h2
  have h0' : 3 * ((#G : ℝ) * #I) ≤ ω * (N : ℝ) ^ 2 := by
    have hg0' : (0 : ℝ) ≤ g := by exact_mod_cast hg0
    rw [hGc]
    calc _ ≤ 3 * ((2 * (g : ℝ) + 1) * (2 * N)) := by gcongr
      _ = 6 * (2 * (g : ℝ) + 1) * N := by ring
      _ ≤ ω * N * N := by gcongr
      _ = _ := by ring
  have hsplit : (#P : ℝ) = #P' + #(P.filter fun z ↦ ¬(g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2|)) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := P)
      fun z ↦ g < |z.1| ∧ g < |z.2| ∧ g < |z.1 + z.2|).symm
  have h7 : ω * (N : ℝ) ^ 2 ≤ ω * C / c * (N : ℝ) ^ 2 := by
    have h8 : ω ≤ ω * C / c := by
      rw [le_div_iff₀ hc]
      have : ω * c ≤ ω * 1 := by gcongr
      have : ω * 1 ≤ ω * C := by gcongr
      linarith
    gcongr
  calc (#P : ℝ) ≤ 6 * ω * C / c * (N : ℝ) ^ 2 + ω * C / c * (N : ℝ) ^ 2 := by linarith
    _ = _ := by ring

/-- **Steps 1 to 5 of Proposition 4.3.** If all but `η ρ² N²` of the pairs in `A × B` have a distance that depends only
on their difference, then `u` and `v` are affine with the same non-zero slope, with at most `ε ρ N`
exceptions on each side. Here `η` depends only on `ε` and on the constants `c`, `C` of
`GapDense`; the gap `g` has to be at most a small multiple of `N`. -/
theorem affine_of_few_gap {c C ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n g : ℤ) (ρ : ℝ) (A B : Finset ℤ) (u v ℓ : ℤ → ℤ), 1 ≤ n → 0 < ρ → ρ ≤ 1 →
      1 ≤ η * (ρ ^ 3 * (200 * n : ℤ)) → 0 ≤ g →
      2 * (2 * (g : ℝ) + 1) ≤ η * (200 * n : ℤ) → GapDense A B (200 * n) g ρ c C →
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
  refine ⟨α ^ 3 / 2, by positivity, ?_⟩
  intro n g ρ A B u v ℓ hn hρ hρ1 hbig' hg0 hg' hd hu hv hE
  set N : ℤ := 200 * n with hN
  have hNr : (200 : ℝ) ≤ N := by exact_mod_cast (show (200 : ℤ) ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hbig : 1 ≤ α ^ 3 * (ρ ^ 3 * N) := by
    refine hbig'.trans ?_
    have : 0 < α ^ 3 * (ρ ^ 3 * N) := by positivity
    calc _ = α ^ 3 * (ρ ^ 3 * N) / 2 := by ring
      _ ≤ _ := by linarith
  have hg : 2 * (2 * (g : ℝ) + 1) ≤ α * N := by
    refine hg'.trans ?_
    have h1 : α ^ 3 ≤ α ^ 1 := pow_le_pow_of_le_one hα0.le (by linarith) (by norm_num)
    have h2 : α ^ 3 / 2 ≤ α := by rw [pow_one] at h1; linarith
    gcongr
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
  obtain ⟨R, hR0, hWA, hWB⟩ := exists_family_gap (M := 100 * n) (α := α) (ℓ := ℓ) (by omega)
    (by omega) hd hρ hu hv hα0 (by linarith) hC (by linarith) hE hg0 hg
  set ω := 6 * C ^ 2 * α with hω
  have hω0 : 0 < ω := by positivity
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hωN : 6 * (2 * (g : ℝ) + 1) ≤ ω * N := by
    calc _ ≤ 6 * (1 * (α * N)) := by linarith
      _ ≤ 6 * (C ^ 2 * (α * N)) := by gcongr
      _ = ω * N := by rw [hω]; ring
  -- Step 3
  have hcomp := compose_mostly_gap (M := 100 * n) (by omega) (by omega) hd hρ hu hc hc1 hC
    (by linarith) hg0 hωN hω0 hWA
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

end SlaterSeq
