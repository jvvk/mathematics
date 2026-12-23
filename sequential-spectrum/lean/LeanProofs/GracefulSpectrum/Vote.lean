import Mathlib

/-!
# Majority vote (Section 5, Step 4)

A map from an interval of integers to a group that is multiplicative for most pairs agrees with
`a ↦ U ^ a` for most short shifts `a`. The group need not be commutative.
-/

namespace GracefulSpectrum

open Finset Classical

section Counting

variable {α β : Type*}

lemma card_pairs (s : Finset α) (t : Finset β) (p : α → β → Prop) :
    #((s ×ˢ t).filter fun z ↦ p z.1 z.2) = ∑ a ∈ s, #(t.filter (p a)) := by
  simp only [card_filter, sum_product]

lemma card_pairs' (s : Finset α) (t : Finset β) (p : α → β → Prop) :
    #((s ×ˢ t).filter fun z ↦ p z.1 z.2) = ∑ b ∈ t, #(s.filter fun a ↦ p a b) := by
  simp only [card_filter, sum_product_right]

/-- Some row has at most the average number of failures. -/
lemma exists_few {s : Finset α} (hs : s.Nonempty) (t : Finset β) (p : α → β → Prop) :
    ∃ a ∈ s, #s * #(t.filter (p a)) ≤ #((s ×ˢ t).filter fun z ↦ p z.1 z.2) := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image s (fun a ↦ #(t.filter (p a))) hs
  refine ⟨a, ha, ?_⟩
  rw [card_pairs, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hmin

/-- Few rows have many failures. -/
lemma few_many {s : Finset α} (t : Finset β) (p : α → β → Prop) {s' : Finset α} (hs : s' ⊆ s)
    {τ : ℝ} (h : ∀ a ∈ s', τ ≤ #(t.filter (p a))) :
    #s' * τ ≤ #((s ×ˢ t).filter fun z ↦ p z.1 z.2) := by
  rw [card_pairs]
  push_cast
  calc (#s' : ℝ) * τ ≤ ∑ a ∈ s', (#(t.filter (p a)) : ℝ) := by
        rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _

/-- Few sums have many failures: the version for a real-valued function. -/
lemma few_large {s : Finset α} {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) (τ : ℝ) :
    #(s.filter fun a ↦ τ < f a) * τ ≤ ∑ a ∈ s, f a := by
  calc (#(s.filter fun a ↦ τ < f a) : ℝ) * τ ≤ ∑ a ∈ s.filter (fun a ↦ τ < f a), f a := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun a ha ↦ (mem_filter.1 ha).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ ↦ hf a ha

end Counting

variable {G : Type*} [Group G]

/-- A partial homomorphism on `[-q, q]` is a power map. -/
lemma eq_zpow_of_add {U : ℤ → G} {q : ℤ} (hq : 1 ≤ q)
    (h : ∀ a b, |a| ≤ q → |b| ≤ q → |a + b| ≤ q → U (a + b) = U a * U b) :
    ∀ a, |a| ≤ q → U a = U 1 ^ a := by
  have h0 : U 0 = 1 := by
    have := h 0 0 (by simp; omega) (by simp; omega) (by simp; omega)
    simpa using this
  have hpos : ∀ n : ℕ, (n : ℤ) ≤ q → U n = U 1 ^ (n : ℤ) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [h n 1 (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega),
        ih (by omega), zpow_add_one]
  intro a ha
  rw [abs_le] at ha
  rcases le_total 0 a with h' | h'
  · lift a to ℕ using h'
    exact hpos a ha.2
  · have h1 := hpos a.natAbs (by omega)
    have h2 := h a (-a) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by simp; omega)
    rw [show ((a.natAbs : ℕ) : ℤ) = -a by omega] at h1
    rw [add_neg_cancel, h0, h1, zpow_neg] at h2
    exact (mul_inv_eq_one.1 h2.symm)

/-- Step 4. If `R (h + l) = R l * R h` for all but `κ q²` of the pairs with `h`, `l`, `h + l` in
`[-10 q, 10 q]`, then for some `U` we have `R a = U ^ a` for all but `κ q` of the `a ∈ [-q, q]`. -/
theorem exact_of_mostly (R : ℤ → G) {q : ℤ} {κ : ℝ} (hq : 1 ≤ q) (hκ : κ ≤ 1)
    (hbad : (#(((Icc (-(10 * q)) (10 * q)) ×ˢ (Icc (-(10 * q)) (10 * q))).filter fun z ↦
      |z.1 + z.2| ≤ 10 * q ∧ R (z.1 + z.2) ≠ R z.2 * R z.1) : ℝ) ≤ κ * q ^ 2) :
    ∃ U : G, (#((Icc (-q) q).filter fun a ↦ R a ≠ U ^ a) : ℝ) ≤ κ * q := by
  set Bad := ((Icc (-(10 * q)) (10 * q)) ×ˢ (Icc (-(10 * q)) (10 * q))).filter fun z ↦
      |z.1 + z.2| ≤ 10 * q ∧ R (z.1 + z.2) ≠ R z.2 * R z.1 with hBad
  have hmem : ∀ h l : ℤ, |h| ≤ 10 * q → |l| ≤ 10 * q → |h + l| ≤ 10 * q →
      R (h + l) ≠ R l * R h → (h, l) ∈ Bad := by
    intro h l h1 h2 h3 h4
    rw [abs_le] at h1 h2
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 h1, mem_Icc.2 h2⟩, h3, h4⟩
  clear hBad
  clear_value Bad
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set I := Icc (-(3 * q)) (3 * q) with hI
  have hIcard : (#I : ℝ) = 6 * q + 1 := by
    have : (#I : ℤ) = 6 * q + 1 := by rw [hI, Int.card_Icc]; omega
    exact_mod_cast this
  let F : ℤ → ℤ → G := fun a x ↦ R (x + a) * (R x)⁻¹
  -- `F a` is nearly constant
  have hF : ∀ a, |a| ≤ q → ∃ V : G, (#(I.filter fun y ↦ F a y ≠ V) : ℝ) ≤ κ * q / 3 := by
    intro a ha
    rw [abs_le] at ha
    have hne : I.Nonempty := ⟨0, by rw [hI, mem_Icc]; omega⟩
    obtain ⟨x, -, hx⟩ := exists_few hne I fun x y ↦ F a y ≠ F a x
    have hx' : #I * #(I.filter fun y ↦ F a y ≠ F a x) ≤
        #((I ×ˢ I).filter fun z ↦ F a z.2 ≠ F a z.1) := by convert hx
    refine ⟨F a x, ?_⟩
    have hsub : ((I ×ˢ I).filter fun z ↦ F a z.2 ≠ F a z.1) ⊆
        ((I ×ˢ I).filter fun z ↦ (z.2 - z.1, z.1 + a) ∈ Bad) ∪
          ((I ×ˢ I).filter fun z ↦ (z.2 - z.1, z.1) ∈ Bad) := by
      rintro ⟨x, y⟩ hz
      obtain ⟨hz, hFz⟩ := mem_filter.1 hz
      obtain ⟨h1, h2⟩ := mem_product.1 hz
      rw [hI, mem_Icc] at h1 h2
      simp only at h1 h2 hFz
      rw [mem_union, mem_filter, mem_filter]
      by_contra hcon
      push Not at hcon
      have e1 : R (y + a) = R (x + a) * R (y - x) := by
        by_contra hne
        refine hcon.1 hz (hmem _ _ ?_ ?_ ?_ ?_)
        · simp only; rw [abs_le]; omega
        · simp only; rw [abs_le]; omega
        · simp only; rw [abs_le]; omega
        · simp only; rw [show y - x + (x + a) = y + a by ring]; exact hne
      have e2 : R y = R x * R (y - x) := by
        by_contra hne
        refine hcon.2 hz (hmem _ _ ?_ ?_ ?_ ?_)
        · simp only; rw [abs_le]; omega
        · simp only; rw [abs_le]; omega
        · simp only; rw [abs_le]; omega
        · simp only; rw [show y - x + x = y by ring]; exact hne
      apply hFz
      simp only [F]
      rw [e1, e2]
      group
    have hc1 : #((I ×ˢ I).filter fun z ↦ (z.2 - z.1, z.1 + a) ∈ Bad) ≤ #Bad :=
      card_le_card_of_injOn (fun z ↦ (z.2 - z.1, z.1 + a)) (fun z hz ↦ (mem_filter.1 hz).2) (by
        rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
        simp only [Prod.mk.injEq] at h ⊢; omega)
    have hc2 : #((I ×ˢ I).filter fun z ↦ (z.2 - z.1, z.1) ∈ Bad) ≤ #Bad :=
      card_le_card_of_injOn (fun z ↦ (z.2 - z.1, z.1)) (fun z hz ↦ (mem_filter.1 hz).2) (by
        rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
        simp only [Prod.mk.injEq] at h ⊢; omega)
    have hc : #I * #(I.filter fun y ↦ F a y ≠ F a x) ≤ 2 * #Bad := by
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hc' : (#I : ℝ) * #(I.filter fun y ↦ F a y ≠ F a x) ≤ 2 * #Bad := by exact_mod_cast hc
    rw [hIcard] at hc'
    have hnn : (0 : ℝ) ≤ #(I.filter fun y ↦ F a y ≠ F a x) := Nat.cast_nonneg _
    by_contra hcon
    push Not at hcon
    nlinarith
  choose! U hU using hF
  -- a bad set of size `< q` misses a point
  have hκq : κ * q ≤ q := by nlinarith
  have hadd : ∀ a b, |a| ≤ q → |b| ≤ q → |a + b| ≤ q → U (a + b) = U a * U b := by
    intro a b ha hb hab
    set J := Icc (-(2 * q)) (2 * q) with hJ
    have hJcard : (#J : ℝ) = 4 * q + 1 := by
      have : (#J : ℤ) = 4 * q + 1 := by rw [hJ, Int.card_Icc]; omega
      exact_mod_cast this
    have hbq := abs_le.1 hb
    by_contra hne
    have hsub : J ⊆ (I.filter fun y ↦ F (a + b) y ≠ U (a + b)) ∪
        ((I.filter fun y ↦ F a y ≠ U a).image (fun y ↦ y - b) ∪
          I.filter fun y ↦ F b y ≠ U b) := by
      intro x hx
      rw [hJ, mem_Icc] at hx
      have hxI : x ∈ I := by rw [hI, mem_Icc]; omega
      have hxbI : x + b ∈ I := by rw [hI, mem_Icc]; omega
      by_contra hcon
      simp only [mem_union, mem_filter, mem_image, not_or, not_and, not_not, not_exists] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have h2' : F a (x + b) = U a := by
        by_contra h
        exact h2 (x + b) ⟨hxbI, h⟩ (by ring)
      apply hne
      rw [← h1 hxI, ← h2', ← h3 hxI]
      simp only [F]
      rw [show x + (a + b) = x + b + a by ring]
      group
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_right card_image_le _)) _))
    have hc' : (#J : ℝ) ≤ #(I.filter fun y ↦ F (a + b) y ≠ U (a + b)) +
        (#(I.filter fun y ↦ F a y ≠ U a) + #(I.filter fun y ↦ F b y ≠ U b)) := by
      exact_mod_cast hc
    have := hU _ hab
    have := hU _ ha
    have := hU _ hb
    linarith
  refine ⟨U 1, ?_⟩
  have hpow := eq_zpow_of_add hq hadd
  -- `U a = R a` for most `a`
  set E := (Icc (-q) q).filter fun a ↦ R a ≠ U 1 ^ a with hE
  have hmany : ∀ a ∈ E, (5 * q : ℝ) ≤ #(I.filter fun x ↦ (x, a) ∈ Bad) := by
    intro a ha
    obtain ⟨ha, hRa⟩ := mem_filter.1 ha
    have ha' := mem_Icc.1 ha
    have haq : |a| ≤ q := abs_le.2 ha'
    rw [← hpow a haq] at hRa
    have hsub : I ⊆ (I.filter fun y ↦ F a y ≠ U a) ∪ I.filter fun x ↦ (x, a) ∈ Bad := by
      intro x hx
      have hx' := mem_Icc.1 (hI ▸ hx)
      rw [mem_union, mem_filter, mem_filter]
      by_contra hcon
      push Not at hcon
      have h1 := hcon.1 hx
      have h2 : R (x + a) = R a * R x := by
        by_contra hne
        refine hcon.2 hx (hmem _ _ ?_ ?_ ?_ hne) <;> rw [abs_le] <;> omega
      apply hRa
      rw [← h1]
      simp only [F]
      rw [h2]
      group
    have hc : (#I : ℝ) ≤ #(I.filter fun y ↦ F a y ≠ U a) + #(I.filter fun x ↦ (x, a) ∈ Bad) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have := hU a haq
    linarith
  have h1 : (#E : ℝ) * (5 * q) ≤ #((Icc (-q) q ×ˢ I).filter fun z ↦ (z.2, z.1) ∈ Bad) := by
    convert few_many (s := Icc (-q) q) (s' := E) I (fun a x ↦ (x, a) ∈ Bad) (filter_subset _ _)
      (τ := 5 * q) (fun a ha ↦ by convert hmany a ha)
  have h2 : #((Icc (-q) q ×ˢ I).filter fun z ↦ (z.2, z.1) ∈ Bad) ≤ #Bad :=
    card_le_card_of_injOn (fun z ↦ (z.2, z.1)) (fun z hz ↦ (mem_filter.1 hz).2) (by
      rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have h2' : (#((Icc (-q) q ×ˢ I).filter fun z ↦ (z.2, z.1) ∈ Bad) : ℝ) ≤ #Bad := by
    exact_mod_cast h2
  have hEnn : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  by_contra hcon
  push Not at hcon
  nlinarith

end GracefulSpectrum
