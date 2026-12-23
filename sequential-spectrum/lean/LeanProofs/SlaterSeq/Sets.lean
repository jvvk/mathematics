/-
Lemma 3.1: sets built from the random set satisfy all the counting facts `Good`.
-/
import LeanProofs.SlaterSeq.Thin

namespace SlaterSeq

open Finset Classical

/-- `X` and `Y` consist of the thinned random set and the random set, up to `Ex`; the withheld slots
below `N` lie in `X + U`, in a short interval, or in the bounded set `Fx`. -/
structure Choice (A X Y H₀ U Z Ex Fx : Finset ℤ) (N g : ℤ) (q z : ℕ) (j j' : ℤ) : Prop where
  subX : X ⊆ Icc 1 (N - 1)
  subY : Y ⊆ Icc N (2 * N - 1)
  coreX : ∀ x ∈ core A g Z, 0 ≤ x → x ≤ N - 1 → x ∈ X
  allY : ∀ y ∈ A, N ≤ y → y ≤ 2 * N - 1 → y ∈ Y
  cover : X ∪ Y ⊆ part A N ∪ Ex
  cardEx : (#Ex : ℝ) ≤ 5 * (q : ℝ) ^ 16
  top : N - 1 ∈ X
  startY : ∀ y, N ≤ y → y ≤ N + 2 * (q : ℤ) ^ 16 → y ∈ Y
  endY : ∀ y, 2 * N - 1 - 2 * (q : ℤ) ^ 16 ≤ y → y ≤ 2 * N - 1 → y ∈ Y
  subH₀ : H₀ ⊆ Icc 1 (N - 1)
  shapeH₀ : ∀ m ∈ H₀, (∃ x ∈ X, ∃ u ∈ U, m = x + u) ∨ m ∈ Icc j j' ∨ m ∈ Fx
  cardH₀ : (#H₀ : ℝ) ≤ z * (q : ℝ) ^ 18
  lenJ : (j' - j + 1 : ℝ) ≤ z * (q : ℝ) ^ 18
  cardU : #U ≤ z
  absU : ∀ u ∈ U, |u| ≤ z
  cardFx : #Fx ≤ z
  cardZ : #Z ≤ z

variable {A X Y H₀ U Z Ex Fx : Finset ℤ} {N g : ℤ} {q z : ℕ} {j j' : ℤ}

/-- Upper bounds for pairs in `X` and `Y`. -/
lemma Choice.few (h : Choice A X Y H₀ U Z Ex Fx N g q z j j') (hA : Even4 A N q)
    (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) {P Q : Finset ℤ} (hP : P = X ∨ P = Y)
    (hQ : Q = X ∨ Q = Y) {σ b : ℤ} (hσ : σ = 1 ∨ σ = -1) (hb : ¬(P = Q ∧ σ = 1 ∧ b = 0)) :
    (#(P.filter fun a ↦ σ * a + b ∈ Q) : ℝ) ≤ 1010 * (q : ℝ) ^ 16 := by
  by_cases h0 : σ = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hne : P ≠ Q := fun h ↦ hb ⟨h, rfl, rfl⟩
    have : P.filter (fun a ↦ 1 * a + 0 ∈ Q) = ∅ := by
      refine filter_eq_empty_iff.2 fun x hx hx' ↦ ?_
      rw [one_mul, add_zero] at hx'
      have key : ∀ y ∈ X, y ∈ Y → False := fun y h1 h2 ↦ by
        have := mem_Icc.1 (h.subX h1); have := mem_Icc.1 (h.subY h2); omega
      rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
      · exact hne rfl
      · exact key x hx hx'
      · exact key x hx' hx
      · exact hne rfl
    rw [this, card_empty, Nat.cast_zero]; positivity
  · have hsub : ∀ P : Finset ℤ, P = X ∨ P = Y → P ⊆ part A N ∪ Ex := fun P hP ↦ by
      rcases hP with rfl | rfl
      · exact subset_union_left.trans h.cover
      · exact subset_union_right.trans h.cover
    have h1 : P.filter (fun a ↦ σ * a + b ∈ Q) ⊆ (part A N).filter (fun a ↦ σ * a + b ∈ part A N) ∪
        (Ex ∪ P.filter fun a ↦ σ * a + b ∈ Ex) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rcases mem_union.1 (hsub P hP hx1) with h2 | h2
      · rcases mem_union.1 (hsub Q hQ hx2) with h3 | h3
        · exact mem_union_left _ (mem_filter.2 ⟨h2, h3⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hx1, h3⟩))
      · exact mem_union_right _ (mem_union_left _ h2)
    have h2 : #(P.filter fun a ↦ σ * a + b ∈ Ex) ≤ #Ex :=
      card_le_card_of_injOn (fun a ↦ σ * a + b) (fun i hi ↦ (mem_filter.1 hi).2) fun x _ y _ hxy ↦ by
        rcases hσ with rfl | rfl <;> (dsimp only at hxy; omega)
    have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left h2 _)) _))
    have h4 : (#(P.filter fun a ↦ σ * a + b ∈ Q) : ℝ) ≤
        #((part A N).filter fun a ↦ σ * a + b ∈ part A N) + (#Ex + #Ex) := by exact_mod_cast h3
    have := pairs_le hA hN hq hσ h0
    linarith [h.cardEx]

/-- The constant of the upper bounds. -/
def bigC (z : ℕ) : ℝ := 3000 * (z + 1)

/-- Upper bounds for lists of withheld slots. -/
lemma Choice.fewH (h : Choice A X Y H₀ U Z Ex Fx N g q z j j') (hA : Even4 A N q)
    (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) {P : Finset ℤ} (hP : P = X ∨ P = Y)
    {σ b : ℤ} (hσ : σ = 1 ∨ σ = -1) (hb : ¬(σ = 1 ∧ P = Y ∧ b = 0))
    (hb' : ¬(σ = 1 ∧ P = X ∧ b ∈ U)) :
    (#(P.filter fun a ↦ σ * a + b ∈ Y ∪ H₀) : ℝ) ≤ bigC z * (q : ℝ) ^ 16 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have e2 : (1 : ℝ) ≤ (q : ℝ) ^ 16 := one_le_pow₀ hq1
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hPs : P ⊆ part A N ∪ Ex := by
    rcases hP with rfl | rfl
    · exact subset_union_left.trans h.cover
    · exact subset_union_right.trans h.cover
  have h1 : P.filter (fun a ↦ σ * a + b ∈ Y ∪ H₀) ⊆ P.filter (fun a ↦ σ * a + b ∈ Y) ∪
      ((U.biUnion fun u ↦ P.filter fun a ↦ σ * a + (b - u) ∈ X) ∪
        (((part A N).filter fun a ↦ σ * a + b ∈ Icc j j') ∪ (Ex ∪
          P.filter fun a ↦ σ * a + b ∈ Fx))) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    rcases mem_union.1 hx2 with h2 | h2
    · exact mem_union_left _ (mem_filter.2 ⟨hx1, h2⟩)
    · refine mem_union_right _ ?_
      rcases h.shapeH₀ _ h2 with ⟨x', hx', u, hu, he⟩ | h3 | h3
      · refine mem_union_left _ (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hx1, ?_⟩⟩)
        rwa [show σ * x + (b - u) = x' by linarith]
      · rcases mem_union.1 (hPs hx1) with h4 | h4
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨h4, h3⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h4))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hx1, h3⟩)))
  have h2 : #(P.filter fun a ↦ σ * a + b ∈ Fx) ≤ z :=
    (card_le_card_of_injOn (fun a ↦ σ * a + b) (fun i hi ↦ (mem_filter.1 hi).2) fun x _ y _ hxy ↦ by
      rcases hσ with rfl | rfl <;> (dsimp only at hxy; omega)).trans h.cardFx
  have h3 : (#(P.filter fun a ↦ σ * a + b ∈ Y ∪ H₀) : ℝ) ≤ #(P.filter fun a ↦ σ * a + b ∈ Y) +
      (∑ u ∈ U, (#(P.filter fun a ↦ σ * a + (b - u) ∈ X) : ℝ) +
        (#((part A N).filter fun a ↦ σ * a + b ∈ Icc j j') + (#Ex + z))) := by
    have := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le ((card_union_le _ _).trans
        (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left h2 _)) _)))) _))
    exact_mod_cast this
  have h4 := h.few hA hN hq hP (.inr rfl) hσ (b := b) fun ⟨g1, g2, g3⟩ ↦ hb ⟨g2, g1, g3⟩
  have h5 : ∑ u ∈ U, (#(P.filter fun a ↦ σ * a + (b - u) ∈ X) : ℝ) ≤ z * (1010 * (q : ℝ) ^ 16) := by
    have := sum_le_sum fun u (hu : u ∈ U) ↦ h.few hA hN hq hP (.inl rfl) hσ (b := b - u)
      fun ⟨g1, g2, g3⟩ ↦ hb' ⟨g2, g1, by rwa [show b = u by omega]⟩
    refine this.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (#U : ℝ) ≤ z := by exact_mod_cast h.cardU
    gcongr
  have h6 := short_le hA hN hq (b := b) hσ hz0 h.lenJ
  have h7 := h.cardEx
  unfold bigC
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 3.1.** The sets have all the counting properties used later. -/
theorem Choice.good (h : Choice A X Y H₀ U Z Ex Fx N g q z j j') (hA : Even4 A N q)
    (hN : N = 200 * (q : ℤ) ^ 20) (hg : 0 ≤ g) (hgz : g ≤ z) (hq : 100 * (2 * (z : ℝ) + 1) ≤ q) :
    Good X Y (Y ∪ H₀) U N g q (1 / 1000) (bigC z) := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hq100 : (100 : ℝ) ≤ q := by linarith
  have hq100' : 100 ≤ q := by exact_mod_cast hq100
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by linarith
  have hgz' : (g : ℝ) ≤ z := by exact_mod_cast hgz
  have hg0' : (0 : ℝ) ≤ g := by exact_mod_cast hg
  have hzq : (z : ℤ) ≤ q := by
    have : (z : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have hqN : (q : ℤ) ≤ N := by
    have h1 : (q : ℤ) ≤ (q : ℤ) ^ 20 := le_self_pow₀ (by exact_mod_cast hq1) (by norm_num)
    have h2 : (0 : ℤ) ≤ (q : ℤ) ^ 20 := by positivity
    omega
  have hgN : g ≤ N := by omega
  have hN' : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [hN]; push_cast; ring
  have hNpos : 0 < N := by omega
  have r1 : (1 / (q : ℝ) ^ 2) * N = 200 * (q : ℝ) ^ 18 := by rw [hN']; field_simp
  have r2 : (1 / (q : ℝ) ^ 2) ^ 2 * N = 200 * (q : ℝ) ^ 16 := by rw [hN']; field_simp
  have r3 : (1 / (q : ℝ) ^ 2) ^ 3 * N = 200 * (q : ℝ) ^ 14 := by rw [hN']; field_simp
  have p16 : (1 : ℝ) ≤ (q : ℝ) ^ 16 := one_le_pow₀ (by linarith)
  have p1618 : (q : ℝ) ^ 16 ≤ (q : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p1420 : 100 * (q : ℝ) ^ 18 ≤ (q : ℝ) ^ 20 := by nlinarith [pow_pos hq0 18, pow_pos hq0 19]
  have p1618' : 100 * (q : ℝ) ^ 16 ≤ (q : ℝ) ^ 18 := by nlinarith [pow_pos hq0 16, pow_pos hq0 17]
  have p1216 : (q : ℝ) ^ 4 * (q : ℝ) ^ 12 = (q : ℝ) ^ 16 := by ring
  have hC1 : 3000 ≤ bigC z := by unfold bigC; nlinarith
  have hCz : 3000 * (z : ℝ) ≤ bigC z := by unfold bigC; nlinarith
  -- counting in the thinned set
  have ge := fun (s : Finset ℤ) (hs : #s ≤ 3) (hsN : s ⊆ Icc (-(2 * N)) (2 * N))
      (hsg : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → g < |e - e'|) (a b : ℤ) (ha : 0 ≤ a) (hb : b ≤ 2 * N)
      (m : ℕ) (hm : #s = m) (hD : (q : ℝ) ^ (2 * m) * (q : ℝ) ^ 12 ≤ b - a + 1) ↦
    core_ge hA hg hgN Z h.cardZ (by nlinarith) hs hsN hsg ha hb hm hD
  have pairsep : ∀ x y : ℤ, g < |x - y| → ∀ e ∈ ({x, y} : Finset ℤ), ∀ e' ∈ ({x, y} : Finset ℤ),
      e ≠ e' → g < |e - e'| := by
    intro x y hxy e he e' he' hne
    simp only [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact absurd rfl hne
    · exact hxy
    · rwa [abs_sub_comm]
    · exact absurd rfl hne
  have card2 : ∀ x y : ℤ, g < |x - y| → #({x, y} : Finset ℤ) = 2 := fun x y hxy ↦
    card_pair fun he ↦ by rw [he, sub_self, abs_zero] at hxy; omega
  have cardPart := card_part hA hN hq1
  have card1 : ∀ P : Finset ℤ, P = X ∨ P = Y → (#P : ℝ) ≤ 505 * (q : ℝ) ^ 18 := fun P hP ↦ by
    have h1 : P ⊆ part A N ∪ Ex := by
      rcases hP with rfl | rfl
      · exact subset_union_left.trans h.cover
      · exact subset_union_right.trans h.cover
    have h2 : (#P : ℝ) ≤ #(part A N) + #Ex := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    linarith [h.cardEx]
  -- rows
  have rowge : ∀ d a b : ℤ, 0 ≤ a → b ≤ N - 1 → N ≤ a + d → b + d ≤ 2 * N - 1 → g < d → d ≤ 2 * N →
      (q : ℝ) ^ 16 ≤ b - a + 1 → (b - a + 1 : ℝ) / (2 * (q : ℝ) ^ 4) ≤ #(row X Y d) := by
    intro d a b ha hb hd hd' hgd hdN hl
    have hsep : g < |0 - d| := by rw [zero_sub, abs_neg, abs_of_pos (by omega)]; exact hgd
    have h1 := ge {0, d} (card_le_two.trans (by norm_num)) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_Icc.2 (by omega)) (pairsep 0 d hsep) a b ha (by omega) 2
      (card2 0 d hsep) (by norm_num only; rw [p1216]; exact hl)
    refine h1.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun i ↦ (i, i + d)) (fun i hi ↦ ?_)
      fun x _ y _ hxy ↦ (Prod.ext_iff.1 hxy).1))
    obtain ⟨h2, h3⟩ := mem_filter.1 hi
    have h4 := h3 0 (by simp)
    rw [add_zero] at h4
    have h5 := h3 d (by simp)
    have h6 := mem_Icc.1 h2
    exact mem_filter.2 ⟨mem_product.2 ⟨h.coreX _ h4 (by dsimp only; omega) (by dsimp only; omega),
      h.allY _ (core_sub h5) (by dsimp only; omega) (by dsimp only; omega)⟩, by simp⟩
  have fewc : ∀ P Q : Finset ℤ, (P = X ∨ P = Y) → (Q = X ∨ Q = Y) → ∀ σ b : ℤ, (σ = 1 ∨ σ = -1) →
      ¬(P = Q ∧ σ = 1 ∧ b = 0) → (#(P.filter fun a ↦ σ * a + b ∈ Q) : ℝ) ≤ bigC z * (q : ℝ) ^ 16 :=
    fun P Q hP hQ σ b hσ hb ↦ (h.few hA hN hq1 hP hQ hσ hb).trans (by gcongr; linarith)
  have hmB : ∀ i : ℤ, i ∈ Y.image (fun y ↦ y - N) ↔ i + N ∈ Y := fun i ↦ by
    rw [mem_image]
    exact ⟨fun ⟨y, hy, he⟩ ↦ by rwa [← he, sub_add_cancel], fun hi ↦ ⟨i + N, hi, by ring⟩⟩
  refine ⟨hN, h.subX, h.subY, union_subset (h.subY.trans (Icc_subset_Icc (by omega) le_rfl))
    (h.subH₀.trans (Icc_subset_Icc le_rfl (by omega))), hg, by linarith, fun u hu ↦ ?_, ?_, ?_, ?_, ?_,
    fewc, fun P hP σ b hσ hb hb' ↦ h.fewH hA hN hq1 hP hσ hb hb'⟩
  · have h1 := h.absU u hu
    have h2 : |(u : ℝ)| ≤ z := by exact_mod_cast h1
    linarith
  · -- `GapDense`
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h.subX.trans (Icc_subset_Icc (by omega) le_rfl)
    · intro i hi
      have := mem_Icc.1 (h.subY ((hmB i).1 hi))
      exact mem_Icc.2 (by omega)
    · rw [r1]
      have := card1 X (.inl rfl)
      nlinarith [pow_pos hq0 18]
    · rw [r1, card_image_of_injective _ (sub_left_injective)]
      have := card1 Y (.inr rfl)
      nlinarith [pow_pos hq0 18]
    · intro p l hp hpl hl
      have hl' : 2 * (q : ℝ) ^ 20 ≤ l := by
        have : (N : ℝ) ≤ 100 * l := by exact_mod_cast hl
        linarith
      have h1 := ge {0} (by simp) (singleton_subset_iff.2 (mem_Icc.2 (by omega))) (by simp) p
        (p + l - 1) hp (by omega) 1 (by simp) (by
          push_cast
          have : (q : ℝ) ^ (2 * 1) * (q : ℝ) ^ 12 ≤ (q : ℝ) ^ 20 := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith [pow_pos hq0 20])
      push_cast at h1
      rw [r1]
      have h2 : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 18) ≤ ((p : ℝ) + l - 1 - p + 1) / (2 * (q : ℝ) ^ (2 * 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 18) * (2 * (q : ℝ) ^ (2 * 1)) =
          2 / 5 * (q : ℝ) ^ 20 := by ring
        rw [this]; linarith [pow_pos hq0 20]
      refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      have h5 := h4 0 (by simp)
      rw [add_zero] at h5
      have h6 := mem_Icc.1 h3
      exact mem_filter.2 ⟨h.coreX _ h5 (by omega) (by omega), by omega⟩
    · intro p l hp hpl hl
      have hl' : 2 * (q : ℝ) ^ 20 ≤ l := by
        have : (N : ℝ) ≤ 100 * l := by exact_mod_cast hl
        linarith
      have h1 := ge {N} (by simp) (singleton_subset_iff.2 (mem_Icc.2 (by omega))) (by simp) p
        (p + l - 1) hp (by omega) 1 (by simp) (by
          push_cast
          have : (q : ℝ) ^ (2 * 1) * (q : ℝ) ^ 12 ≤ (q : ℝ) ^ 20 := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith [pow_pos hq0 20])
      push_cast at h1
      rw [r1]
      have h2 : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 18) ≤ ((p : ℝ) + l - 1 - p + 1) / (2 * (q : ℝ) ^ (2 * 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 18) * (2 * (q : ℝ) ^ (2 * 1)) =
          2 / 5 * (q : ℝ) ^ 20 := by ring
        rw [this]; linarith [pow_pos hq0 20]
      refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      have h5 := h4 N (by simp)
      have h6 := mem_Icc.1 h3
      exact mem_filter.2 ⟨(hmB i).2 (h.allY _ (core_sub h5) (by omega) (by omega)), by omega⟩
    · intro x hx
      have h1 := fewc X X (.inl rfl) (.inl rfl) 1 x (.inl rfl) fun h ↦ hx h.2.2
      simp only [one_mul] at h1
      rw [r2]
      have : 0 ≤ bigC z * (q : ℝ) ^ 16 := by positivity
      linarith
    · intro x hx
      have h1 := fewc Y Y (.inr rfl) (.inr rfl) 1 x (.inl rfl) fun h ↦ hx h.2.2
      rw [r2]
      have h2 : #((Y.image fun y ↦ y - N).filter fun i ↦ i + x ∈ Y.image fun y ↦ y - N) ≤
          #(Y.filter fun a ↦ 1 * a + x ∈ Y) := by
        refine card_le_card_of_injOn (· + N) (fun i hi ↦ ?_) fun x _ y _ h ↦ add_right_cancel h
        obtain ⟨h3, h4⟩ := mem_filter.1 hi
        refine mem_filter.2 ⟨(hmB i).1 h3, ?_⟩
        dsimp only
        rw [show 1 * (i + N) + x = i + x + N by ring]
        exact (hmB _).1 h4
      refine (Nat.cast_le.2 h2).trans ?_
      have : 0 ≤ bigC z * (q : ℝ) ^ 16 := by positivity
      linarith
    · intro x hgx hx
      have hsep : g < |0 - x| := by rwa [zero_sub, abs_neg]
      have hx' := abs_le.1 (le_refl |x|)
      have hx2 : 2 * |(x : ℝ)| ≤ N := by exact_mod_cast hx
      have hlen : (N : ℝ) - |(x : ℝ)| = ((min (N - 1) (N - 1 - x) : ℤ) : ℝ) - ((max 0 (-x) : ℤ) : ℝ) + 1 := by
        have : N - |x| = min (N - 1) (N - 1 - x) - max 0 (-x) + 1 := by
          rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
        exact_mod_cast this
      have h1 := ge {0, x} (card_le_two.trans (by norm_num)) (by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_Icc.2 (by omega)) (pairsep 0 x hsep)
        (max 0 (-x)) (min (N - 1) (N - 1 - x)) (le_max_left _ _) (by omega) 2 (card2 0 x hsep) (by
          norm_num only
          rw [p1216, ← hlen]
          linarith)
      rw [← hlen] at h1
      rw [r2]
      have h2 : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 16) ≤ (N - |(x : ℝ)|) / (2 * (q : ℝ) ^ (2 * 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 16) * (2 * (q : ℝ) ^ (2 * 2)) =
          2 / 5 * (q : ℝ) ^ 20 := by ring
        rw [this]; linarith [pow_pos hq0 20]
      refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      have h5 := h4 0 (by simp)
      rw [add_zero] at h5
      have h6 := h4 x (by simp)
      have h7 := mem_Icc.1 h3
      exact mem_filter.2 ⟨h.coreX _ h5 (by omega) (by omega), h.coreX _ h6 (by omega) (by omega)⟩
    · intro x hgx hx
      have hsep : g < |N - (N + x)| := by rwa [show N - (N + x) = -x by ring, abs_neg]
      have hx' := abs_le.1 (le_refl |x|)
      have hx2 : 2 * |(x : ℝ)| ≤ N := by exact_mod_cast hx
      have hlen : (N : ℝ) - |(x : ℝ)| = ((min (N - 1) (N - 1 - x) : ℤ) : ℝ) - ((max 0 (-x) : ℤ) : ℝ) + 1 := by
        have : N - |x| = min (N - 1) (N - 1 - x) - max 0 (-x) + 1 := by
          rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
        exact_mod_cast this
      have h1 := ge {N, N + x} (card_le_two.trans (by norm_num)) (by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_Icc.2 (by omega)) (pairsep N (N + x) hsep)
        (max 0 (-x)) (min (N - 1) (N - 1 - x)) (le_max_left _ _) (by omega) 2 (card2 N (N + x) hsep) (by
          norm_num only
          rw [p1216, ← hlen]
          linarith)
      rw [← hlen] at h1
      rw [r2]
      have h2 : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 16) ≤ (N - |(x : ℝ)|) / (2 * (q : ℝ) ^ (2 * 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 16) * (2 * (q : ℝ) ^ (2 * 2)) =
          2 / 5 * (q : ℝ) ^ 20 := by ring
        rw [this]; linarith [pow_pos hq0 20]
      refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      have h5 := h4 N (by simp)
      have h6 := h4 (N + x) (by simp)
      have h7 := mem_Icc.1 h3
      refine mem_filter.2 ⟨(hmB i).2 (h.allY _ (core_sub h5) (by omega) (by omega)), (hmB _).2 ?_⟩
      rw [show i + x + N = i + (N + x) by ring]
      exact h.allY _ (core_sub h6) (by omega) (by omega)
    · intro x y hgx hgy hgxy hx hy hxy
      have hx' := abs_le.1 (le_refl |x|)
      have hy' := abs_le.1 (le_refl |y|)
      have hxy' := abs_le.1 (le_refl |x - y|)
      have hsep : ∀ e ∈ ({0, x, y} : Finset ℤ), ∀ e' ∈ ({0, x, y} : Finset ℤ), e ≠ e' →
          g < |e - e'| := by
        intro e he e' he' hne
        simp only [mem_insert, mem_singleton] at he he'
        rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hne
          | rwa [zero_sub, abs_neg]
          | rwa [sub_zero]
          | assumption
          | rwa [abs_sub_comm]
      have hcard : #({0, x, y} : Finset ℤ) = 3 := by
        refine card_eq_three.2 ⟨0, x, y, ?_, ?_, ?_, rfl⟩
        · rintro rfl; simp at hgx; omega
        · rintro rfl; simp at hgy; omega
        · rintro rfl; simp at hgxy; omega
      set a := max 0 (max (-x) (-y)) with ha
      set b := N - 1 - max 0 (max x y) with hb
      have hlen : (N : ℝ) / 2 ≤ (b : ℝ) - a + 1 := by
        have : N ≤ 2 * (b - a + 1) := by omega
        have : (N : ℝ) ≤ 2 * (b - a + 1) := by exact_mod_cast this
        linarith
      have h1 := ge {0, x, y} (by omega) (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact mem_Icc.2 (by omega)) hsep a b (le_max_left _ _)
        (by omega) 3 hcard (by
          refine le_trans ?_ hlen
          rw [← pow_add, hN']
          norm_num only
          linarith [pow_pos hq0 18])
      rw [r3]
      have h2 : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 14) ≤ ((b : ℝ) - a + 1) / (2 * (q : ℝ) ^ (2 * 3)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 1000 : ℝ) * (200 * (q : ℝ) ^ 14) * (2 * (q : ℝ) ^ (2 * 3)) =
          2 / 5 * (q : ℝ) ^ 20 := by ring
        rw [this]; linarith [pow_pos hq0 20]
      refine h2.trans (h1.trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)))
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      have h5 := h4 0 (by simp)
      rw [add_zero] at h5
      have h6 := h4 x (by simp)
      have h7 := h4 y (by simp)
      have h8 := mem_Icc.1 h3
      exact mem_filter.2 ⟨h.coreX _ h5 (by omega) (by omega), h.coreX _ h6 (by omega) (by omega),
        h.coreX _ h7 (by omega) (by omega)⟩
    · intro d
      have hXY : X ≠ Y := by
        rintro rfl
        have := mem_Icc.1 (h.subY h.top); omega
      have h1 := fewc X Y (.inl rfl) (.inr rfl) 1 (N + d) (.inl rfl) fun h ↦ hXY h.1
      rw [r2]
      have h2 : #((X ×ˢ Y.image fun y ↦ y - N).filter fun z ↦ z.2 - z.1 = d) ≤
          #(X.filter fun a ↦ 1 * a + (N + d) ∈ Y) := by
        refine card_le_card_of_injOn Prod.fst (fun w hw ↦ ?_) fun w hw w' hw' he ↦ ?_
        · obtain ⟨h3, h4⟩ := mem_filter.1 hw
          obtain ⟨h5, h6⟩ := mem_product.1 h3
          refine mem_filter.2 ⟨h5, ?_⟩
          rw [show 1 * w.1 + (N + d) = w.2 + N by linarith]
          exact (hmB _).1 h6
        · have h3 := (mem_filter.1 hw).2
          have h4 := (mem_filter.1 hw').2
          exact Prod.ext he (by omega)
      have h3 : (#((X ×ˢ Y.image fun y ↦ y - N).filter fun z ↦ z.2 - z.1 = d) : ℝ) ≤
          #(X.filter fun a ↦ 1 * a + (N + d) ∈ Y) := by exact_mod_cast h2
      have : 0 ≤ bigC z * (q : ℝ) ^ 16 := by positivity
      linarith
  · have h1 : (#(Y ∪ H₀) : ℝ) ≤ #Y + #H₀ := by exact_mod_cast card_union_le _ _
    have h2 := card1 Y (.inr rfl)
    have h3 := h.cardH₀
    have : (505 + z) * (q : ℝ) ^ 18 ≤ bigC z * (q : ℝ) ^ 18 := by gcongr; unfold bigC; linarith
    linarith
  · -- long rows
    intro d hd hd'
    have e1 : (N : ℝ) ≤ 1000 * d := by exact_mod_cast hd
    have e2 : (N : ℝ) ≤ 1000 * (2 * N - d) := by exact_mod_cast hd'
    have hlen : min (d : ℝ) (2 * N - d) - 1 ≤ ((min (N - 1) (2 * N - 1 - d) : ℤ) : ℝ) - ((max 0 (N - d) : ℤ) : ℝ) + 1 := by
      have : min d (2 * N - d) - 1 ≤ min (N - 1) (2 * N - 1 - d) - max 0 (N - d) + 1 := by omega
      exact_mod_cast this
    have hmin : (q : ℝ) ^ 20 / 5 ≤ min (d : ℝ) (2 * N - d) := le_min (by linarith) (by linarith)
    have hgd : g < d := by
      have : (g : ℝ) < d := by
        have : (q : ℝ) ≤ (q : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
        nlinarith [pow_pos hq0 16, min_le_left (d : ℝ) (2 * N - d)]
      exact_mod_cast this
    have h1 := rowge d (max 0 (N - d)) (min (N - 1) (2 * N - 1 - d)) (le_max_left _ _)
      (min_le_left _ _) (by omega) (by omega) hgd (by omega) (by linarith)
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    have : (1 / 1000 : ℝ) * (q : ℝ) ^ 16 * (2 * (q : ℝ) ^ 4) = 1 / 500 * (q : ℝ) ^ 20 := by ring
    rw [this]; linarith
  · -- no row is empty
    intro d hd hdH
    have hd' := mem_Icc.1 hd
    set Q : ℤ := (q : ℤ) ^ 16 with hQ
    have hQR : (Q : ℝ) = (q : ℝ) ^ 16 := by rw [hQ]; push_cast; ring
    have hQz : (z : ℤ) ≤ Q := hzq.trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
    have hQN : 100 * Q ≤ N := by
      have : (100 * Q : ℝ) ≤ N := by rw [hQR, hN']; linarith [pow_pos hq0 18]
      exact_mod_cast this
    have hQ1 : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast hq1)
    by_cases h1 : d ≤ 2 * Q
    · refine ⟨(N - 1, N - 1 + d), mem_filter.2 ⟨mem_product.2 ⟨h.top, h.startY _ ?_ ?_⟩, by simp⟩⟩ <;>
        dsimp only <;> omega
    by_cases h2 : 2 * N - 1 - 2 * Q ≤ d
    · exact absurd (mem_union_left _ (h.endY d h2 hd'.2)) hdH
    · have hlen : Q ≤ min (N - 1) (2 * N - 1 - d) - max 0 (N - d) + 1 := by omega
      have hlen' : (q : ℝ) ^ 16 ≤ ((min (N - 1) (2 * N - 1 - d) : ℤ) : ℝ) - ((max 0 (N - d) : ℤ) : ℝ) + 1 := by
        rw [← hQR]; exact_mod_cast hlen
      have h3 := rowge d (max 0 (N - d)) (min (N - 1) (2 * N - 1 - d)) (le_max_left _ _)
        (min_le_left _ _) (by omega) (by omega) (by omega) (by omega) hlen'
      have h4 : (0 : ℝ) < #(row X Y d) := lt_of_lt_of_le (by
        have : 0 < ((min (N - 1) (2 * N - 1 - d) : ℤ) : ℝ) - ((max 0 (N - d) : ℤ) : ℝ) + 1 := by linarith
        positivity) h3
      exact card_pos.1 (by exact_mod_cast h4)

end SlaterSeq
