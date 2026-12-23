/-
A set of integers all of whose pattern counts are close to their means.
-/
import LeanProofs.SlaterSeq.Pattern

namespace SlaterSeq

open Finset Classical

/-- Union bound over a family of patterns. -/
lemma exists_colour : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → ∀ N : ℤ, N = 200 * (q : ℤ) ^ 20 →
    ∀ {κ : Type} (J : Finset κ) (I : κ → Finset ℤ) (φ : κ → ℤ → Finset ℤ) (m : κ → ℕ),
      (∀ j ∈ J, (∀ i ∈ I j, φ j i ⊆ base N) ∧ (∀ i ∈ I j, #(φ j i) = m j) ∧
        ∀ v, #((I j).filter fun i ↦ v ∈ φ j i) ≤ 4) →
      (#J : ℝ) ≤ (1000 * (q : ℝ) ^ 20) ^ 14 →
      ∃ ω : Colour N q, ∀ j ∈ J, |(cnt (I j) (φ j) ω : ℝ) - #(I j) / (q : ℝ) ^ (2 * m j)| ≤
        (q : ℝ) ^ 11 := by
  obtain ⟨q₁, h₁⟩ := log_small 14 (δ := 1) one_pos
  refine ⟨max q₁ 140000, by omega, fun q hq N hN κ J I φ m hJ hJc ↦ ?_⟩
  have hq1 : q₁ ≤ q := (le_max_left _ _).trans hq
  have hq2 : 140000 ≤ q := (le_max_right _ _).trans hq
  have hq2' : (140000 : ℝ) ≤ q := by exact_mod_cast hq2
  have hz : 0 < q ^ 2 := by positivity
  haveI : Nonempty (Colour N q) := ⟨fun _ ↦ ⟨0, hz⟩⟩
  have hΩ : (0 : ℝ) < Fintype.card (Colour N q) := by exact_mod_cast Fintype.card_pos
  by_contra! hcon
  have h2 : (univ : Finset (Colour N q)) ⊆ J.biUnion fun j ↦
      {ω : Colour N q | (q : ℝ) ^ 11 ≤ |(cnt (I j) (φ j) ω : ℝ) - #(I j) / (q : ℝ) ^ (2 * m j)|} := by
    intro ω _
    obtain ⟨j, hj, h⟩ := hcon ω
    exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, h.le⟩⟩
  have h3 : (Fintype.card (Colour N q) : ℝ) ≤ ∑ j ∈ J,
      2 * Real.exp (-((q : ℝ) ^ 2 / 70000)) * Fintype.card (Colour N q) := by
    refine le_trans ?_ (sum_le_sum fun j hj ↦ card_cnt_dev hN (by omega) (I j) (φ j)
      (hJ j hj).1 (hJ j hj).2.1 (hJ j hj).2.2)
    rw [← card_univ]
    exact_mod_cast (card_le_card h2).trans card_biUnion_le
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 : (1000 * (q : ℝ) ^ 20) ^ 14 = Real.exp (14 * Real.log (1000 * (q : ℝ) ^ 20)) := by
    have h0 : (0 : ℝ) < 1000 * (q : ℝ) ^ 20 := by
      have : (0 : ℝ) < q := by linarith
      positivity
    have := Real.exp_nat_mul (Real.log (1000 * (q : ℝ) ^ 20)) 14
    rw [Real.exp_log h0] at this
    rw [← this]; norm_num
  have h5 : (#J : ℝ) * (2 * Real.exp (-((q : ℝ) ^ 2 / 70000))) < 1 := by
    calc _ ≤ Real.exp (1 * q) * (2 * Real.exp (-((q : ℝ) ^ 2 / 70000))) := by
            gcongr
            exact hJc.trans (h4 ▸ Real.exp_le_exp.2 (h₁ q hq1))
      _ = 2 * Real.exp (1 * q - (q : ℝ) ^ 2 / 70000) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-1) := by
            gcongr
            nlinarith
      _ < 1 := by
            have := Real.exp_one_gt_d9
            rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
            linarith
  nlinarith

/-- **The random set.** All counts of shift patterns with at most four entries, and of pairs with a
given sum, are within `q ^ 11` of what one expects of a set of density `1 / q²`. -/
structure Even4 (A : Finset ℤ) (N : ℤ) (q : ℕ) : Prop where
  shift : ∀ s : Finset ℤ, #s ≤ 4 → s ⊆ Icc (-(3 * N)) (3 * N) → ∀ a b : ℤ, 0 ≤ a → b ≤ 2 * N →
    |(#((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ A) : ℝ) - #(Icc a b) / (q : ℝ) ^ (2 * #s)| ≤
      (q : ℝ) ^ 11
  sum : ∀ t a b : ℤ, 0 ≤ t → t ≤ 4 * N → 0 ≤ a → b ≤ 2 * N → (∀ i ∈ Icc a b, 2 * i ≠ t) →
    |(#((Icc a b).filter fun i ↦ i ∈ A ∧ t - i ∈ A) : ℝ) - #(Icc a b) / (q : ℝ) ^ 4| ≤ (q : ℝ) ^ 11

theorem exists_even4 : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → ∀ N : ℤ, N = 200 * (q : ℤ) ^ 20 →
    ∃ A : Finset ℤ, Even4 A N q := by
  obtain ⟨q₀, hq₀, h⟩ := exists_colour
  refine ⟨q₀, hq₀, fun q hq N hN ↦ ?_⟩
  have hq1 : 1 ≤ q := hq₀.trans hq
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hN1 : 200 ≤ N := by
    have : (1 : ℤ) ≤ (q : ℤ) ^ 20 := one_le_pow₀ (by exact_mod_cast hq1)
    omega
  let Z := Icc (-(4 * N)) (4 * N)
  let S4 : Finset (Finset ℤ) := insert ∅ ((univ : Finset (Fin 4 → Z)).image
    fun f ↦ univ.image fun i ↦ (f i : ℤ))
  let φ : Bool × Finset ℤ × ℤ × ℤ → ℤ → Finset ℤ := fun p i ↦
    if p.1 then p.2.1.image (i + ·) else insert i (p.2.1.image (· - i))
  let m : Bool × Finset ℤ × ℤ × ℤ → ℕ := fun p ↦ if p.1 then #p.2.1 else 2
  let I : Bool × Finset ℤ × ℤ × ℤ → Finset ℤ := fun p ↦ Icc p.2.2.1 p.2.2.2
  let J₀ : Finset (Bool × Finset ℤ × ℤ × ℤ) :=
    univ ×ˢ S4 ×ˢ (Icc 0 (2 * N)) ×ˢ (Icc 0 (2 * N))
  let J := J₀.filter fun p ↦ (∀ i ∈ I p, φ p i ⊆ base N) ∧ (∀ i ∈ I p, #(φ p i) = m p) ∧
        ∀ v, #((I p).filter fun i ↦ v ∈ φ p i) ≤ 4
  have hS4 : ∀ s : Finset ℤ, #s ≤ 4 → s ⊆ Z → s ∈ S4 := by
    intro s hs hsZ
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.2 ?_)
      obtain ⟨x, hx⟩ := hne
      let e := s.equivFin
      refine ⟨fun i ↦ if h : (i : ℕ) < #s then ⟨e.symm ⟨i, h⟩, hsZ (e.symm ⟨i, h⟩).2⟩ else ⟨x, hsZ hx⟩,
        mem_univ _, ?_⟩
      ext y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        split_ifs with h
        · exact (e.symm ⟨i, h⟩).2
        · exact hx
      · intro hy
        have h1 := (e ⟨y, hy⟩).2
        refine ⟨⟨e ⟨y, hy⟩, by omega⟩, ?_⟩
        rw [dite_eq_left h1]
        simp
  have hZc : #Z ≤ 2 * (1000 * q ^ 20) := by
    have : (#Z : ℤ) ≤ 2 * (1000 * (q : ℤ) ^ 20) := by
      rw [Int.card_Icc]; rw [hN] at hN1 ⊢; omega
    exact_mod_cast this
  have hIc : #(Icc 0 (2 * N)) ≤ 1000 * q ^ 20 := by
    have : (#(Icc 0 (2 * N)) : ℤ) ≤ 1000 * (q : ℤ) ^ 20 := by
      rw [Int.card_Icc]; rw [hN] at hN1 ⊢; omega
    exact_mod_cast this
  have hJ : (#J : ℝ) ≤ (1000 * (q : ℝ) ^ 20) ^ 14 := by
    set M := 1000 * q ^ 20 with hM
    have hM1 : 1000 ≤ M := by have : 1 ≤ q ^ 20 := Nat.one_le_pow _ _ hq1; omega
    have h1 : #S4 ≤ (2 * M) ^ 4 + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      exact Nat.pow_le_pow_left hZc _
    have h2 : #J ≤ 2 * (((2 * M) ^ 4 + 1) * (M * M)) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_product, card_product, card_univ, Fintype.card_bool]
      gcongr
    have h3 : 2 * (((2 * M) ^ 4 + 1) * (M * M)) ≤ M ^ 14 := by
      have h4 : (2 * M) ^ 4 + 1 ≤ 17 * M ^ 4 := by
        have : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
        have h6 : (2 * M) ^ 4 = 16 * M ^ 4 := by ring
        omega
      calc _ ≤ 2 * ((17 * M ^ 4) * (M * M)) := by gcongr
        _ = 34 * M ^ 6 := by ring
        _ ≤ M ^ 8 * M ^ 6 := by
              gcongr
              calc 34 ≤ M ^ 1 := by rw [pow_one]; omega
                _ ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = M ^ 14 := by ring
    have h5 : (#J : ℝ) ≤ (M : ℝ) ^ 14 := by exact_mod_cast h2.trans h3
    rw [hM] at h5
    push_cast at h5
    exact h5
  obtain ⟨ω, hω⟩ := h q hq N hN J I φ m (fun j hj ↦ (mem_filter.1 hj).2) hJ
  have hbase : ∀ v, v ∈ base N ↔ -(5 * N) ≤ v ∧ v ≤ 5 * N := fun v ↦ mem_Icc
  refine ⟨chosen ω, ⟨fun s hs hsI a b ha hb ↦ ?_, fun t a b ht ht' ha hb hne ↦ ?_⟩⟩
  · by_cases hab : a ≤ b
    · have hsub : s ⊆ Z := hsI.trans (Icc_subset_Icc (by omega) (by omega))
      have h1 := hω (true, s, a, b) (mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_product.2
        ⟨hS4 s hs hsub, mem_product.2 ⟨mem_Icc.2 ⟨ha, by dsimp only; omega⟩,
          mem_Icc.2 ⟨by dsimp only; omega, hb⟩⟩⟩⟩, ?_, ?_, ?_⟩)
      · have h2 : #((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ chosen ω) =
            cnt (I (true, s, a, b)) (φ (true, s, a, b)) ω := by
          unfold cnt
          congr 1
          refine filter_congr fun i _ ↦ ?_
          simp only [φ, if_true, image_subset_iff]
        rw [h2]; exact h1
      · intro i hi v hv
        simp only [φ, if_true, mem_image] at hv
        obtain ⟨e, he, rfl⟩ := hv
        have h2 := mem_Icc.1 (hsI he)
        have h3 := mem_Icc.1 hi
        dsimp only at h3
        rw [hbase]; omega
      · intro i _
        simp only [φ, m, if_true]
        exact card_image_of_injective _ (add_right_injective i)
      · intro v
        refine (card_le_card (t := s.image (v - ·)) fun i hi ↦ ?_).trans (card_image_le.trans hs)
        obtain ⟨-, hi⟩ := mem_filter.1 hi
        simp only [φ, if_true, mem_image] at hi
        obtain ⟨e, he, rfl⟩ := hi
        exact mem_image.2 ⟨e, he, by ring⟩
    · rw [Icc_eq_empty hab]; simp
  · by_cases hab : a ≤ b
    · have h1 := hω (false, {t}, a, b) (mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_product.2
        ⟨hS4 {t} (by simp) (singleton_subset_iff.2 (mem_Icc.2 ⟨by omega, ht'⟩)), mem_product.2
          ⟨mem_Icc.2 ⟨ha, by dsimp only; omega⟩, mem_Icc.2 ⟨by dsimp only; omega, hb⟩⟩⟩⟩, ?_, ?_, ?_⟩)
      · have h2 : #((Icc a b).filter fun i ↦ i ∈ chosen ω ∧ t - i ∈ chosen ω) =
            cnt (I (false, {t}, a, b)) (φ (false, {t}, a, b)) ω := by
          unfold cnt
          congr 1
          refine filter_congr fun i _ ↦ ?_
          simp [φ, insert_subset_iff]
        rw [h2]; exact h1
      · intro i hi v hv
        have h3 := mem_Icc.1 hi
        dsimp only at h3
        simp only [φ, Bool.false_eq_true, if_false, image_singleton, mem_insert, mem_singleton] at hv
        rw [hbase]
        rcases hv with rfl | rfl <;> omega
      · intro i hi
        simp only [φ, m, Bool.false_eq_true, if_false, image_singleton]
        refine card_pair fun h ↦ hne i hi (by omega)
      · intro v
        refine (card_le_card (t := {v, t - v}) fun i hi ↦ ?_).trans (card_le_two.trans (by norm_num))
        obtain ⟨-, hi⟩ := mem_filter.1 hi
        simp only [φ, Bool.false_eq_true, if_false, image_singleton, mem_insert, mem_singleton] at hi ⊢
        rcases hi with rfl | rfl
        · exact .inl rfl
        · right; ring
    · rw [Icc_eq_empty hab]; simp

end SlaterSeq
