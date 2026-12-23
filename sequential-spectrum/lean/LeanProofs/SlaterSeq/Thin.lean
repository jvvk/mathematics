/-
Lemma 3.1, the counts: thinning the random set, and upper bounds for all two-entry patterns.
-/
import LeanProofs.SlaterSeq.PatternAll

namespace SlaterSeq

open Finset Classical

/-- The elements of `A` with no other element of `A` within distance `g`, outside `Z`. -/
noncomputable def core (A : Finset ℤ) (g : ℤ) (Z : Finset ℤ) : Finset ℤ :=
  A.filter fun i ↦ (∀ h : ℤ, h ≠ 0 → |h| ≤ g → i + h ∉ A) ∧ i ∉ Z

lemma core_sub {A : Finset ℤ} {g : ℤ} {Z : Finset ℤ} : core A g Z ⊆ A := filter_subset _ _

lemma core_far {A : Finset ℤ} {g : ℤ} {Z : Finset ℤ} {x y : ℤ} (hx : x ∈ core A g Z)
    (hy : y ∈ core A g Z) (hne : x ≠ y) : g < |x - y| := by
  by_contra! h
  refine (mem_filter.1 hx).2.1 (y - x) (sub_ne_zero.2 hne.symm) (by rwa [abs_sub_comm]) ?_
  rw [add_sub_cancel]
  exact core_sub hy

variable {A : Finset ℤ} {N : ℤ} {q : ℕ}

/-- **Lower bounds after thinning.** A pattern of at most three shifts, pairwise more than `g` apart,
occurs in the thinned set at least half as often as expected. -/
lemma core_ge (h : Even4 A N q) {g : ℤ} {z : ℕ} (hg : 0 ≤ g) (hgN : g ≤ N) (Z : Finset ℤ) (hZ : #Z ≤ z)
    (hq : 100 * ((g : ℝ) + z + 1) ≤ q) {s : Finset ℤ} (hs : #s ≤ 3)
    (hsN : s ⊆ Icc (-(2 * N)) (2 * N)) (hsg : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → g < |e - e'|)
    {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 2 * N) {m : ℕ} (hm : #s = m)
    (hD : (q : ℝ) ^ (2 * m) * (q : ℝ) ^ 12 ≤ b - a + 1) :
    (b - a + 1 : ℝ) / (2 * (q : ℝ) ^ (2 * m)) ≤
      #((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ core A g Z) := by
  subst hm
  have hg' : (0 : ℝ) ≤ g := by exact_mod_cast hg
  have hz' : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hq100 : (100 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hab : a ≤ b + 1 := by
    have : (0 : ℝ) ≤ b - a + 1 := le_trans (by positivity) hD
    have : (a : ℝ) ≤ b + 1 := by linarith
    exact_mod_cast this
  have hI : (#(Icc a b) : ℝ) = b - a + 1 := by
    have : (#(Icc a b) : ℤ) = b - a + 1 := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  set D : ℝ := (b - a + 1 : ℝ) / (q : ℝ) ^ (2 * #s) with hDdef
  have hD12 : (q : ℝ) ^ 12 ≤ D := by rw [hDdef, le_div_iff₀ (by positivity)]; linarith
  let G : Finset ℤ := (Icc (-g) g).erase 0
  have hG : (#G : ℝ) = 2 * g := by
    have h1 : (0 : ℤ) ∈ Icc (-g) g := mem_Icc.2 (by omega)
    have h2 : (#G : ℤ) = 2 * g := by
      have := card_erase_add_one h1
      have h3 : (#(Icc (-g) g) : ℤ) = 2 * g + 1 := by rw [Int.card_Icc]; omega
      change (#((Icc (-g) g).erase 0) : ℤ) = _
      omega
    exact_mod_cast h2
  let P : Finset ℤ → Finset ℤ := fun s ↦ (Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ A
  have hsub : P s ⊆ ((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ core A g Z) ∪
      (((s ×ˢ G).biUnion fun p ↦ P (insert (p.1 + p.2) s)) ∪
        s.biUnion fun e ↦ (Icc a b).filter fun i ↦ i + e ∈ Z) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    by_cases hc : ∀ e ∈ s, i + e ∈ core A g Z
    · exact mem_union_left _ (mem_filter.2 ⟨hi1, hc⟩)
    · push Not at hc
      obtain ⟨e, he, hc⟩ := hc
      refine mem_union_right _ ?_
      by_cases hZe : i + e ∈ Z
      · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨hi1, hZe⟩⟩)
      · have h1 : ¬ ∀ h : ℤ, h ≠ 0 → |h| ≤ g → i + e + h ∉ A := fun h1 ↦
          hc (mem_filter.2 ⟨hi2 e he, h1, hZe⟩)
        push Not at h1
        obtain ⟨h, h0, hhg, hA⟩ := h1
        refine mem_union_left _ (mem_biUnion.2 ⟨(e, h), mem_product.2 ⟨he, mem_erase.2
          ⟨h0, mem_Icc.2 (abs_le.1 hhg)⟩⟩, mem_filter.2 ⟨hi1, fun e' he' ↦ ?_⟩⟩)
        rcases mem_insert.1 he' with rfl | he'
        · rwa [← add_assoc]
        · exact hi2 e' he'
  have h1 : (#(P s) : ℝ) ≤ #((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ core A g Z) +
      (∑ p ∈ s ×ˢ G, (#(P (insert (p.1 + p.2) s)) : ℝ) +
        ∑ e ∈ s, (#((Icc a b).filter fun i ↦ i + e ∈ Z) : ℝ)) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)) _))
    exact_mod_cast this
  have h2 : D - (q : ℝ) ^ 11 ≤ #(P s) := by
    have := (abs_le.1 (h.shift s (by omega) (hsN.trans (Icc_subset_Icc (by omega) (by omega)))
      a b ha hb)).1
    rw [hI] at this
    linarith
  have h3 : ∀ p ∈ s ×ˢ G, (#(P (insert (p.1 + p.2) s)) : ℝ) ≤ D / (q : ℝ) ^ 2 + (q : ℝ) ^ 11 := by
    rintro ⟨e, x⟩ hp
    obtain ⟨he, hx⟩ := mem_product.1 hp
    obtain ⟨hx0, hx1⟩ := mem_erase.1 hx
    have hx2 := mem_Icc.1 hx1
    dsimp only at he hx0 hx2 ⊢
    have hnot : e + x ∉ s := fun hin ↦ by
      have h4 := hsg (e + x) hin e he (by omega)
      rw [add_sub_cancel_left] at h4
      have : |x| ≤ g := abs_le.2 hx2
      omega
    have h5 := mem_Icc.1 (hsN he)
    have h6 := (abs_le.1 (h.shift (insert (e + x) s) (by rw [card_insert_of_notMem hnot]; omega)
      (insert_subset (mem_Icc.2 (by omega)) (hsN.trans (Icc_subset_Icc (by omega) (by omega))))
      a b ha hb)).2
    rw [hI, card_insert_of_notMem hnot] at h6
    have h7 : (b - a + 1 : ℝ) / (q : ℝ) ^ (2 * (#s + 1)) = D / (q : ℝ) ^ 2 := by
      rw [hDdef, div_div, ← pow_add]; congr 2
    rw [h7] at h6
    linarith
  have h4 : ∀ e ∈ s, (#((Icc a b).filter fun i ↦ i + e ∈ Z) : ℝ) ≤ z := fun e _ ↦ by
    have : #((Icc a b).filter fun i ↦ i + e ∈ Z) ≤ #Z :=
      card_le_card_of_injOn (· + e) (fun i hi ↦ (mem_filter.1 hi).2)
        fun x _ y _ h ↦ add_right_cancel h
    exact_mod_cast this.trans hZ
  have h5 := sum_le_sum h3
  have h6 := sum_le_sum h4
  rw [sum_const, card_product, nsmul_eq_mul] at h5
  rw [sum_const, nsmul_eq_mul] at h6
  push_cast at h5
  rw [hG] at h5
  have hs' : (#s : ℝ) ≤ 3 := by exact_mod_cast hs
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD12
  have h7 : (#s : ℝ) * (2 * g) * (D / (q : ℝ) ^ 2 + (q : ℝ) ^ 11) ≤
      6 * g * (D / (q : ℝ) ^ 2 + (q : ℝ) ^ 11) := by
    have : (#s : ℝ) * (2 * g) ≤ 6 * g := by nlinarith
    gcongr
  have h8 : (#s : ℝ) * z ≤ 3 * z := by gcongr
  have h9 : 100 * (g + z + 1) * (q : ℝ) ^ 11 ≤ D := by
    calc _ ≤ (q : ℝ) * (q : ℝ) ^ 11 := by gcongr
      _ = (q : ℝ) ^ 12 := by ring
      _ ≤ D := hD12
  have h10 : 100 * (g + z + 1) * (D / (q : ℝ) ^ 2) ≤ D := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 100 * (g + z + 1) ≤ (q : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h11 : (1 : ℝ) ≤ (q : ℝ) ^ 11 := one_le_pow₀ (by linarith)
  have h12 : (b - a + 1 : ℝ) / (2 * (q : ℝ) ^ (2 * #s)) = D / 2 := by
    rw [hDdef, div_div]; congr 1; ring
  rw [h12]
  have h13 : 0 ≤ D / (q : ℝ) ^ 2 := by positivity
  have h14 : (z : ℝ) ≤ z * (q : ℝ) ^ 11 := by nlinarith
  have h15 : 0 ≤ (g : ℝ) * (q : ℝ) ^ 11 := by positivity
  have h16 : 0 ≤ (g : ℝ) * (D / (q : ℝ) ^ 2) := by positivity
  have h17 : 0 ≤ (z : ℝ) * (D / (q : ℝ) ^ 2) := by positivity
  have h18 : 0 ≤ (z : ℝ) * (q : ℝ) ^ 11 := by positivity
  nlinarith

/-- Upper bound for a shift pattern. -/
lemma shift_le (h : Even4 A N q) {s : Finset ℤ} (hs : #s ≤ 4) (hsN : s ⊆ Icc (-(3 * N)) (3 * N))
    {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 2 * N) {L : ℝ} (hL : (#(Icc a b) : ℝ) ≤ L) :
    (#((Icc a b).filter fun i ↦ ∀ e ∈ s, i + e ∈ A) : ℝ) ≤ L / (q : ℝ) ^ (2 * #s) + (q : ℝ) ^ 11 := by
  have h1 := (abs_le.1 (h.shift s hs hsN a b ha hb)).2
  have h2 : (#(Icc a b) : ℝ) / (q : ℝ) ^ (2 * #s) ≤ L / (q : ℝ) ^ (2 * #s) := by gcongr
  linarith

/-- The part of `A` in `[0, 2 N]`. -/
noncomputable def part (A : Finset ℤ) (N : ℤ) : Finset ℤ := (Icc 0 (2 * N)).filter fun i ↦ i ∈ A

lemma card_two (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 2 * N) :
    (#(Icc a b) : ℝ) ≤ 401 * (q : ℝ) ^ 20 := by
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ 20 := one_le_pow₀ (by exact_mod_cast hq)
  have : (#(Icc a b) : ℤ) ≤ 401 * (q : ℤ) ^ 20 := by rw [Int.card_Icc]; omega
  exact_mod_cast this

/-- `A` has at most `500 q ^ 18` elements in `[0, 2 N]`. -/
lemma card_part (h : Even4 A N q) (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) :
    (#(part A N) : ℝ) ≤ 500 * (q : ℝ) ^ 18 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 ≤ N := by rw [hN]; positivity
  have h1 := shift_le h (s := {0}) (by simp) (singleton_subset_iff.2 (mem_Icc.2 (by omega)))
    le_rfl (le_refl (2 * N)) (card_two hN hq le_rfl le_rfl)
  simp only [mem_singleton, forall_eq, add_zero, card_singleton] at h1
  have h2 : 401 * (q : ℝ) ^ 20 / (q : ℝ) ^ (2 * 1) = 401 * (q : ℝ) ^ 18 := by field_simp
  have h3 : (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 18 := pow_le_pow_right₀ (by exact_mod_cast hq) (by norm_num)
  rw [h2] at h1
  unfold part
  nlinarith [pow_pos hq0 18]

/-- **Upper bounds for pairs**: `σ a + b` is again in `A` for `O(q ^ 16)` of the `a`. -/
lemma pairs_le (h : Even4 A N q) (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) {σ b : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hb : ¬(σ = 1 ∧ b = 0)) :
    (#((part A N).filter fun a ↦ σ * a + b ∈ part A N) : ℝ) ≤ 1000 * (q : ℝ) ^ 16 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ N := by rw [hN]; positivity
  have e1 : (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 16 := pow_le_pow_right₀ hq1 (by norm_num)
  have e2 : (1 : ℝ) ≤ (q : ℝ) ^ 16 := one_le_pow₀ hq1
  have hpart : ∀ x, x ∈ part A N ↔ (0 ≤ x ∧ x ≤ 2 * N) ∧ x ∈ A := fun x ↦ by
    simp [part]
  rcases hσ with rfl | rfl
  · have hb0 : b ≠ 0 := fun h ↦ hb ⟨rfl, h⟩
    by_cases hbN : |b| ≤ 2 * N
    · have hbN' := abs_le.1 hbN
      have h1 := shift_le h (s := {0, b}) (card_le_two.trans (by norm_num)) (by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_Icc.2 (by omega)
        · rw [mem_singleton.1 hx]; exact mem_Icc.2 (by omega))
        le_rfl (le_refl (2 * N)) (card_two hN hq le_rfl le_rfl)
      rw [card_pair hb0.symm] at h1
      have h2 : 401 * (q : ℝ) ^ 20 / (q : ℝ) ^ (2 * 2) = 401 * (q : ℝ) ^ 16 := by field_simp
      rw [h2] at h1
      have h3 : (#((part A N).filter fun a ↦ 1 * a + b ∈ part A N) : ℝ) ≤
          #((Icc 0 (2 * N)).filter fun i ↦ ∀ e ∈ ({0, b} : Finset ℤ), i + e ∈ A) := by
        refine Nat.cast_le.2 (card_le_card fun x hx ↦ ?_)
        rw [mem_filter, hpart, hpart, one_mul] at hx
        rw [mem_filter, mem_Icc]
        refine ⟨hx.1.1, fun e he ↦ ?_⟩
        rcases mem_insert.1 he with rfl | he
        · rw [add_zero]; exact hx.1.2
        · rw [mem_singleton.1 he]; exact hx.2.2
      linarith
    · have : (part A N).filter (fun a ↦ 1 * a + b ∈ part A N) = ∅ := by
        refine filter_eq_empty_iff.2 fun x hx hx' ↦ hbN (abs_le.2 ?_)
        rw [hpart] at hx hx'
        constructor <;> omega
      rw [this, card_empty, Nat.cast_zero]; positivity
  · by_cases hbN : 0 ≤ b ∧ b ≤ 4 * N
    · have key : ∀ a' b' : ℤ, 0 ≤ a' → b' ≤ 2 * N → (∀ i ∈ Icc a' b', 2 * i ≠ b) →
          (#((Icc a' b').filter fun i ↦ i ∈ A ∧ b - i ∈ A) : ℝ) ≤ 402 * (q : ℝ) ^ 16 := by
        intro a' b' ha' hb' hne
        have h1 := (abs_le.1 (h.sum b a' b' hbN.1 hbN.2 ha' hb' hne)).2
        have h2 : (#(Icc a' b') : ℝ) / (q : ℝ) ^ 4 ≤ 401 * (q : ℝ) ^ 16 := by
          rw [div_le_iff₀ (by positivity)]
          refine (card_two hN hq ha' hb').trans (le_of_eq (by ring))
        linarith
      have h1 := key 0 (min (2 * N) ((b - 1) / 2)) le_rfl (min_le_left _ _) fun i hi ↦ by
        have := mem_Icc.1 hi; omega
      have h2 := key (b / 2 + 1) (2 * N) (by omega) le_rfl fun i hi ↦ by
        have := mem_Icc.1 hi; omega
      have h3 : (part A N).filter (fun a ↦ -1 * a + b ∈ part A N) ⊆
          {b / 2} ∪ (((Icc 0 (min (2 * N) ((b - 1) / 2))).filter fun i ↦ i ∈ A ∧ b - i ∈ A) ∪
            ((Icc (b / 2 + 1) (2 * N)).filter fun i ↦ i ∈ A ∧ b - i ∈ A)) := by
        intro x hx
        rw [mem_filter, hpart, hpart] at hx
        have h4 : b - x ∈ A := by
          have := hx.2.2
          rwa [show -1 * x + b = b - x by ring] at this
        rw [mem_union, mem_union, mem_singleton, mem_filter, mem_filter, mem_Icc, mem_Icc]
        by_cases h5 : x = b / 2
        · exact .inl h5
        · right
          by_cases h6 : x ≤ (b - 1) / 2
          · exact .inl ⟨by omega, hx.1.2, h4⟩
          · exact .inr ⟨by omega, hx.1.2, h4⟩
      have h4 : (#((part A N).filter fun a ↦ -1 * a + b ∈ part A N) : ℝ) ≤ 1 +
          (#((Icc 0 (min (2 * N) ((b - 1) / 2))).filter fun i ↦ i ∈ A ∧ b - i ∈ A) +
            #((Icc (b / 2 + 1) (2 * N)).filter fun i ↦ i ∈ A ∧ b - i ∈ A)) := by
        have := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left
          (card_union_le _ _) _))
        rw [card_singleton] at this
        exact_mod_cast this
      linarith
    · have : (part A N).filter (fun a ↦ -1 * a + b ∈ part A N) = ∅ := by
        refine filter_eq_empty_iff.2 fun x hx hx' ↦ hbN ?_
        rw [hpart] at hx hx'
        constructor <;> omega
      rw [this, card_empty, Nat.cast_zero]; positivity

/-- A short interval contains few elements of `A`. -/
lemma short_le (h : Even4 A N q) (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q) {σ b u v : ℤ} {L : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hL0 : 0 ≤ L) (hL : (v - u + 1 : ℝ) ≤ L * (q : ℝ) ^ 18) :
    (#((part A N).filter fun a ↦ σ * a + b ∈ Icc u v) : ℝ) ≤ (L + 1) * (q : ℝ) ^ 16 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ N := by rw [hN]; positivity
  have e1 : (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 16 := pow_le_pow_right₀ hq1 (by norm_num)
  obtain ⟨u', v', huv, hsub⟩ : ∃ u' v' : ℤ, v' - u' = v - u ∧
      ∀ a, σ * a + b ∈ Icc u v → u' ≤ a ∧ a ≤ v' := by
    rcases hσ with rfl | rfl
    · exact ⟨u - b, v - b, by ring, fun a ha ↦ by have := mem_Icc.1 ha; omega⟩
    · exact ⟨b - v, b - u, by ring, fun a ha ↦ by have := mem_Icc.1 ha; omega⟩
  have hc : (#(Icc (max 0 u') (min (2 * N) v')) : ℝ) ≤ L * (q : ℝ) ^ 18 := by
    rcases le_or_gt (max 0 u') (min (2 * N) v') with h1 | h1
    · refine le_trans ?_ hL
      have : (#(Icc (max 0 u') (min (2 * N) v')) : ℤ) ≤ v - u + 1 := by rw [Int.card_Icc]; omega
      exact_mod_cast this
    · rw [Icc_eq_empty (not_le.2 h1), card_empty, Nat.cast_zero]; positivity
  have h1 := shift_le h (s := {0}) (by simp) (singleton_subset_iff.2 (mem_Icc.2 (by omega)))
    (le_max_left 0 u') (min_le_left (2 * N) v') hc
  simp only [mem_singleton, forall_eq, add_zero, card_singleton] at h1
  have h2 : L * (q : ℝ) ^ 18 / (q : ℝ) ^ (2 * 1) = L * (q : ℝ) ^ 16 := by field_simp
  rw [h2] at h1
  have h3 : (#((part A N).filter fun a ↦ σ * a + b ∈ Icc u v) : ℝ) ≤
      #((Icc (max 0 u') (min (2 * N) v')).filter fun i ↦ i ∈ A) := by
    refine Nat.cast_le.2 (card_le_card fun x hx ↦ ?_)
    obtain ⟨h4, h5⟩ := mem_filter.1 hx
    obtain ⟨h6, h7⟩ := mem_filter.1 h4
    have h8 := hsub x h5
    have h9 := mem_Icc.1 h6
    exact mem_filter.2 ⟨mem_Icc.2 (by omega), h7⟩
  linarith

end SlaterSeq
