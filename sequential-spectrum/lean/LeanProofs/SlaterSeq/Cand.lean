/-
Counting the nearly affine labellings (display (5.1) of the paper), and the product bound for events that
concern different rows.
-/
import LeanProofs.SlaterSeq.Edges
import LeanProofs.SlaterSeq.Random

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- The vertices that do not carry their affine number. -/
noncomputable def bad (X Y : Finset ℤ) (f : ℤ → ℤ) (a b b' : ℤ) : Finset ℤ :=
  (X.filter fun x ↦ f x ≠ a * x + b) ∪ (Y.filter fun y ↦ f y ≠ a * y + b')

lemma bad_sub (X Y : Finset ℤ) (f : ℤ → ℤ) (a b b' : ℤ) : bad X Y f a b b' ⊆ X ∪ Y :=
  union_subset_union (filter_subset _ _) (filter_subset _ _)

lemma aff_bad (X Y : Finset ℤ) (f : ℤ → ℤ) (a b b' : ℤ) : Aff X Y (bad X Y f a b b') f a b b' where
  onX x hx hn := by
    by_contra h; exact hn (mem_union_left _ (mem_filter.2 ⟨hx, h⟩))
  onY y hy hn := by
    by_contra h; exact hn (mem_union_right _ (mem_filter.2 ⟨hy, h⟩))

lemma Aff.bad_sub {M : Finset ℤ} {f : ℤ → ℤ} {a b b' : ℤ} (h : Aff X Y M f a b b') :
    bad X Y f a b b' ⊆ M := by
  intro z hz
  by_contra hn
  rcases mem_union.1 hz with h1 | h1
  · exact (mem_filter.1 h1).2 (h.onX z (mem_filter.1 h1).1 hn)
  · exact (mem_filter.1 h1).2 (h.onY z (mem_filter.1 h1).1 hn)

/-- The range for all entries of a code. -/
noncomputable def box (N : ℤ) : Finset ℤ := Icc (-(12 * N ^ 2)) (12 * N ^ 2)

/-- Codes: slopes and intercepts, and a list of vertices with their numbers. -/
noncomputable def codes (N : ℤ) (s : ℕ) : Finset ((ℤ × ℤ × ℤ) × (Fin s → ℤ × ℤ)) :=
  (box N ×ˢ box N ×ˢ box N) ×ˢ Fintype.piFinset fun _ ↦ box N ×ˢ box N

lemma card_box_le {N : ℤ} (hN : 1 ≤ N) : (#(box N) : ℝ) ≤ (5 * (N : ℝ)) ^ 2 := by
  have h : (#(box N) : ℤ) ≤ (5 * N) ^ 2 := by
    rw [box, Int.card_Icc, Int.toNat_of_nonneg (by nlinarith [sq_nonneg N])]
    nlinarith
  exact_mod_cast h

lemma card_codes_le {N : ℤ} (hN : 1 ≤ N) (s : ℕ) :
    (#(codes N s) : ℝ) ≤ (5 * (N : ℝ)) ^ (6 + 4 * s) := by
  have h := card_box_le hN
  have h0 : (0 : ℝ) ≤ #(box N) := Nat.cast_nonneg _
  rw [codes, card_product, card_product, card_product, Fintype.card_piFinset]
  simp only [card_product, prod_const, card_univ, Fintype.card_fin]
  push_cast
  calc _ ≤ (5 * (N : ℝ)) ^ 2 * ((5 * (N : ℝ)) ^ 2 * (5 * (N : ℝ)) ^ 2) *
        ((5 * (N : ℝ)) ^ 2 * (5 * (N : ℝ)) ^ 2) ^ s := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]

/-- The labelling described by a code. -/
noncomputable def decode (X Y : Finset ℤ) {s : ℕ} (p : (ℤ × ℤ × ℤ) × (Fin s → ℤ × ℤ)) :
    (ℤ → ℤ) × ℤ × ℤ × ℤ :=
  (fun z ↦ if z ∈ X ∪ Y then
      if h : ∃ i, (p.2 i).1 = z then (p.2 h.choose).2
      else if z ∈ X then p.1.1 * z + p.1.2.1 else p.1.1 * z + p.1.2.2
    else 0, p.1)

/-- The nearly affine labellings with at most `s` exceptions, with their parameters. -/
noncomputable def cands (X Y : Finset ℤ) (N : ℤ) (s : ℕ) : Finset ((ℤ → ℤ) × ℤ × ℤ × ℤ) :=
  (codes N (s + 1)).image (decode X Y)

lemma card_cands_le (X Y : Finset ℤ) {N : ℤ} (hN : 1 ≤ N) (s : ℕ) :
    (#(cands X Y N s) : ℝ) ≤ (5 * (N : ℝ)) ^ (10 + 4 * s) := by
  refine (Nat.cast_le.2 card_image_le).trans ((card_codes_le hN _).trans (le_of_eq ?_))
  congr 1; ring

/-- A labelling with few exceptions is in the list of candidates. -/
lemma mem_cands (hX : X ⊆ Icc 1 (N - 1)) (hY : Y ⊆ Icc N (2 * N - 1)) {f : ℤ → ℤ}
    (hf : f ∈ labs X Y N) {a b b' : ℤ} {s : ℕ} (hs : #(bad X Y f a b b') ≤ s)
    {x x' y : ℤ} (hx : x ∈ X) (hx' : x' ∈ X) (hxx : x ≠ x') (hy : y ∈ Y)
    (bx : x ∉ bad X Y f a b b') (bx' : x' ∉ bad X Y f a b b') (bY : y ∉ bad X Y f a b b') :
    (f, a, b, b') ∈ cands X Y N s := by
  set M := bad X Y f a b b' with hM
  have hA := aff_bad X Y f a b b'
  have hval : ∀ z ∈ X ∪ Y, 1 ≤ f z ∧ f z ≤ 4 * N := by
    intro z hz
    obtain ⟨φ, -, rfl⟩ := mem_image.1 hf
    simp only [dite_eq_left hz]
    exact mem_Icc.1 (φ ⟨z, hz⟩).2
  have hz0 : ∀ z, z ∉ X ∪ Y → f z = 0 := by
    intro z hz
    obtain ⟨φ, -, rfl⟩ := mem_image.1 hf
    simp only [dite_eq_right hz]
  have hI : ∀ z ∈ X ∪ Y, 1 ≤ z ∧ z ≤ 2 * N - 1 := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · have := mem_Icc.1 (hX h); have := mem_Icc.1 (hX hx); omega
    · have := mem_Icc.1 (hY h); have := mem_Icc.1 (hX hx); omega
  have i1 := mem_Icc.1 (hX hx)
  have i2 := mem_Icc.1 (hX hx')
  have i3 := mem_Icc.1 (hY hy)
  have v1 := hval x (mem_union_left _ hx)
  have v2 := hval x' (mem_union_left _ hx')
  have v3 := hval y (mem_union_right _ hy)
  have e1 := hA.onX x hx bx
  have e2 := hA.onX x' hx' bx'
  have e3 := hA.onY y hy bY
  have hNN : N ≤ N ^ 2 := by nlinarith
  have ha : |a| ≤ 4 * N := by
    have h1 : a * (x - x') = f x - f x' := by rw [e1, e2]; ring
    have h2 : |a| * |x - x'| ≤ 4 * N := by
      rw [← abs_mul, h1, abs_le]; constructor <;> omega
    have h3 : 1 ≤ |x - x'| := Int.one_le_abs (sub_ne_zero.2 hxx)
    calc |a| = |a| * 1 := (mul_one _).symm
      _ ≤ |a| * |x - x'| := by gcongr
      _ ≤ _ := h2
  have hmul : ∀ z, 1 ≤ z → z ≤ 2 * N - 1 → |a * z| ≤ 8 * N ^ 2 := by
    intro z h1 h2
    rw [abs_mul, abs_of_pos (show 0 < z by omega)]
    calc |a| * z ≤ 4 * N * (2 * N) := by
          apply mul_le_mul ha (by omega) (by omega) (by omega)
      _ = _ := by ring
  have m1 := abs_le.1 (hmul x i1.1 (by omega))
  have m3 := abs_le.1 (hmul y (by omega) i3.2)
  have ha' := abs_le.1 ha
  -- the list of exceptions, padded with `x`
  set M' := insert x M with hM'
  have hM'sub : M' ⊆ X ∪ Y := insert_subset (mem_union_left _ hx) (SlaterSeq.bad_sub _ _ _ _ _ _)
  have hcard : Fintype.card M' ≤ Fintype.card (Fin (s + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_insert_le _ _).trans (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have : Nonempty M' := ⟨⟨x, mem_insert_self _ _⟩⟩
  have hsurj := Function.invFun_surjective e.injective
  set r := Function.invFun e with hr
  refine mem_image.2 ⟨((a, b, b'), fun i ↦ ((r i : ℤ), f (r i))), ?_, ?_⟩
  · refine mem_product.2 ⟨mem_product.2 ⟨mem_Icc.2 ?_, mem_product.2 ⟨mem_Icc.2 ?_, mem_Icc.2 ?_⟩⟩,
      Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    · simp only; constructor <;> omega
    · simp only; constructor <;> omega
    · simp only; constructor <;> omega
    · have h1 := hI _ (hM'sub (r i).2)
      have h2 := hval _ (hM'sub (r i).2)
      exact mem_product.2 ⟨mem_Icc.2 (by constructor <;> simp only <;> omega),
        mem_Icc.2 (by constructor <;> simp only <;> omega)⟩
  · simp only [decode]
    refine Prod.ext (funext fun z ↦ ?_) rfl
    simp only
    split_ifs with h1 h2 h3
    · rw [h2.choose_spec]
    · refine (hA.onX z h3 fun hz ↦ h2 ?_).symm
      obtain ⟨i, hi⟩ := hsurj ⟨z, mem_insert_of_mem hz⟩
      exact ⟨i, by rw [hi]⟩
    · refine (hA.onY z ((mem_union.1 h1).resolve_left h3) fun hz ↦ h2 ?_).symm
      obtain ⟨i, hi⟩ := hsurj ⟨z, mem_insert_of_mem hz⟩
      exact ⟨i, by rw [hi]⟩
    · exact (hz0 z h1).symm

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Independent rows: the proportion of outcomes with an event in every row of `S`. -/
lemma card_forall_le (S : Finset ι) (P : ∀ i, R i → Prop) {θ : ℝ}
    (h : ∀ i ∈ S, (#{a | P i a} : ℝ) ≤ θ * Fintype.card (R i)) :
    (#{ω : ∀ i, R i | ∀ i ∈ S, P i (ω i)} : ℝ) ≤ θ ^ #S * Fintype.card (∀ i, R i) := by
  have e : ({ω : ∀ i, R i | ∀ i ∈ S, P i (ω i)} : Finset _) =
      Fintype.piFinset fun i ↦ if i ∈ S then ({a | P i a} : Finset (R i)) else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hi <;> simp [hi]
  rw [e, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  calc _ ≤ ∏ i, (if i ∈ S then θ else 1) * (Fintype.card (R i) : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
        split_ifs with hi
        · exact h i hi
        · rw [one_mul, card_univ]
    _ = _ := by
        rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

end Product

end SlaterSeq
