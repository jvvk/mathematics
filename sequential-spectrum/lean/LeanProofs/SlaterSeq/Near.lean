/-
Proposition 4.3: every labelling with small error is affine on `X` and on `Y` with few exceptions.
Steps 1 to 5 are `affine_of_few_gap`; this file passes from the error to exceptional pairs and does Step 6.
-/
import LeanProofs.SlaterSeq.Model

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- The pairs with a random slot and without the most frequent length. -/
noncomputable def irr (X Y H : Finset ℤ) (N : ℤ) (f : ℤ → ℤ) : Finset (ℤ × ℤ) :=
  (X ×ˢ Y).filter fun z ↦ z.2 - z.1 ∈ slots H N ∧ len f z ≠ mode X Y f (z.2 - z.1)

lemma Good.ne (h : Good X Y H U N g q c C) (hc : 0 < c) (hq : 1 ≤ q) : X ≠ Y := by
  refine h.XneY ?_
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [h.hN]; push_cast; ring
  have h1 := h.dense.intA 0 N le_rfl (by omega) (by
    have : 0 ≤ N := by rw [h.hN]; positivity
    omega)
  have h2 : (0 : ℝ) < c * (1 / (q : ℝ) ^ 2 * N) := by rw [hN]; positivity
  have h3 : (0 : ℝ) < #(X.filter fun i ↦ 0 ≤ i ∧ i < 0 + N) := h2.trans_le h1
  exact (card_pos.1 (by exact_mod_cast h3)).mono (filter_subset _ _)

lemma Good.card_irr_le (h : Good X Y H U N g q c C) (hq : 1 ≤ q) (hXY : X ≠ Y)
    (f : ℤ → ℤ) : (#(irr X Y H N f) : ℝ) ≤ C * (q : ℝ) ^ 16 * err X Y (slots H N) f := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : #(irr X Y H N f) ≤ ∑ d ∈ slots H N, #(nonmode X Y f d) := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ℤ × ℤ ↦ z.2 - z.1) (t := slots H N)
      (fun z hz ↦ (mem_filter.1 hz).2.1)]
    refine sum_le_sum fun d _ ↦ card_le_card fun z hz ↦ ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hz
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 h2
    rw [h3] at h6
    exact mem_filter.2 ⟨mem_filter.2 ⟨h4, h3⟩, h6⟩
  calc (#(irr X Y H N f) : ℝ) ≤ ∑ d ∈ slots H N, (#(nonmode X Y f d) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ d ∈ slots H N, C * (q : ℝ) ^ 16 * ((#(nonmode X Y f d) : ℝ) / #(row X Y d)) := by
        refine sum_le_sum fun d _ ↦ ?_
        rcases Nat.eq_zero_or_pos #(row X Y d) with h0 | h0
        · have : #(nonmode X Y f d) = 0 :=
            Nat.le_zero.1 (h0 ▸ card_le_card (filter_subset _ _))
          simp [this]
        · have h0' : (0 : ℝ) < #(row X Y d) := by exact_mod_cast h0
          rw [← mul_div_assoc, le_div_iff₀ h0', mul_comm]
          exact mul_le_mul_of_nonneg_right (h.row_le d hXY) (Nat.cast_nonneg _)
    _ = _ := by rw [err, mul_sum]

/-- Rows of a list that are withheld or have at least half of their pairs marked. -/
lemma Good.partners (h : Good X Y H U N g q c C) (hc : 0 < c) (hC : 0 ≤ C) (hq : 1 ≤ q)
    (M : Finset ℤ) {s : ℝ} (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ s) {A A' : Finset ℤ}
    (hA : A = X ∨ A = Y) (hA' : A' ⊆ A) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (b : ℤ)
    (h1 : ¬(σ = 1 ∧ A = Y ∧ b = 0)) (h2 : ¬(σ = 1 ∧ A = X ∧ b ∈ U))
    (hr : ∀ a ∈ A', N ≤ 1000 * (σ * a + b) ∧ N ≤ 1000 * (2 * N - (σ * a + b))) :
    (#(A'.filter fun a ↦ σ * a + b ∈ H ∨
      #(row X Y (σ * a + b)) ≤ 2 * #(beta X Y M (σ * a + b))) : ℝ) ≤
      C * (q : ℝ) ^ 16 + (4 * #A' / (c * (q : ℝ) ^ 16) + 2 * s * C / c) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < c * (q : ℝ) ^ 16 := by positivity
  rw [filter_or]
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  push_cast
  refine add_le_add ((Nat.cast_le.2 (card_le_card (filter_subset_filter _ hA'))).trans
    (h.fewH A hA σ b hσ h1 h2)) ?_
  have h3 := h.sum_beta hC M hA hA' hσ b
  have h4 : (#(A'.filter fun a ↦ #(row X Y (σ * a + b)) ≤ 2 * #(beta X Y M (σ * a + b))) : ℝ) *
      (c * (q : ℝ) ^ 16) ≤ 2 * ∑ a ∈ A', (#(beta X Y M (σ * a + b)) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const, mul_sum]
    refine (sum_le_sum fun a ha ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ by positivity)
    obtain ⟨ha, hle⟩ := mem_filter.1 ha
    refine (h.row_ge _ (hr a ha).1 (hr a ha).2).trans ?_
    exact_mod_cast hle
  rw [← le_div_iff₀ hQ] at h4
  refine h4.trans ?_
  have h5 : ((#(X ∩ M) : ℝ) + #(Y ∩ M)) * (C * (q : ℝ) ^ 16) ≤ s * (C * (q : ℝ) ^ 16) := by gcongr
  calc _ ≤ 2 * (2 * #A' + s * (C * (q : ℝ) ^ 16)) / (c * (q : ℝ) ^ 16) := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- `f` follows an affine map with slope `a` outside `M`. -/
structure Aff (X Y M : Finset ℤ) (f : ℤ → ℤ) (a b b' : ℤ) : Prop where
  onX : ∀ x ∈ X, x ∉ M → f x = a * x + b
  onY : ∀ y ∈ Y, y ∉ M → f y = a * y + b'

lemma Aff.mode_eq {M : Finset ℤ} {f : ℤ → ℤ} {a b b' : ℤ} (hf : Aff X Y M f a b b') {d : ℤ}
    (hd : 2 * #(beta X Y M d) < #(row X Y d)) : mode X Y f d = |a * d + (b' - b)| := by
  refine SlaterSeq.mode_eq ?_
  have : row X Y d \ beta X Y M d ⊆ lev X Y f d |a * d + (b' - b)| := by
    rintro ⟨x, y⟩ hz
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    have h3 : ¬(x ∈ M ∨ y ∈ M) := fun h ↦ h2 (mem_filter.2 ⟨h1, h⟩)
    rw [not_or] at h3
    obtain ⟨h4, h5⟩ := mem_filter.1 h1
    obtain ⟨hx, hy⟩ := mem_product.1 h4
    refine mem_filter.2 ⟨h1, ?_⟩
    simp only at h5 hx hy
    simp only [len]
    rw [hf.onX x hx h3.1, hf.onY y hy h3.2, ← h5]
    congr 1; ring
  have h1 := card_le_card this
  have h2 := card_le_card_sdiff_add_card (s := row X Y d) (t := beta X Y M d)
  omega

/-- The largeness condition on `q` used below. -/
def Big (q : ℕ) (c C : ℝ) : Prop := 1 ≤ q ∧ 1000 * C ≤ c ^ 2 * q

lemma Big.facts (h : Big q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    (1 : ℝ) ≤ q ∧ C * (q : ℝ) ^ 16 ≤ c * (q : ℝ) ^ 18 ∧
      800 * C * (q : ℝ) ^ 2 / c ≤ c * (q : ℝ) ^ 18 ∧ 1 ≤ c * (q : ℝ) ^ 18 := by
  obtain ⟨h1, h2⟩ := h
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have hcq : 1000 * C ≤ c * q := by
    refine h2.trans ?_
    have : c ^ 2 ≤ c := by nlinarith
    gcongr
  have e1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_self_pow₀ hq (by norm_num)
  have e2 : (q : ℝ) ≤ (q : ℝ) ^ 16 := le_self_pow₀ hq (by norm_num)
  have e3 : (q : ℝ) ≤ (q : ℝ) ^ 18 := le_self_pow₀ hq (by norm_num)
  refine ⟨hq, ?_, ?_, ?_⟩
  · calc _ ≤ c * q * (q : ℝ) ^ 16 := by gcongr; linarith
      _ ≤ c * (q : ℝ) ^ 2 * (q : ℝ) ^ 16 := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ hc]
    calc _ ≤ c ^ 2 * q * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ c ^ 2 * (q : ℝ) ^ 16 * (q : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  · calc (1 : ℝ) ≤ c * q := by linarith
      _ ≤ _ := by gcongr

/-- Most members of a long list are unmarked and lie in clean random rows. -/
lemma Good.partners_ge (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C)
    (M : Finset ℤ) (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18)
    {A A' : Finset ℤ} (hA : A = X ∨ A = Y) (hA' : A' ⊆ A) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (b : ℤ)
    (h1 : ¬(σ = 1 ∧ A = Y ∧ b = 0)) (h2 : ¬(σ = 1 ∧ A = X ∧ b ∈ U))
    (hr : ∀ a ∈ A', N ≤ 1000 * (σ * a + b) ∧ N ≤ 1000 * (2 * N - (σ * a + b)))
    (hu : (#A' : ℝ) ≤ 200 * C * (q : ℝ) ^ 18) :
    (#A' : ℝ) - 4 * c * (q : ℝ) ^ 18 ≤ #(A'.filter fun a ↦ a ∉ M ∧ σ * a + b ∉ H ∧
      2 * #(beta X Y M (σ * a + b)) < #(row X Y (σ * a + b))) := by
  obtain ⟨hq1, f1, f2, f3⟩ := hq.facts hc hc1 hC
  have hp := h.partners hc (by linarith) hq.1 M hs hA hA' hσ b h1 h2 hr
  set P := A'.filter fun a ↦ σ * a + b ∈ H ∨
      #(row X Y (σ * a + b)) ≤ 2 * #(beta X Y M (σ * a + b)) with hP
  set G := A'.filter fun a ↦ a ∉ M ∧ σ * a + b ∉ H ∧
      2 * #(beta X Y M (σ * a + b)) < #(row X Y (σ * a + b)) with hG
  have hcov : A' ⊆ G ∪ (P ∪ (A' ∩ M)) := by
    intro a ha
    by_cases h3 : a ∈ M
    · exact mem_union_right _ (mem_union_right _ (mem_inter.2 ⟨ha, h3⟩))
    · by_cases h4 : a ∈ P
      · exact mem_union_right _ (mem_union_left _ h4)
      · refine mem_union_left _ (mem_filter.2 ⟨ha, h3, ?_⟩)
        have : ¬(σ * a + b ∈ H ∨ #(row X Y (σ * a + b)) ≤ 2 * #(beta X Y M (σ * a + b))) :=
          fun h5 ↦ h4 (mem_filter.2 ⟨ha, h5⟩)
        rw [not_or, not_le] at this
        exact this
  have h3 : (#A' : ℝ) ≤ #G + (#P + #(A' ∩ M)) := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have h4 : (#(A' ∩ M) : ℝ) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18 := by
    refine le_trans ?_ hs
    have h5 : (#(A' ∩ M) : ℝ) ≤ #(A ∩ M) :=
      Nat.cast_le.2 (card_le_card (inter_subset_inter_right hA'))
    have h6 : (0 : ℝ) ≤ #(X ∩ M) := Nat.cast_nonneg _
    have h7 : (0 : ℝ) ≤ #(Y ∩ M) := Nat.cast_nonneg _
    rcases hA with rfl | rfl <;> linarith
  have hC0 : 0 < C := by linarith
  have h5 : c ^ 2 / (4 * C) * (q : ℝ) ^ 18 ≤ c / 4 * (q : ℝ) ^ 18 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : c * c ≤ c * C := by gcongr; linarith
    nlinarith
  have h6 : 4 * (#A' : ℝ) / (c * (q : ℝ) ^ 16) ≤ c * (q : ℝ) ^ 18 := by
    refine le_trans ?_ f2
    calc _ ≤ 4 * (200 * C * (q : ℝ) ^ 18) / (c * (q : ℝ) ^ 16) := by gcongr
      _ = _ := by field_simp; ring
  have h7 : 2 * (c ^ 2 / (4 * C) * (q : ℝ) ^ 18) * C / c = c / 2 * (q : ℝ) ^ 18 := by
    field_simp; ring
  rw [h7] at hp
  linarith [mul_pos hc (show (0 : ℝ) < (q : ℝ) ^ 18 by positivity)]

/-- The middle of `X`. -/
noncomputable def midX (X : Finset ℤ) (q : ℕ) : Finset ℤ :=
  X.filter fun x ↦ 50 * (q : ℤ) ^ 20 ≤ x ∧ x < 150 * (q : ℤ) ^ 20

/-- The middle of `Y`. -/
noncomputable def midY (Y : Finset ℤ) (q : ℕ) : Finset ℤ :=
  Y.filter fun y ↦ 250 * (q : ℤ) ^ 20 ≤ y ∧ y < 350 * (q : ℤ) ^ 20

lemma Good.rho (h : Good X Y H U N g q c C) (hq : 1 ≤ q) :
    1 / (q : ℝ) ^ 2 * (N : ℝ) = 200 * (q : ℝ) ^ 18 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [h.hN]; push_cast; field_simp

lemma Good.cardX (h : Good X Y H U N g q c C) (hq : 1 ≤ q) :
    (#X : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 := by
  have := h.dense.cardA
  rw [h.rho hq] at this; linarith

lemma card_shift (Y : Finset ℤ) (N : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    #((Y.image fun y ↦ y - N).filter p) = #(Y.filter fun y ↦ p (y - N)) := by
  rw [filter_image, card_image_of_injective _ fun a b h ↦ by simpa using h]

lemma Good.cardY (h : Good X Y H U N g q c C) (hq : 1 ≤ q) :
    (#Y : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 := by
  have := h.dense.cardB
  rw [h.rho hq, card_image_of_injective _ fun a b h ↦ by simpa using h] at this; linarith

/-- Long intervals contain their share of `X`. -/
lemma Good.intX (h : Good X Y H U N g q c C) (hq : 1 ≤ q) (p l : ℤ) (h0 : 0 ≤ p) (h1 : p + l ≤ N)
    (h2 : N ≤ 100 * l) :
    200 * c * (q : ℝ) ^ 18 ≤ #(X.filter fun i ↦ p ≤ i ∧ i < p + l) := by
  have := h.dense.intA p l h0 h1 h2
  rw [h.rho hq] at this; linarith

/-- Long intervals contain their share of `Y`. -/
lemma Good.intY (h : Good X Y H U N g q c C) (hq : 1 ≤ q) (p l : ℤ) (h0 : N ≤ p)
    (h1 : p + l ≤ 2 * N) (h2 : N ≤ 100 * l) :
    200 * c * (q : ℝ) ^ 18 ≤ #(Y.filter fun i ↦ p ≤ i ∧ i < p + l) := by
  have := h.dense.intB (p - N) l (by omega) (by omega) h2
  rw [h.rho hq, card_shift] at this
  refine le_trans (by linarith) (this.trans (Nat.cast_le.2 (card_le_card fun y hy ↦ ?_)))
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨h3, by omega, by omega⟩

lemma Good.midX_ge (h : Good X Y H U N g q c C) (hq : 1 ≤ q) :
    200 * c * (q : ℝ) ^ 18 ≤ #(midX X q) := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  refine (h.intX hq (50 * (q : ℤ) ^ 20) (100 * (q : ℤ) ^ 20) (by omega) (by omega)
    (by omega)).trans (Nat.cast_le.2 (card_le_card fun x hx ↦ ?_))
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h3, h4, by omega⟩

lemma Good.midY_ge (h : Good X Y H U N g q c C) (hq : 1 ≤ q) :
    200 * c * (q : ℝ) ^ 18 ≤ #(midY Y q) := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  refine (h.intY hq (250 * (q : ℤ) ^ 20) (100 * (q : ℤ) ^ 20) (by omega) (by omega)
    (by omega)).trans (Nat.cast_le.2 (card_le_card fun x hx ↦ ?_))
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h3, h4, by omega⟩

lemma count_fst {E : Finset (ℤ × ℤ)} {P : Finset ℤ} {t : ℝ}
    (h : ∀ x ∈ P, t ≤ #(E.filter fun z ↦ z.1 = x)) : #P * t ≤ #(E.filter fun z ↦ z.1 ∈ P) := by
  have e := card_eq_sum_card_fiberwise (s := E.filter fun z ↦ z.1 ∈ P) (f := Prod.fst) (t := P)
    (fun z hz ↦ (mem_filter.1 hz).2)
  rw [e]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ (h x hx).trans (Nat.cast_le.2 (card_le_card fun z hz ↦ ?_))
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h2 ▸ hx⟩, h2⟩

lemma count_snd {E : Finset (ℤ × ℤ)} {P : Finset ℤ} {t : ℝ}
    (h : ∀ x ∈ P, t ≤ #(E.filter fun z ↦ z.2 = x)) : #P * t ≤ #(E.filter fun z ↦ z.2 ∈ P) := by
  have e := card_eq_sum_card_fiberwise (s := E.filter fun z ↦ z.2 ∈ P) (f := Prod.snd) (t := P)
    (fun z hz ↦ (mem_filter.1 hz).2)
  rw [e]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ (h x hx).trans (Nat.cast_le.2 (card_le_card fun z hz ↦ ?_))
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h2 ▸ hx⟩, h2⟩

/-- Step 6: an affine labelling with few exceptions has only `O(E(g) / q ^ 2)` of them. -/
theorem Good.improve (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C) {f : ℤ → ℤ} (hfX : Set.InjOn f X) (hfY : Set.InjOn f Y) {M : Finset ℤ}
    {a b b' : ℤ} (hf : Aff X Y M f a b b') (hMX : ∀ x ∈ X ∩ M, f x ≠ a * x + b)
    (hMY : ∀ y ∈ Y ∩ M, f y ≠ a * y + b')
    (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18) :
    ((#(X ∩ M) : ℝ) + #(Y ∩ M)) * (c * (q : ℝ) ^ 18) ≤
      C * (q : ℝ) ^ 16 * err X Y (slots H N) f := by
  obtain ⟨hq1, f1, f2, f3⟩ := hq.facts hc hc1 hC
  have hXY := h.ne hc hq.1
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by have := hq.1; positivity
  have hq18 : 0 < c * (q : ℝ) ^ 18 := by positivity
  refine le_trans ?_ (h.card_irr_le hq.1 hXY f)
  have k1 := count_fst (E := (irr X Y H N f).filter fun z ↦ z.2 ∉ M) (P := X ∩ M)
    (t := c * (q : ℝ) ^ 18) ?_
  · have k2 := count_snd (E := (irr X Y H N f).filter fun z ↦ z.1 ∉ M) (P := Y ∩ M)
      (t := c * (q : ℝ) ^ 18) ?_
    · rw [add_mul]
      refine (add_le_add k1 k2).trans ?_
      rw [← Nat.cast_add, ← card_union_of_disjoint]
      · refine Nat.cast_le.2 (card_le_card (union_subset ?_ ?_)) <;>
          exact (filter_subset _ _).trans (filter_subset _ _)
      · rw [disjoint_left]
        intro z hz hz'
        exact (mem_filter.1 (mem_filter.1 hz').1).2 (mem_inter.1 (mem_filter.1 hz).2).2
    · -- a bad `y`
      intro y hy
      obtain ⟨hyY, hyM⟩ := mem_inter.1 hy
      have hyI := mem_Icc.1 (h.subY hyY)
      have hu : (#(midX X q) : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 :=
        (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardX hq.1)
      have k := h.partners_ge hc hc1 hC hq M hs (.inl rfl) (A' := midX X q) (filter_subset _ _)
        (σ := -1) (.inr rfl) y (by rintro ⟨h, -⟩; norm_num at h) (by rintro ⟨h, -⟩; norm_num at h)
        (fun x hx ↦ by obtain ⟨-, h1, h2⟩ := mem_filter.1 hx; constructor <;> omega) hu
      have k' := h.midX_ge hq.1
      set S := (midX X q).filter fun x ↦ x ∉ M ∧ -1 * x + y ∉ H ∧
        2 * #(beta X Y M (-1 * x + y)) < #(row X Y (-1 * x + y)) with hS
      have k3 : #S ≤ #(((irr X Y H N f).filter fun z ↦ z.1 ∉ M).filter fun z ↦ z.2 = y) + 1 := by
        have hone : #(S.filter fun x ↦ (x, y) ∉ irr X Y H N f) ≤ 1 := by
          rw [card_le_one]
          have key : ∀ x ∈ S.filter (fun x ↦ (x, y) ∉ irr X Y H N f),
              x ∈ X ∧ 2 * f x = f y + (a * y + b') := by
            intro x hx
            obtain ⟨hx, hni⟩ := mem_filter.1 hx
            obtain ⟨hxm, hxM, hxH, hxb⟩ := mem_filter.1 hx
            obtain ⟨hxX, hx1, hx2⟩ := mem_filter.1 hxm
            refine ⟨hxX, ?_⟩
            rw [show -1 * x + y = y - x by ring] at hxH hxb
            have hmem : y - x ∈ slots H N := mem_sdiff.2 ⟨mem_Icc.2 (by omega), hxH⟩
            have hl : len f (x, y) = mode X Y f (y - x) := by
              by_contra hne
              exact hni (mem_filter.2 ⟨mem_product.2 ⟨hxX, hyY⟩, hmem, hne⟩)
            rw [hf.mode_eq hxb] at hl
            have e : a * (y - x) + (b' - b) = (a * y + b') - f x := by
              rw [hf.onX x hxX hxM]; ring
            rw [e] at hl
            have := hMY y hy
            rcases abs_eq_abs.1 hl with h1 | h1
            · exact absurd (by linarith) this
            · linarith
          intro x hx x' hx'
          obtain ⟨m1, e1⟩ := key x hx
          obtain ⟨m2, e2⟩ := key x' hx'
          exact hfX m1 m2 (by omega)
        have hle : #(S.filter fun x ↦ (x, y) ∈ irr X Y H N f) ≤
            #(((irr X Y H N f).filter fun z ↦ z.1 ∉ M).filter fun z ↦ z.2 = y) :=
          card_le_card_of_injOn (fun x ↦ (x, y)) (fun x hx ↦ by
            obtain ⟨h1, h2⟩ := mem_filter.1 hx
            exact mem_filter.2 ⟨mem_filter.2 ⟨h2, (mem_filter.1 h1).2.1⟩, rfl⟩)
            (fun x _ x' _ he ↦ (Prod.mk.inj he).1)
        have := card_filter_add_card_filter_not (s := S) fun x ↦ (x, y) ∈ irr X Y H N f
        omega
      have k4 : (#S : ℝ) ≤
          #(((irr X Y H N f).filter fun z ↦ z.1 ∉ M).filter fun z ↦ z.2 = y) + 1 := by
        exact_mod_cast k3
      linarith
  · -- a bad `x`
    intro x hx
    obtain ⟨hxX, hxM⟩ := mem_inter.1 hx
    have hxI := mem_Icc.1 (h.subX hxX)
    have hu : (#(midY Y q) : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 :=
      (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardY hq.1)
    have k := h.partners_ge hc hc1 hC hq M hs (.inr rfl) (A' := midY Y q) (filter_subset _ _)
      (σ := 1) (.inl rfl) (-x) (by rintro ⟨-, -, h⟩; omega) (by rintro ⟨-, h, -⟩; exact hXY h.symm)
      (fun y hy ↦ by obtain ⟨-, h1, h2⟩ := mem_filter.1 hy; constructor <;> omega) hu
    have k' := h.midY_ge hq.1
    set S := (midY Y q).filter fun y ↦ y ∉ M ∧ 1 * y + -x ∉ H ∧
      2 * #(beta X Y M (1 * y + -x)) < #(row X Y (1 * y + -x)) with hS
    have k3 : #S ≤ #(((irr X Y H N f).filter fun z ↦ z.2 ∉ M).filter fun z ↦ z.1 = x) + 1 := by
      have hone : #(S.filter fun y ↦ (x, y) ∉ irr X Y H N f) ≤ 1 := by
        rw [card_le_one]
        have key : ∀ y ∈ S.filter (fun y ↦ (x, y) ∉ irr X Y H N f),
            y ∈ Y ∧ 2 * f y = f x + (a * x + b) := by
          intro y hy
          obtain ⟨hy, hni⟩ := mem_filter.1 hy
          obtain ⟨hym, hyM, hyH, hyb⟩ := mem_filter.1 hy
          obtain ⟨hyY, hy1, hy2⟩ := mem_filter.1 hym
          refine ⟨hyY, ?_⟩
          rw [show 1 * y + -x = y - x by ring] at hyH hyb
          have hmem : y - x ∈ slots H N := mem_sdiff.2 ⟨mem_Icc.2 (by omega), hyH⟩
          have hl : len f (x, y) = mode X Y f (y - x) := by
            by_contra hne
            exact hni (mem_filter.2 ⟨mem_product.2 ⟨hxX, hyY⟩, hmem, hne⟩)
          rw [hf.mode_eq hyb] at hl
          have e : a * (y - x) + (b' - b) = f y - (a * x + b) := by
            rw [hf.onY y hyY hyM]; ring
          rw [e] at hl
          have := hMX x hx
          rcases abs_eq_abs.1 hl with h1 | h1
          · exact absurd (by linarith) this
          · linarith
        intro y hy y' hy'
        obtain ⟨m1, e1⟩ := key y hy
        obtain ⟨m2, e2⟩ := key y' hy'
        exact hfY m1 m2 (by omega)
      have hle : #(S.filter fun y ↦ (x, y) ∈ irr X Y H N f) ≤
          #(((irr X Y H N f).filter fun z ↦ z.2 ∉ M).filter fun z ↦ z.1 = x) :=
        card_le_card_of_injOn (fun y ↦ (x, y)) (fun y hy ↦ by
          obtain ⟨h1, h2⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨mem_filter.2 ⟨h2, (mem_filter.1 h1).2.1⟩, rfl⟩)
          (fun y _ y' _ he ↦ (Prod.mk.inj he).2)
      have := card_filter_add_card_filter_not (s := S) fun y ↦ (x, y) ∈ irr X Y H N f
      omega
    have k4 : (#S : ℝ) ≤
        #(((irr X Y H N f).filter fun z ↦ z.2 ∉ M).filter fun z ↦ z.1 = x) + 1 := by
      exact_mod_cast k3
    linarith

/-- **Proposition 4.3.** A labelling with `E(g) ≤ N ^ 0.95` is affine on `X` and on `Y`, with the same
non-zero slope, apart from `O(N ^ 0.85)` vertices. -/
theorem near_affine {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g : ℤ) (f : ℤ → ℤ),
      Good X Y H U N g q c C → Set.InjOn f X → Set.InjOn f Y →
      err X Y (slots H N) f ≤ (q : ℝ) ^ 19 →
      ∃ (a b b' : ℤ) (M : Finset ℤ), a ≠ 0 ∧ Aff X Y M f a b b' ∧
        (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ C / c * (q : ℝ) ^ 17 := by
  set ε := c ^ 2 / (1600 * C) with hε
  have hC0 : 0 < C := by linarith
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hmain⟩ := affine_of_few_gap hc hc1 hC hε0
  obtain ⟨q₁, hq₁⟩ := exists_nat_ge (1000 * C / c ^ 2 + 1 / η + 2 * (2 * C + 1) / η + 2 * C ^ 2 / η + 1)
  refine ⟨q₁, fun q hq X Y H U N g f h hfX hfY herr ↦ ?_⟩
  have hqr : 1000 * C / c ^ 2 + 1 / η + 2 * (2 * C + 1) / η + 2 * C ^ 2 / η + 1 ≤ q :=
    hq₁.trans (by exact_mod_cast hq)
  have p1 : 0 < 1000 * C / c ^ 2 := by positivity
  have p2 : 0 < 1 / η := by positivity
  have p3 : 0 < 2 * (2 * C + 1) / η := by positivity
  have p4 : 0 < 2 * C ^ 2 / η := by positivity
  have q1 : (1 : ℝ) ≤ q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast q1
  have hbig : Big q c C := ⟨hq1, by
    have : 1000 * C / c ^ 2 ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith⟩
  have b2 : 1 ≤ η * q := by
    have : 1 / η ≤ q := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  have b3 : 2 * (2 * C + 1) ≤ η * q := by
    have : 2 * (2 * C + 1) / η ≤ q := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  have b4 : 2 * C ^ 2 ≤ η * q := by
    have : 2 * C ^ 2 / η ≤ q := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  have pw : ∀ k : ℕ, k ≠ 0 → (q : ℝ) ≤ (q : ℝ) ^ k := fun k hk ↦ le_self_pow₀ q1 hk
  have hq0 : (0 : ℝ) < q := by linarith
  have hXY := h.ne hc hq1
  have hN := h.hN
  have hNr : ((200 * ((q : ℤ) ^ 20) : ℤ) : ℝ) = 200 * (q : ℝ) ^ 20 := by push_cast; ring
  obtain ⟨a, b, b', ha, hA, hB⟩ := hmain ((q : ℤ) ^ 20) g (1 / (q : ℝ) ^ 2) X
    (Y.image fun y ↦ y - N) f (fun z ↦ f (z + N)) (fun d ↦ mode X Y f (d + N))
    (by have : 0 < (q : ℤ) ^ 20 := by positivity
        omega) (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ q1)
    (by rw [hNr]
        calc (1 : ℝ) ≤ η * q := b2
          _ ≤ η * (200 * (q : ℝ) ^ 14) := by
              gcongr; have := pw 14 (by norm_num); linarith
          _ = _ := by field_simp)
    h.gap0
    (by rw [hNr]
        calc _ ≤ 2 * (2 * C + 1) := by have := h.gapC; linarith
          _ ≤ η * q := b3
          _ ≤ _ := by gcongr; have := pw 20 (by norm_num); linarith)
    (by rw [← hN]; exact h.dense) hfX
    (by
      intro z hz z' hz' he
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hz'
      simp only [sub_add_cancel] at he
      rw [hfY hy hy' he])
    (by
      rw [hNr]
      -- exceptional pairs are irregular or withheld
      have k1 : #(GracefulSpectrum.exc X (Y.image fun y ↦ y - N) f (fun z ↦ f (z + N))
          (fun d ↦ mode X Y f (d + N))) ≤ #(irr X Y H N f) + ∑ d ∈ H, #(row X Y d) := by
        have hsub : GracefulSpectrum.exc X (Y.image fun y ↦ y - N) f (fun z ↦ f (z + N))
          (fun d ↦ mode X Y f (d + N)) ⊆
            (irr X Y H N f ∪ H.biUnion (row X Y)).image fun z ↦ (z.1, z.2 - N) := by
          rintro ⟨x, z⟩ hz
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          obtain ⟨hx, hz⟩ := mem_product.1 h1
          obtain ⟨y, hy, hyz⟩ := mem_image.1 hz
          simp only at hyz h2 hx
          subst hyz
          rw [sub_add_cancel, show y - N - x + N = y - x by ring] at h2
          refine mem_image.2 ⟨(x, y), ?_, rfl⟩
          have hx' := mem_Icc.1 (h.subX hx)
          have hy' := mem_Icc.1 (h.subY hy)
          by_cases hH : y - x ∈ H
          · exact mem_union_right _ (mem_biUnion.2 ⟨_, hH,
              mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, rfl⟩⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩,
              mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> simp only <;> omega), hH⟩, h2⟩)
        exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _)))
      have k2 : (∑ d ∈ H, (#(row X Y d) : ℝ)) ≤ C * (q : ℝ) ^ 18 * (C * (q : ℝ) ^ 16) := by
        refine (sum_le_card_nsmul _ _ _ fun d _ ↦ h.row_le d hXY).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h.cardH (by positivity)
      have k3 := h.card_irr_le hq1 hXY f
      have k4 : C * (q : ℝ) ^ 16 * err X Y (slots H N) f ≤ C * (q : ℝ) ^ 16 * (q : ℝ) ^ 19 := by
        gcongr
      have k5 : (#(GracefulSpectrum.exc X (Y.image fun y ↦ y - N) f (fun z ↦ f (z + N))
          (fun d ↦ mode X Y f (d + N))) : ℝ) ≤ #(irr X Y H N f) + ∑ d ∈ H, (#(row X Y d) : ℝ) := by
        exact_mod_cast k1
      have k6 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
      calc _ ≤ C * (q : ℝ) ^ 35 + C ^ 2 * (q : ℝ) ^ 34 := by
            refine k5.trans ((add_le_add (k3.trans k4) k2).trans (le_of_eq ?_)); ring
        _ ≤ C ^ 2 * (q : ℝ) ^ 35 + C ^ 2 * (q : ℝ) ^ 35 := by
            gcongr
            norm_num
        _ = 2 * C ^ 2 * (q : ℝ) ^ 35 := by ring
        _ ≤ η * q * (q : ℝ) ^ 35 := by gcongr
        _ ≤ 40000 * (η * q * (q : ℝ) ^ 35) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by field_simp; ring)
  rw [hNr] at hA hB
  have e200 : 1 / (q : ℝ) ^ 2 * (200 * (q : ℝ) ^ 20) = 200 * (q : ℝ) ^ 18 := by field_simp
  rw [e200] at hA hB
  rw [card_shift] at hB
  simp only [sub_add_cancel] at hB
  have hdis : Disjoint X Y := disjoint_left.2 fun z hz hz' ↦ by
    have := mem_Icc.1 (h.subX hz); have := mem_Icc.1 (h.subY hz'); omega
  set M := (X.filter fun x ↦ f x ≠ a * x + b) ∪ (Y.filter fun y ↦ f y ≠ a * (y - N) + b') with hM
  have hMX : X ∩ M = X.filter fun x ↦ f x ≠ a * x + b := by
    ext z
    simp only [hM, mem_inter, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd h2.1 (disjoint_left.1 hdis h1)
    · exact fun h1 ↦ ⟨h1.1, .inl h1⟩
  have hMY : Y ∩ M = Y.filter fun y ↦ f y ≠ a * (y - N) + b' := by
    ext z
    simp only [hM, mem_inter, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h1 (disjoint_left.1 hdis h2.1)
      · exact h2
    · exact fun h1 ↦ ⟨h1.1, .inr h1⟩
  have hAff : Aff X Y M f a b (b' - a * N) := by
    constructor
    · intro x hx hn
      by_contra hne
      exact hn (mem_union_left _ (mem_filter.2 ⟨hx, hne⟩))
    · intro y hy hn
      by_contra hne
      exact hn (mem_union_right _ (mem_filter.2 ⟨hy, fun h ↦ hne (by rw [h]; ring)⟩))
  refine ⟨a, b, b' - a * N, M, ha, hAff, ?_⟩
  have himp := h.improve hc hc1 hC hbig hfX hfY hAff
    (fun x hx ↦ by rw [hMX] at hx; exact (mem_filter.1 hx).2)
    (fun y hy ↦ by
      rw [hMY] at hy
      intro h
      exact (mem_filter.1 hy).2 (by rw [h]; ring))
    (by
      rw [hMX, hMY]
      refine (add_le_add hA hB).trans (le_of_eq ?_)
      rw [hε]; field_simp; ring)
  have h1 : ((#(X ∩ M) : ℝ) + #(Y ∩ M)) * (c * (q : ℝ) ^ 18) ≤
      C / c * (q : ℝ) ^ 17 * (c * (q : ℝ) ^ 18) := by
    refine himp.trans ?_
    calc _ ≤ C * (q : ℝ) ^ 16 * (q : ℝ) ^ 19 := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right h1 (by positivity)

end SlaterSeq
