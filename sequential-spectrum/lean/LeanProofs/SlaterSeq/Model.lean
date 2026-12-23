/-
The random bipartite part: rows of pairs, the most frequent length of a row, the error `err` (called `E(g)`
in the paper), and the counting facts about `X`, `Y` and the withheld set `H` that the proof uses.
The size `N = 200 q ^ 20` and the density `1 / q ^ 2` replace `ρ = N ^ (-1/10)`.
-/
import LeanProofs.SlaterSeq.Gap

namespace SlaterSeq

open Finset Classical

/-- The pairs `(x, y)` with difference `d`. -/
noncomputable def row (X Y : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (X ×ˢ Y).filter fun z ↦ z.2 - z.1 = d

/-- The length of the pair `z` under `g`. -/
def len (g : ℤ → ℤ) (z : ℤ × ℤ) : ℤ := |g z.2 - g z.1|

/-- Pairs of row `d` with length `b`. -/
noncomputable def lev (X Y : Finset ℤ) (g : ℤ → ℤ) (d b : ℤ) : Finset (ℤ × ℤ) :=
  (row X Y d).filter fun z ↦ len g z = b

lemma exists_mode (X Y : Finset ℤ) (g : ℤ → ℤ) (d : ℤ) :
    ∃ b, ∀ b', #(lev X Y g d b') ≤ #(lev X Y g d b) := by
  have hb : BddAbove (Set.range fun b ↦ #(lev X Y g d b)) :=
    ⟨#(row X Y d), by rintro _ ⟨b, rfl⟩; exact card_le_card (filter_subset _ _)⟩
  obtain ⟨b, hb'⟩ := Nat.sSup_mem (Set.range_nonempty fun b ↦ #(lev X Y g d b)) hb
  exact ⟨b, fun b' ↦ by
    have := le_csSup hb ⟨b', rfl⟩
    simp only at hb'
    rw [hb']; exact this⟩

/-- A most frequent length of row `d`. -/
noncomputable def mode (X Y : Finset ℤ) (g : ℤ → ℤ) (d : ℤ) : ℤ := (exists_mode X Y g d).choose

lemma lev_le_mode (X Y : Finset ℤ) (g : ℤ → ℤ) (d b : ℤ) :
    #(lev X Y g d b) ≤ #(lev X Y g d (mode X Y g d)) := (exists_mode X Y g d).choose_spec b

/-- The pairs of row `d` that do not have the most frequent length. -/
noncomputable def nonmode (X Y : Finset ℤ) (g : ℤ → ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (row X Y d).filter fun z ↦ len g z ≠ mode X Y g d

/-- `E(g) = ∑ (1 - p_d)`. -/
noncomputable def err (X Y D : Finset ℤ) (g : ℤ → ℤ) : ℝ :=
  ∑ d ∈ D, (#(nonmode X Y g d) : ℝ) / #(row X Y d)

/-- A length shared by more than half of the row is the most frequent one. -/
lemma mode_eq {X Y : Finset ℤ} {g : ℤ → ℤ} {d b : ℤ} (h : #(row X Y d) < 2 * #(lev X Y g d b)) :
    mode X Y g d = b := by
  by_contra hne
  have h1 := lev_le_mode X Y g d b
  have h2 : #(lev X Y g d b) + #(lev X Y g d (mode X Y g d)) ≤ #(row X Y d) := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_left]
      intro z hz hz'
      exact hne ((mem_filter.1 hz').2.symm.trans (mem_filter.1 hz).2)
  omega

/-- The counting facts about `X`, `Y` and the withheld slots `H`. -/
structure Good (X Y H U : Finset ℤ) (N g : ℤ) (q : ℕ) (c C : ℝ) : Prop where
  hN : N = 200 * (q : ℤ) ^ 20
  subX : X ⊆ Icc 1 (N - 1)
  subY : Y ⊆ Icc N (2 * N - 1)
  subH : H ⊆ Icc 1 (2 * N - 1)
  gap0 : 0 ≤ g
  gapC : (g : ℝ) ≤ C
  subU : ∀ u ∈ U, |(u : ℝ)| ≤ C
  dense : GapDense X (Y.image fun y ↦ y - N) N g (1 / (q : ℝ) ^ 2) c C
  cardH : (#H : ℝ) ≤ C * (q : ℝ) ^ 18
  row_ge : ∀ d : ℤ, N ≤ 1000 * d → N ≤ 1000 * (2 * N - d) → c * (q : ℝ) ^ 16 ≤ #(row X Y d)
  row_pos : ∀ d ∈ Icc 1 (2 * N - 1), d ∉ H → (row X Y d).Nonempty
  few : ∀ A B : Finset ℤ, (A = X ∨ A = Y) → (B = X ∨ B = Y) → ∀ σ b : ℤ, (σ = 1 ∨ σ = -1) →
    ¬(A = B ∧ σ = 1 ∧ b = 0) → (#(A.filter fun a ↦ σ * a + b ∈ B) : ℝ) ≤ C * (q : ℝ) ^ 16
  fewH : ∀ A : Finset ℤ, (A = X ∨ A = Y) → ∀ σ b : ℤ, (σ = 1 ∨ σ = -1) →
    ¬(σ = 1 ∧ A = Y ∧ b = 0) → ¬(σ = 1 ∧ A = X ∧ b ∈ U) →
      (#(A.filter fun a ↦ σ * a + b ∈ H) : ℝ) ≤ C * (q : ℝ) ^ 16

/-- The slots of the random edges. -/
noncomputable def slots (H : Finset ℤ) (N : ℤ) : Finset ℤ := Icc 1 (2 * N - 1) \ H

namespace Good

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

lemma XneY (h : Good X Y H U N g q c C) (hX : X.Nonempty) : X ≠ Y := by
  rintro rfl
  obtain ⟨x, hx⟩ := hX
  have h1 := mem_Icc.1 (h.subX hx)
  have h2 := mem_Icc.1 (h.subY hx)
  omega

lemma row_le (h : Good X Y H U N g q c C) (d : ℤ) (hXY : X ≠ Y) :
    (#(row X Y d) : ℝ) ≤ C * (q : ℝ) ^ 16 := by
  refine le_trans ?_ (h.few X Y (.inl rfl) (.inr rfl) 1 d (.inl rfl) (fun h ↦ hXY h.1))
  exact_mod_cast card_le_card_of_injOn Prod.fst (fun z hz ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact mem_filter.2 ⟨h3, by rwa [show 1 * z.1 + d = z.2 by omega]⟩) (by
    rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' he
    have h1 := (mem_filter.1 hz).2
    have h2 := (mem_filter.1 hz').2
    simp only [Prod.mk.injEq] at h1 h2 he ⊢
    omega)

end Good

/-- The pairs of row `d` with a marked member. -/
noncomputable def beta (X Y M : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (row X Y d).filter fun z ↦ z.1 ∈ M ∨ z.2 ∈ M

/-- Double counting for Lemma 3.2(b), for an arbitrary list `L` of rows. -/
lemma sum_beta_le {X Y M L : Finset ℤ} {K : ℝ} (hK : 0 ≤ K) (x₀ y₀ : ℤ)
    (h1 : ∀ x ∈ X, x ≠ x₀ → (#(L.filter fun d ↦ x + d ∈ Y) : ℝ) ≤ K)
    (h2 : ∀ y ∈ Y, y ≠ y₀ → (#(L.filter fun d ↦ y - d ∈ X) : ℝ) ≤ K) :
    ∑ d ∈ L, (#(beta X Y M d) : ℝ) ≤ 2 * #L + (#(X ∩ M) + #(Y ∩ M)) * K := by
  have hb : ∀ d ∈ L, (#(beta X Y M d) : ℝ) ≤
      #((X ∩ M).filter fun x ↦ x + d ∈ Y) + #((Y ∩ M).filter fun y ↦ y - d ∈ X) := by
    intro d _
    have hsub : beta X Y M d ⊆ (((X ∩ M).filter fun x ↦ x + d ∈ Y).image fun x ↦ (x, x + d)) ∪
        (((Y ∩ M).filter fun y ↦ y - d ∈ X).image fun y ↦ (y - d, y)) := by
      rintro ⟨x, y⟩ hz
      obtain ⟨hz, hm⟩ := mem_filter.1 hz
      obtain ⟨hz, hd⟩ := mem_filter.1 hz
      obtain ⟨hx, hy⟩ := mem_product.1 hz
      simp only at hm hd hx hy
      rw [mem_union, mem_image, mem_image]
      rcases hm with hm | hm
      · exact .inl ⟨x, mem_filter.2 ⟨mem_inter.2 ⟨hx, hm⟩, by rwa [show x + d = y by omega]⟩,
          by rw [show x + d = y by omega]⟩
      · exact .inr ⟨y, mem_filter.2 ⟨mem_inter.2 ⟨hy, hm⟩, by rwa [show y - d = x by omega]⟩,
          by rw [show y - d = x by omega]⟩
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have swap : ∀ (Z : Finset ℤ) (p : ℤ → ℤ → Prop) [∀ z d, Decidable (p z d)] (z₀ : ℤ),
      (∀ z ∈ Z, z ≠ z₀ → (#(L.filter fun d ↦ p z d) : ℝ) ≤ K) →
      ∑ d ∈ L, (#(Z.filter fun z ↦ p z d) : ℝ) ≤ #L + #Z * K := by
    intro Z p _ z₀ hz
    have e : ∑ d ∈ L, (#(Z.filter fun z ↦ p z d) : ℝ) = ∑ z ∈ Z, (#(L.filter fun d ↦ p z d) : ℝ) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L) (t := Z)
        (r := fun d z ↦ p z d)
      simp only [bipartiteAbove, bipartiteBelow] at this
      exact_mod_cast this
    rw [e]
    calc _ ≤ ∑ z ∈ Z, ((if z = z₀ then (#L : ℝ) else 0) + K) := by
          refine sum_le_sum fun z hz' ↦ ?_
          split_ifs with h0
          · have : (#(L.filter fun d ↦ p z d) : ℝ) ≤ #L := by
              exact_mod_cast card_le_card (filter_subset _ _)
            linarith
          · rw [zero_add]; exact hz z hz' h0
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          gcongr
          rw [sum_ite_eq']
          split_ifs
          · exact le_rfl
          · positivity
  have s1 := swap (X ∩ M) (fun x d ↦ x + d ∈ Y) x₀
    fun x hx h ↦ h1 x (mem_inter.1 hx).1 h
  have s2 := swap (Y ∩ M) (fun y d ↦ y - d ∈ X) y₀
    fun y hy h ↦ h2 y (mem_inter.1 hy).1 h
  calc _ ≤ _ := sum_le_sum hb
    _ ≤ _ := by rw [sum_add_distrib]; linarith

/-- Lemma 3.2(b). -/
lemma Good.sum_beta {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ} (h : Good X Y H U N g q c C)
    (hC : 0 ≤ C) (M : Finset ℤ) {A A' : Finset ℤ} (hA : A = X ∨ A = Y) (hA' : A' ⊆ A)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (b : ℤ) :
    ∑ a ∈ A', (#(beta X Y M (σ * a + b)) : ℝ) ≤
      2 * #A' + (#(X ∩ M) + #(Y ∩ M)) * (C * (q : ℝ) ^ 16) := by
  have hinj : Function.Injective fun a : ℤ ↦ σ * a + b := fun a a' he ↦ by
    simp only at he; rcases hσ with rfl | rfl <;> omega
  have hcard : #(A'.image fun a ↦ σ * a + b) = #A' := card_image_of_injective _ hinj
  rw [← hcard, ← sum_image (f := fun d ↦ (#(beta X Y M d) : ℝ)) fun a _ a' _ he ↦ hinj he]
  have hcount : ∀ (B : Finset ℤ) (τ e : ℤ), (B = X ∨ B = Y) → (τ = 1 ∨ τ = -1) →
      ¬(A = B ∧ τ * σ = 1 ∧ τ * b + e = 0) →
      (#((A'.image fun a ↦ σ * a + b).filter fun d ↦ τ * d + e ∈ B) : ℝ) ≤ C * (q : ℝ) ^ 16 := by
    intro B τ e hB hτ hne
    refine le_trans ?_ (h.few A B hA hB (τ * σ) (τ * b + e) (by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp) hne)
    rw [filter_image]
    refine Nat.cast_le.2 (card_image_le.trans (card_le_card fun a ha ↦ ?_))
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨hA' h1, by rwa [show τ * σ * a + (τ * b + e) = τ * (σ * a + b) + e by ring]⟩
  refine sum_beta_le (by positivity) (-b) b ?_ ?_
  · intro x _ hx
    have := hcount Y 1 x (.inr rfl) (.inl rfl) (by rintro ⟨-, -, h⟩; omega)
    convert this using 5; ring_nf
  · intro y _ hy
    have := hcount X (-1) y (.inl rfl) (.inr rfl) (by rintro ⟨-, -, h⟩; omega)
    convert this using 5; ring_nf

end SlaterSeq
