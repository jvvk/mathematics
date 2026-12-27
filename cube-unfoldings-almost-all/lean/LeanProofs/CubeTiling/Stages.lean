import LeanProofs.CubeTiling.Outside

/-!
# The stages of Proposition 10.2 for a fixed palette
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

variable {ι W : Type} [Fintype ι] [Fintype W]

/-- The colours: `inl j` for the batches, then early, fallback and free. -/
abbrev Hue (J : ℕ) := Fin J ⊕ Fin 3

variable {N : ℕ} [NeZero N] {c : W → ι → ℤ} {s : W × W → ℤ} {CG : Finset (W × W)} {E Cp : List ι}
  {b : ℕ → Finset ι} {J K0 K1 : ℕ} {θ β : ℝ} {χ : ZMod N → Hue J}

/-- The invariant before the batch `j`. -/
structure Inv (N : ℕ) [NeZero N] (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (A : Finset ι)
    {J : ℕ} (χ : ZMod N → Hue J) (j : ℕ) (u z : ℝ) (t : ι → ZMod N) : Prop where
  st : St c A t
  free : ∀ w, In A (c w) → χ (val t (c w)) ≠ Sum.inr 2
  later : ∀ w, In A (c w) → ∀ i : Fin J, j ≤ i → χ (val t (c w)) ≠ Sum.inl i
  fall : (#((placed c A).filter fun w => val t (c w) ∈ cls χ (Sum.inr 1)) : ℝ) ≤ u
  col : (#(coll (dd c s CG) A t) : ℝ) ≤ z

theorem cg_sq (O : Orderly N c s CG E Cp b J K0 K1 θ β) (B : Finset ι) :
    (#(dec (dd c s CG) B) : ℝ) ≤ K0 ^ 2 * N ^ 2 := by
  refine le_trans ?_ ((pow_le_pow_left₀ (Nat.cast_nonneg _) O.cgs 2).trans (by rw [mul_pow]))
  have := Finset.card_le_univ (dec (dd c s CG) B)
  rw [Fintype.card_prod, Fintype.card_coe] at this
  rw [pow_two]; exact_mod_cast this

theorem first_stages (O : Orderly N c s CG E Cp b J K0 K1 θ β) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {ξ : ℝ} (hE : Spread (cls χ (Sum.inr 0)) θ (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊)
    (hF : Spread (cls χ (Sum.inr 1)) θ (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊)
    (n2 : 2 * (N : ℝ) ^ (-(1 / 8) : ℝ) * N ≤ (N : ℝ) ^ (15 / 16 : ℝ)) (n3 : (2 * K0 : ℝ) ≤ log N)
    (n4 : K0 * log N ≤ ξ * N)
    (n5 : 12 * K1 + 6 * K0 * (K0 * log N) + 2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ K0 * N) :
    ∃ t, Inv N c s CG (upTo E Cp b 0) χ 0 (ξ * N)
      (β * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ)) t := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : (0 : ℝ) < (N : ℝ) ^ (15 / 16 : ℝ) := by positivity
  have hd := dd_le O.coef O.sgn CG
  have hnd := List.nodup_append.1 O.nodup
  have hz : ∀ w, ¬ In ∅ (c w) := fun w h => O.ne w (funext fun i => h i (Finset.notMem_empty i))
  have hp0 : placed c ∅ = ∅ := Finset.filter_eq_empty_iff.2 fun w _ => hz w
  have hS0 : St c ∅ (0 : ι → ZMod N) := ⟨fun _ _ => rfl, fun w w' hne h => (hne (O.inj (funext fun i => by
    have := h i (Finset.notMem_empty i); simp only [Pi.sub_apply] at this; omega))).elim⟩
  obtain ⟨t1, a1, -, a3, a4⟩ := greedy_run O.coef hd hS0 hE ha (u0 := 0) (by simp [hp0]) E hnd.1
    (fun _ _ => Finset.notMem_empty _) (fun l1 i l2 h => by
      obtain ⟨h1, h2⟩ := O.early l1 i l2 h
      rw [Finset.empty_union, hp0]
      refine ⟨Nat.le_floor h1, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero, zero_add]
      linarith)
  rw [Finset.empty_union] at a1 a3 a4
  have a3' : ∀ w ∈ placed c E.toFinset, χ (val t1 (c w)) = Sum.inr 0 := fun w hw =>
    mem_cls.1 (a3 w hw (by simp [hp0]))
  obtain ⟨t2, b1, b2, b3, b4⟩ := greedy_run O.coef hd a1 hF ha (u0 := 0) (by
      rw [Finset.filter_eq_empty_iff.2 fun w hw h => by
        have := (a3' w hw).symm.trans (mem_cls.1 h); simp at this]
      simp) Cp hnd.2.1
    (fun i hi h => hnd.2.2 i (List.mem_toFinset.1 h) i hi rfl) (fun l1 i l2 h => by
      obtain ⟨h1, h2⟩ := O.copied l1 i l2 h
      have g1 : (#(grp c (E.toFinset ∪ l1.toFinset) i) : ℝ) ≤ K0 := by exact_mod_cast h1
      have g2 : (#(prs c (E.toFinset ∪ l1.toFinset) i) : ℝ) ≤ K1 := by exact_mod_cast h2
      have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
      refine ⟨Nat.le_floor (by linarith), ?_⟩
      have g3 : (#(placed c (E.toFinset ∪ l1.toFinset)) : ℝ) ≤ #(placed c (E.toFinset ∪ Cp.toFinset)) := by
        refine Nat.cast_le.2 (Finset.card_le_card (placed_mono c (union_subset_union_right ?_)))
        intro x hx; rw [h]; simp [List.mem_toFinset.1 hx]
      have g3' : (#(placed c E.toFinset) : ℝ) ≤ #(placed c (E.toFinset ∪ l1.toFinset)) :=
        Nat.cast_le.2 (Finset.card_le_card (placed_mono c subset_union_left))
      have g4 := O.copied_few
      have g5 : θ ^ K0 * N ≤ θ ^ #(grp c (E.toFinset ∪ l1.toFinset) i) * N := by
        gcongr ?_ * _; exact pow_le_pow_of_le_one hθ.le hθ1 h1
      have g6 : 6 * (#(grp c (E.toFinset ∪ l1.toFinset) i) : ℝ) *
          (0 + ((#(placed c (E.toFinset ∪ l1.toFinset)) : ℝ) - #(placed c E.toFinset))) ≤
          6 * K0 * (K0 * log N) := by
        gcongr ?_ * ?_
        · linarith
        · linarith
      linarith)
  have hA : upTo E Cp b 0 = E.toFinset ∪ Cp.toFinset := by simp [upTo]
  have hcol : ∀ w, In (upTo E Cp b 0) (c w) → χ (val t2 (c w)) = Sum.inr 0 ∨
      (χ (val t2 (c w)) = Sum.inr 1 ∧ w ∉ placed c E.toFinset) := by
    intro w hw
    rw [hA] at hw
    by_cases h : w ∈ placed c E.toFinset
    · left
      rw [val_congr fun i hi => b2 i (by_contra fun h' => hi (mem_placed.1 h i h'))]
      exact a3' w h
    · exact Or.inr ⟨mem_cls.1 (b3 w (mem_placed.2 hw) h), h⟩
  refine ⟨t2, hA ▸ b1, fun w hw h => ?_, fun w hw i _ h => ?_, ?_, ?_⟩
  · rcases hcol w hw with h' | ⟨h', -⟩ <;> rw [h'] at h <;> simp at h
  · rcases hcol w hw with h' | ⟨h', -⟩ <;> rw [h'] at h <;> simp at h
  · have h1 : (placed c (upTo E Cp b 0)).filter (fun w => val t2 (c w) ∈ cls χ (Sum.inr 1)) ⊆
        placed c (E.toFinset ∪ Cp.toFinset) \ placed c E.toFinset := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      refine mem_sdiff.2 ⟨hA ▸ h1, ?_⟩
      rcases hcol w (mem_placed.1 h1) with h' | ⟨-, h'⟩
      · rw [mem_cls, h'] at h2; simp at h2
      · exact h'
    have h2 := Finset.card_sdiff_add_card_eq_card
      (placed_mono c (subset_union_left (s₁ := E.toFinset) (s₂ := Cp.toFinset)))
    have h2' : (#(placed c (E.toFinset ∪ Cp.toFinset) \ placed c E.toFinset) : ℝ) +
      #(placed c E.toFinset) = #(placed c (E.toFinset ∪ Cp.toFinset)) := by exact_mod_cast h2
    have h3 := Finset.card_le_card h1
    have h3' : (#((placed c (upTo E Cp b 0)).filter fun w => val t2 (c w) ∈ cls χ (Sum.inr 1)) : ℝ) ≤
      #(placed c (E.toFinset ∪ Cp.toFinset) \ placed c E.toFinset) := by exact_mod_cast h3
    linarith [O.copied_few]
  · rw [hA]
    have h0 : (#(coll (dd c s CG) ∅ (0 : ι → ZMod N)) : ℝ) ≤ β * N ^ 2 := by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun δ hδ => ?_)) O.few_eq
      refine mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩
      exact (mem_filter.1 (mem_filter.1 hδ).1).2 i (Finset.notMem_empty i)
    have h1 := cg_sq O E.toFinset
    have h2 := cg_sq O (E.toFinset ∪ Cp.toFinset)
    have h3 : (0 : ℝ) ≤ #(dec (dd c s CG) ∅) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ #(dec (dd c s CG) E.toFinset) := Nat.cast_nonneg _
    have h5 : (N : ℝ) ^ (15 / 16 : ℝ) * #(coll (dd c s CG) (E.toFinset ∪ Cp.toFinset) t2) ≤
        (N : ℝ) ^ (15 / 16 : ℝ) * (β * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ)) := by
      have e : (N : ℝ) ^ (15 / 16 : ℝ) * (β * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ)) =
          (N : ℝ) ^ (15 / 16 : ℝ) * (β * N ^ 2) + 48 * (K0 ^ 2 * N ^ 2) := by field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left h0 ha.le
      linarith
    exact le_of_mul_le_mul_left h5 ha

end CubeTiling
