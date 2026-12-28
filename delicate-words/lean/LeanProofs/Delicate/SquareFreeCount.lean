/-
# Counting the fillings of a gap

`P ++ [a]` and `Q ++ [c]` are the two contexts of a gap, `Q` read from the right, with both end letters
of the gap already changed. `Side` says what is needed from the choice of a cut.
-/
import LeanProofs.Delicate.SquareFreeEst

namespace Delicate.Ternary

open Finset

/-- A cut after `P` with new letter `a`, and a set `S` of continuations of length `A`. -/
structure Side (E : Est) (P : Word) (a : Fin 3) (A : ℕ) (S : Finset Word) : Prop where
  pos : 0 < E.h (P ++ [a])
  path : ∀ t ∈ S, t ∈ paths E.h (P ++ [a]) A
  legal : ∀ t ∈ S, Legal 46 (P ++ [a] ++ t)
  mass : 42 / 100 * H ^ A * E.h (P ++ [a]) ≤ ∑ t ∈ S, E.h (P ++ [a] ++ t)
  noPre : ∀ t ∈ S, ∀ u : Word, 47 ≤ u.length → ∀ r, 1 ≤ r → r ≤ 141 → r ≤ u.length →
    ¬ (u ++ u) <:+ P ++ (a :: t).take r

section
variable {E : Est} {P Q : Word} {a c : Fin 3} {A B : ℕ} {S T : Finset Word}

theorem Side.length (hS : Side E P a A S) {t : Word} (ht : t ∈ S) : t.length = A := by
  classical
  exact mem_words.1 (mem_filter.1 (hS.path t ht)).1

theorem Side.h_pos (hS : Side E P a A S) {t : Word} (ht : t ∈ S) : 0 < E.h (P ++ [a] ++ t) := by
  classical
  have := (mem_filter.1 (hS.path t ht)).2 A le_rfl
  rwa [List.take_of_length_le (hS.length ht).le] at this

/-- The word with the gap filled by `v`. -/
def fillW (P Q : Word) (a c : Fin 3) (v : Word) : Word := P ++ [a] ++ v ++ (Q ++ [c]).reverse

theorem fillW_reverse (P Q : Word) (a c : Fin 3) (v : Word) :
    (fillW P Q a c v).reverse = fillW Q P c a v.reverse := by
  simp [fillW]

open Classical in
/-- The fillings considered: allowed pieces at both ends and no square of period up to 24. -/
noncomputable def fills (P Q : Word) (a c : Fin 3) (A B : ℕ) (S T : Finset Word) : Finset Word :=
  (words (A + 100 + B)).filter fun v => Legal 24 (fillW P Q a c v) ∧ v.take A ∈ S ∧
    v.reverse.take B ∈ T

theorem mem_fills {v : Word} : v ∈ fills P Q a c A B S T ↔ v.length = A + 100 + B ∧
    Legal 24 (fillW P Q a c v) ∧ v.take A ∈ S ∧ v.reverse.take B ∈ T := by
  classical
  simp [fills]

theorem fills_reverse {v : Word} (hv : v ∈ fills P Q a c A B S T) :
    v.reverse ∈ fills Q P c a B A T S := by
  rw [mem_fills] at hv ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨by simp; omega, ?_, h4, by simpa using h3⟩
  rw [← fillW_reverse]
  exact h2.reverse

/-- **Many fillings.** -/
theorem card_fills (hS : Side E P a A S) (hT : Side E Q c B T) :
    221 / 1000 * (42 / 100) ^ 2 * H ^ (A + 100 + B) * E.h (P ++ [a]) * E.h (Q ++ [c]) ≤
      ((fills P Q a c A B S T).card : ℚ) := by
  classical
  set F := (S ×ˢ T).sigma fun ts : Word × Word => bridges (P ++ [a] ++ ts.1) (Q ++ [c] ++ ts.2) 100
  have hcard : F.card ≤ (fills P Q a c A B S T).card := by
    refine card_le_card_of_injOn (fun x => x.1.1 ++ x.2 ++ x.1.2.reverse) ?_ ?_
    · rintro ⟨⟨t, s⟩, b⟩ hx
      simp only [F, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, bridges, mem_filter,
        mem_words] at hx
      obtain ⟨⟨ht, hs⟩, hb, hl⟩ := hx
      have h1 := hS.length ht
      have h2 := hT.length hs
      refine mem_fills.2 ⟨by simp; omega, ?_, ?_, ?_⟩
      · simpa [fillW] using hl
      · simpa [List.append_assoc, ← h1] using ht
      · simpa [List.append_assoc, ← h2] using hs
    · rintro ⟨⟨t, s⟩, b⟩ hx ⟨⟨t', s'⟩, b'⟩ hy hxy
      simp only [F, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, bridges, mem_filter,
        mem_words] at hx hy
      have h1 := hS.length hx.1.1
      have h2 := hS.length hy.1.1
      simp only [List.append_assoc] at hxy
      obtain ⟨rfl, h3⟩ := List.append_inj hxy (by omega)
      obtain ⟨rfl, h4⟩ := List.append_inj h3 (by omega)
      simp only [List.reverse_inj] at h4
      subst h4; rfl
  refine le_trans ?_ (by exact_mod_cast hcard : (F.card : ℚ) ≤ _)
  rw [card_sigma]
  push_cast
  calc _ = 221 / 1000 * H ^ 100 * ((42 / 100 * H ^ A * E.h (P ++ [a])) *
        (42 / 100 * H ^ B * E.h (Q ++ [c]))) := by ring
    _ ≤ 221 / 1000 * H ^ 100 * ((∑ t ∈ S, E.h (P ++ [a] ++ t)) * ∑ s ∈ T, E.h (Q ++ [c] ++ s)) := by
        have := H_pos
        have := hS.pos
        have := hT.pos
        gcongr
        · exact sum_nonneg fun _ _ => E.h_nonneg _
        · exact hS.mass
        · exact hT.mass
    _ = ∑ x ∈ S ×ˢ T, 221 / 1000 * H ^ 100 * E.h (P ++ [a] ++ x.1) * E.h (Q ++ [c] ++ x.2) := by
        rw [sum_mul_sum, ← sum_product', mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        rw [mem_product] at hx
        exact E.bridge_low _ _ (hS.h_pos hx.1) (hT.h_pos hx.2)

/-- A square of period at most 46 in a filling lies well inside the gap. -/
theorem split_small (hS : Side E P a A S) (hT : Side E Q c B T) (hA : 191 ≤ A) (hB : 191 ≤ B)
    {v u X Y : Word} (hv : v ∈ fills P Q a c A B S T) (hu : u ≠ []) (hu46 : u.length ≤ 46)
    (h : fillW P Q a c v = X ++ (u ++ u) ++ Y) :
    ∃ v₁ v₂, v = v₁ ++ (u ++ u) ++ v₂ ∧ A < v₁.length + 2 * u.length ∧
      B < v₂.length + 2 * u.length := by
  have hv' := mem_fills.1 hv
  -- the square ends after the left piece
  have left : ∀ {P Q : Word} {a c : Fin 3} {A B : ℕ} {S T : Finset Word} {v X Y u : Word},
      Side E P a A S → v ∈ fills P Q a c A B S T → u ≠ [] → u.length ≤ 46 →
      fillW P Q a c v = X ++ (u ++ u) ++ Y → P.length + 1 + A < X.length + 2 * u.length := by
    intro P Q a c A B S T v X Y u hS hv hu hu46 h
    have hv' := mem_fills.1 hv
    by_contra hcon
    have hl := hS.legal _ hv'.2.2.1
    refine hl u hu hu46 ?_
    have e1 : (fillW P Q a c v).take (P.length + 1 + A) = P ++ [a] ++ v.take A := by
      have : (P ++ [a]).length = P.length + 1 := by simp
      rw [fillW, List.append_assoc, List.take_append, List.take_of_length_le (by simp)]
      rw [this, Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
    rw [← e1, h, List.take_append]
    have : (X ++ (u ++ u)).length ≤ P.length + 1 + A := by simp; omega
    rw [List.take_of_length_le this]
    exact ⟨X, Y.take _, rfl⟩
  have h1 := left hS hv hu hu46 h
  have h2 := left hT (fills_reverse hv) (u := u.reverse) (X := Y.reverse) (Y := X.reverse)
    (by simpa using hu) (by simpa using hu46) (by rw [← fillW_reverse, h]; simp)
  simp only [List.length_reverse] at h2
  have hlen := congrArg List.length h
  simp only [fillW, List.length_append, List.length_reverse, List.length_singleton] at hlen
  rw [fillW, List.append_assoc, List.append_assoc X] at h
  obtain ⟨v₁, rfl⟩ : ∃ v₁, X = P ++ [a] ++ v₁ := by
    refine ⟨X.drop (P ++ [a]).length, ?_⟩
    have := congrArg (List.take (P ++ [a]).length) h
    rw [List.take_left, List.take_append_of_le_length (by simp; omega)] at this
    conv_lhs => rw [← List.take_append_drop (P ++ [a]).length X, ← this]
  rw [List.append_assoc (P ++ [a]), List.append_cancel_left_eq] at h
  have h' := congrArg List.reverse h
  obtain ⟨w, hw⟩ : ∃ w, Y.reverse = Q ++ [c] ++ w := by
    refine ⟨Y.reverse.drop (Q ++ [c]).length, ?_⟩
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at h'
    have := congrArg (List.take (Q ++ [c]).length) h'
    rw [← List.append_assoc Q, List.take_left, List.take_append_of_le_length (by simp; omega)] at this
    conv_lhs => rw [← List.take_append_drop (Q ++ [c]).length Y.reverse, ← this]
  have hY : Y = w.reverse ++ (Q ++ [c]).reverse := by
    rw [← List.reverse_reverse Y, hw]; simp
  subst hY
  refine ⟨v₁, w.reverse, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc, List.append_cancel_right_eq] at h
    exact h
  · simp at h1; omega
  · simp at h2 ⊢; omega

end
end Delicate.Ternary
