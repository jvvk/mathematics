/-
# The three losses

Each lemma bounds the number of fillings that contain a square of a given kind.
-/
import LeanProofs.Delicate.SquareFreeCount

namespace Delicate.Ternary

open Finset

variable {E : Est} {P Q : Word} {a c : Fin 3} {A B : ℕ} {S T : Finset Word}

/-- Union bound over three indices. -/
theorem card_le_sum₃ {ι κ μ β : Type*} {s : Finset β} {I : Finset ι} {U : ι → Finset κ}
    {J : ι → Finset μ} {F : κ → μ → Finset β}
    (h : ∀ v ∈ s, ∃ p ∈ I, ∃ u ∈ U p, ∃ j ∈ J p, v ∈ F u j) :
    (s.card : ℚ) ≤ ∑ p ∈ I, ∑ u ∈ U p, ∑ j ∈ J p, ((F u j).card : ℚ) := by
  classical
  have hsub : s ⊆ I.biUnion fun p => (U p).biUnion fun u => (J p).biUnion fun j => F u j := by
    intro v hv
    simpa only [mem_biUnion, exists_prop] using h v hv
  have : s.card ≤ ∑ p ∈ I, ∑ u ∈ U p, ∑ j ∈ J p, (F u j).card :=
    (card_le_card hsub).trans <| card_biUnion_le.trans <| sum_le_sum fun p _ =>
      card_biUnion_le.trans <| sum_le_sum fun u _ => card_biUnion_le
  exact_mod_cast this

open Classical in
/-- Fillings containing the fixed square `u ++ u` with `j` gap letters before it. -/
theorem card_fixed_square {u : Word} {g j : ℕ} (hP : 0 < E.h (P ++ [a])) (hQ : 0 < E.h (Q ++ [c]))
    (hu : 0 < E.h (u ++ u)) (hu' : 0 < E.h (u ++ u).reverse) (hj : 100 ≤ j)
    (hg : j + 2 * u.length + 100 ≤ g) :
    (((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ v₁ v₂, v = v₁ ++ (u ++ u) ++ v₂ ∧ v₁.length = j).card : ℚ) ≤
    (225 / 1000) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) *
      (E.h (u ++ u) * E.h (u ++ u).reverse / H ^ (2 * u.length)) := by
  set k := g - 2 * u.length - j with hk
  have hcard : ((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ v₁ v₂, v = v₁ ++ (u ++ u) ++ v₂ ∧ v₁.length = j).card ≤
      (bridges (P ++ [a]) (u ++ u).reverse j ×ˢ bridges (Q ++ [c]) (u ++ u) k).card := by
    refine card_le_card_of_injOn (fun v => (v.take j, (v.drop (j + 2 * u.length)).reverse)) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv
      obtain ⟨hvl, hl, v₁, v₂, rfl, h1⟩ := hv
      simp only [List.length_append] at hvl
      have e1 : (v₁ ++ (u ++ u) ++ v₂).take j = v₁ := by simp [← h1]
      have e2 : (v₁ ++ (u ++ u) ++ v₂).drop (j + 2 * u.length) = v₂ := by
        rw [List.drop_append, List.drop_of_length_le (by simp; omega)]
        simp [show j + 2 * u.length - (v₁.length + (u.length + u.length)) = 0 by omega]
      simp only [coe_product, Set.mem_prod, mem_coe, bridges, mem_filter, mem_words, e1, e2,
        List.length_reverse, List.reverse_reverse]
      refine ⟨⟨h1, hl.infix ⟨[], v₂ ++ (Q ++ [c]).reverse, by simp [fillW]⟩⟩, by omega, ?_⟩
      rw [← legal_reverse]
      exact hl.infix ⟨P ++ [a] ++ v₁, [], by simp [fillW]⟩
    · intro v hv v' hv' hvv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv hv'
      obtain ⟨hvl, -, v₁, v₂, rfl, h1⟩ := hv
      obtain ⟨hvl', -, w₁, w₂, rfl, h1'⟩ := hv'
      simp only [Prod.mk.injEq, List.reverse_inj] at hvv
      obtain ⟨h3, h4⟩ := hvv
      have e1 : v₁ = w₁ := by simpa [← h1, h1'.trans h1.symm] using h3
      subst e1
      have e2 : ∀ z : Word, (v₁ ++ (u ++ u) ++ z).drop (j + 2 * u.length) = z := by
        intro z
        rw [List.drop_append, List.drop_of_length_le (by simp; omega)]
        simp [show j + 2 * u.length - (v₁.length + (u.length + u.length)) = 0 by omega]
      rw [e2, e2] at h4
      rw [h4]
  have hH := H_pos
  have b1 := E.bridge_high _ _ j hP hu' hj
  have b2 := E.bridge_high _ _ k hQ hu (by omega)
  calc _ ≤ ((bridges (P ++ [a]) (u ++ u).reverse j ×ˢ bridges (Q ++ [c]) (u ++ u) k).card : ℚ) := by
        exact_mod_cast hcard
    _ = ((bridges (P ++ [a]) (u ++ u).reverse j).card : ℚ) *
        ((bridges (Q ++ [c]) (u ++ u) k).card : ℚ) := by rw [card_product]; push_cast; rfl
    _ ≤ (225 / 1000 * H ^ j * E.h (P ++ [a]) * E.h (u ++ u).reverse) *
        (225 / 1000 * H ^ k * E.h (Q ++ [c]) * E.h (u ++ u)) := by
        gcongr
    _ = _ := by
        rw [show g = j + k + 2 * u.length by omega, pow_add, pow_add]
        field_simp

open Classical in
/-- **Loss from periods 25 to 46.** -/
theorem loss_small (hS : Side E P a A S) (hT : Side E Q c B T) (hA : 191 ≤ A) (hB : 191 ≤ B) :
    (((fills P Q a c A B S T).filter fun v => ∃ u, MinSq u ∧ 25 ≤ u.length ∧ u.length ≤ 46 ∧
      (u ++ u) <:+: fillW P Q a c v).card : ℚ) ≤
    (225 / 1000) ^ 2 * (4 / 10) * H ^ (A + 100 + B) * E.h (P ++ [a]) * E.h (Q ++ [c]) := by
  set g := A + 100 + B with hg
  set F : Word → ℕ → Finset Word := fun u j => (words g).filter fun v =>
    Legal 24 (fillW P Q a c v) ∧ ∃ v₁ v₂, v = v₁ ++ (u ++ u) ++ v₂ ∧ v₁.length = j
  have hsub : ∀ v ∈ (fills P Q a c A B S T).filter (fun v => ∃ u, MinSq u ∧ 25 ≤ u.length ∧
      u.length ≤ 46 ∧ (u ++ u) <:+: fillW P Q a c v),
      ∃ p ∈ Icc 25 46, ∃ u ∈ (words p).filter MinSq, ∃ j ∈ Ico (A + 1 - 2 * p) (A + 100),
        v ∈ F u j := by
    intro v hv
    obtain ⟨hv, u, hu, h25, h46, X, Y, hXY⟩ := mem_filter.1 hv
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := split_small hS hT hA hB hv hu.1 h46 hXY.symm
    have hv' := mem_fills.1 hv
    have hlen := hv'.1
    simp only [List.length_append] at hlen
    exact ⟨u.length, mem_Icc.2 ⟨h25, h46⟩, u, mem_filter.2 ⟨mem_words.2 rfl, hu⟩, v₁.length,
      mem_Ico.2 ⟨by omega, by omega⟩, mem_filter.2 ⟨mem_words.2 hv'.1, hv'.2.1, v₁, v₂, rfl, rfl⟩⟩
  have hN : 0 ≤ (225 / 1000) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) := by
    have := H_pos; have := hS.pos; have := hT.pos; positivity
  calc _ ≤ ∑ p ∈ Icc 25 46, ∑ u ∈ (words p).filter MinSq, ∑ j ∈ Ico (A + 1 - 2 * p) (A + 100),
        ((F u j).card : ℚ) := card_le_sum₃ hsub
    _ ≤ ∑ p ∈ Icc 25 46, ∑ u ∈ (words p).filter MinSq, ∑ _j ∈ Ico (A + 1 - 2 * p) (A + 100),
        (225 / 1000) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) *
          (E.h (u ++ u) * E.h (u ++ u).reverse / H ^ (2 * p)) := by
        refine sum_le_sum fun p hp => sum_le_sum fun u hu => sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hp
        obtain ⟨hup, hum⟩ := mem_filter.1 hu
        rw [mem_words] at hup
        subst hup
        rw [mem_Ico] at hj
        have := E.sq_live u hum hp.1 hp.2
        exact card_fixed_square hS.pos hT.pos this.1 this.2 (by omega) (by omega)
    _ = (225 / 1000) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) *
        ∑ p ∈ Icc (25 : ℕ) 46, ((99 + 2 * p : ℕ) : ℚ) *
          (∑ u ∈ (words p).filter MinSq, E.h (u ++ u) * E.h (u ++ u).reverse) / H ^ (2 * p) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [mem_Icc] at hp
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [show A + 100 - (A + 1 - 2 * p) = 99 + 2 * p by omega, mul_sum, sum_div, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        ring
    _ ≤ (225 / 1000) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) * (4 / 10) :=
        mul_le_mul_of_nonneg_left E.sq_sum.le hN
    _ = _ := by ring

open Classical in
/-- **Squares ending in the gap whose second half lies in it.** The square ends `r` letters after
`P ++ [a]` and has period `p ≤ r`. -/
theorem card_forced_half (hP : 0 < E.h (P ++ [a])) (hQ : 0 < E.h (Q ++ [c])) {g r p : ℕ}
    (hPl : 100 ≤ P.length) (hQl : 100 ≤ Q.length) (hp : 47 ≤ p) (hpr : p ≤ r) (hr : r + 100 ≤ g) :
    (((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ X u, u.length = p ∧ P ++ [a] ++ v.take r = X ++ (u ++ u)).card : ℚ) ≤
    225 / 1000 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) / H ^ p := by
  set P' := P ++ [a] with hP'
  -- the second half of the square, read off from what precedes it
  set lst : Word → Word := fun w => w.drop (w.length - p)
  set k := r - p with hk
  set F := (paths E.h P' k).sigma fun v₁ => bridges (Q ++ [c])
    (P' ++ v₁ ++ lst (P' ++ v₁)) (g - r)
  have key : ∀ v : Word, v.length = g → (∃ X u, u.length = p ∧ P' ++ v.take r = X ++ (u ++ u)) →
      v = v.take k ++ lst (P' ++ v.take k) ++ v.drop r ∧ (lst (P' ++ v.take k)).length = p ∧
        lst (P' ++ v.take k) <:+ P' ++ v.take k := by
    rintro v hv ⟨X, u, hu, h⟩
    have h1 : v.take r = v.take k ++ (v.drop k).take p := by
      rw [show r = k + p by omega, List.take_add]
    rw [h1, ← List.append_assoc, ← List.append_assoc X] at h
    obtain ⟨h2, h3⟩ := List.append_inj' h (by simp; omega)
    have h4 : lst (P' ++ v.take k) = u := by simp [lst, h2, hu]
    refine ⟨?_, h4 ▸ hu, List.drop_suffix _ _⟩
    rw [h4, ← h3, ← h1, List.take_append_drop]
  have hcard : ((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ X u, u.length = p ∧ P' ++ v.take r = X ++ (u ++ u)).card ≤ F.card := by
    refine card_le_card_of_injOn (fun v => ⟨v.take k, (v.drop r).reverse⟩) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv
      obtain ⟨hvl, hl, hsq⟩ := hv
      obtain ⟨h1, h2, h3⟩ := key v hvl hsq
      simp only [F, coe_sigma, Set.mem_sigma_iff, mem_coe]
      constructor
      · refine E.mem_paths (z := v.drop k ++ (Q ++ [c]).reverse) (by simp; omega) ?_
          (by simp [hP']; omega) (by simp; omega)
        have : P' ++ v.take k ++ (v.drop k ++ (Q ++ [c]).reverse) = fillW P Q a c v := by
          rw [fillW, List.append_assoc, ← List.append_assoc (v.take k), List.take_append_drop,
            ← List.append_assoc]
        rwa [this]
      · refine mem_filter.2 ⟨by rw [mem_words]; simp; omega, ?_⟩
        have : Q ++ [c] ++ (v.drop r).reverse ++ (P' ++ v.take k ++ lst (P' ++ v.take k)).reverse =
            (fillW P Q a c v).reverse := by
          conv_rhs => rw [fillW, h1]
          simp [hP']
        rw [this]
        exact hl.reverse
    · intro v hv v' hv' hvv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv hv'
      have h1 := (key v hv.1 hv.2.2).1
      have h2 := (key v' hv'.1 hv'.2.2).1
      simp only [Sigma.mk.injEq, heq_eq_eq, List.reverse_inj] at hvv
      rw [h1, h2, hvv.1, hvv.2]
  have hH := H_pos
  have hterm : ∀ v₁ ∈ paths E.h P' k,
      ((bridges (Q ++ [c]) (P' ++ v₁ ++ lst (P' ++ v₁)) (g - r)).card : ℚ) ≤
        225 / 1000 * H ^ (g - r) * E.h (Q ++ [c]) * E.h (P' ++ v₁) := by
    intro v₁ hv₁
    obtain ⟨hl₁, hpos⟩ := mem_filter.1 hv₁
    have hpos := hpos k le_rfl
    rw [List.take_of_length_le (mem_words.1 hl₁).le] at hpos
    rcases (bridges (Q ++ [c]) (P' ++ v₁ ++ lst (P' ++ v₁)) (g - r)).eq_empty_or_nonempty with
      he | ⟨b, hb⟩
    · rw [he]
      have := E.h_nonneg (Q ++ [c])
      simp only [card_empty, Nat.cast_zero]
      positivity
    · have hleg : Legal 24 (P' ++ v₁ ++ lst (P' ++ v₁)) :=
        legal_reverse.1 ((mem_filter.1 hb).2.infix ⟨Q ++ [c] ++ b, [], by simp⟩)
      have heq : E.h (P' ++ v₁ ++ lst (P' ++ v₁)) = E.h (P' ++ v₁) :=
        E.local47 _ _ (lst (P' ++ v₁)) hleg (hleg.infix ⟨[], lst (P' ++ v₁), by simp⟩)
          (by simp [lst, hP']; omega) (List.suffix_append _ _) (List.drop_suffix _ _)
      have := E.bridge_high (Q ++ [c]) (P' ++ v₁ ++ lst (P' ++ v₁)) (g - r) hQ (heq ▸ hpos)
        (by omega)
      rwa [heq] at this
  calc _ ≤ (F.card : ℚ) := by exact_mod_cast hcard
    _ = ∑ v₁ ∈ paths E.h P' k,
        ((bridges (Q ++ [c]) (P' ++ v₁ ++ lst (P' ++ v₁)) (g - r)).card : ℚ) := by
        rw [card_sigma]; push_cast; rfl
    _ ≤ ∑ v₁ ∈ paths E.h P' k, 225 / 1000 * H ^ (g - r) * E.h (Q ++ [c]) * E.h (P' ++ v₁) :=
        sum_le_sum hterm
    _ = 225 / 1000 * H ^ (g - r) * E.h (Q ++ [c]) * ∑ v₁ ∈ paths E.h P' k, E.h (P' ++ v₁) := by
        rw [mul_sum]
    _ ≤ 225 / 1000 * H ^ (g - r) * E.h (Q ++ [c]) * (H ^ k * E.h P') := by
        gcongr
        exact E.mass_le k P' hP
    _ = _ := by
        rw [show g = (g - r) + k + p by omega, pow_add, pow_add]
        rw [show g - r + k + p - r = g - r by omega]
        field_simp

end Delicate.Ternary
