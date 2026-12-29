import LeanProofs.PairwiseAveragingFull.Challenge

/-!
# Pairwise averaging: general facts about moves

Moves commute with relabelling the positions and with affine maps `t ↦ c t + d`; they preserve the sum. A
simultaneous family of disjoint moves (an involution of the positions) is reachable, and a solvable list stays
solvable when every entry is doubled into two copies.
-/

namespace PairwiseAveragingFull

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem step_move {x : α → ℚ} {i j : α} (h : i ≠ j) : Reachable x (move x i j) :=
  Relation.ReflTransGen.single ⟨i, j, h, rfl⟩

theorem Reachable.trans' {x y z : α → ℚ} (h1 : Reachable x y) (h2 : Reachable y z) : Reachable x z :=
  Relation.ReflTransGen.trans h1 h2

theorem Reachable.refl' (x : α → ℚ) : Reachable x x := Relation.ReflTransGen.refl

theorem solvable_of_reachable {x y : α → ℚ} (h : Reachable x y) (hy : Solvable y) : Solvable x := by
  obtain ⟨z, hz, hc⟩ := hy
  exact ⟨z, h.trans' hz, hc⟩

theorem solvable_of_const {x : α → ℚ} (h : ∀ i j, x i = x j) : Solvable x :=
  ⟨x, Reachable.refl' x, h⟩

/-! ### Relabelling -/

theorem move_comp_equiv (e : α ≃ β) (x : β → ℚ) (i j : α) :
    move (x ∘ e) i j = move x (e i) (e j) ∘ e := by
  funext a
  simp only [move, Function.comp, e.apply_eq_iff_eq]

theorem reachable_comp (e : α ≃ β) {x y : β → ℚ} (h : Reachable x y) : Reachable (x ∘ e) (y ∘ e) := by
  induction h with
  | refl => exact Reachable.refl' _
  | @tail u _ _ hs ih =>
    obtain ⟨i, j, hij, rfl⟩ := hs
    refine ih.trans' ?_
    have := step_move (x := u ∘ e) (e.symm.injective.ne hij)
    rwa [move_comp_equiv, e.apply_symm_apply, e.apply_symm_apply] at this

theorem solvable_comp_iff (e : α ≃ β) (x : β → ℚ) : Solvable (x ∘ e) ↔ Solvable x := by
  constructor
  · rintro ⟨y, hy, hc⟩
    have := reachable_comp e.symm hy
    have hx : (x ∘ e) ∘ e.symm = x := by funext b; simp
    rw [hx] at this
    exact ⟨_, this, fun i j => hc _ _⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨_, reachable_comp e hy, fun i j => hc _ _⟩

theorem solvable_comp_swap (x : α → ℚ) (a b : α) :
    Solvable (x ∘ Equiv.swap a b) ↔ Solvable x := solvable_comp_iff _ x

/-! ### Affine maps -/

theorem move_affine (x : α → ℚ) (c d : ℚ) (i j : α) :
    move (fun a => c * x a + d) i j = fun a => c * move x i j a + d := by
  funext a
  simp only [move]
  split_ifs <;> ring

theorem reachable_affine {x y : α → ℚ} (c d : ℚ) (h : Reachable x y) :
    Reachable (fun a => c * x a + d) (fun a => c * y a + d) := by
  induction h with
  | refl => exact Reachable.refl' _
  | tail _ hs ih =>
    obtain ⟨i, j, hij, rfl⟩ := hs
    refine ih.trans' ?_
    rw [← move_affine]
    exact step_move hij

theorem solvable_affine_iff {x : α → ℚ} {c : ℚ} (hc : c ≠ 0) (d : ℚ) :
    Solvable (fun a => c * x a + d) ↔ Solvable x := by
  constructor
  · rintro ⟨y, hy, hk⟩
    have := reachable_affine c⁻¹ (-(c⁻¹ * d)) hy
    have hx : (fun a => c⁻¹ * (c * x a + d) + -(c⁻¹ * d)) = x := by
      funext a; field_simp; ring
    rw [hx] at this
    refine ⟨_, this, fun i j => ?_⟩
    simp only [hk i j]
  · rintro ⟨y, hy, hk⟩
    exact ⟨_, reachable_affine c d hy, fun i j => by simp only [hk i j]⟩

theorem solvable_smul_iff {x : α → ℚ} {c : ℚ} (hc : c ≠ 0) :
    Solvable (fun a => c * x a) ↔ Solvable x := by
  have := solvable_affine_iff (x := x) hc 0
  simpa using this

theorem solvable_add_const_iff (x : α → ℚ) (d : ℚ) : Solvable (fun a => x a + d) ↔ Solvable x := by
  have := solvable_affine_iff (x := x) one_ne_zero d
  simpa using this

/-! ### The sum -/

theorem sum_move [Fintype α] (x : α → ℚ) {i j : α} (hij : i ≠ j) : ∑ a, move x i j a = ∑ a, x a := by
  have key : ∀ a, move x i j a = x a + (if a = i then (x j - x i) / 2 else 0)
      + (if a = j then (x i - x j) / 2 else 0) := by
    intro a
    simp only [move]
    by_cases hi : a = i
    · subst hi; simp [hij]; ring
    · by_cases hj : a = j
      · subst hj; simp [hi]; ring
      · simp [hi, hj]
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

theorem sum_reachable [Fintype α] {x y : α → ℚ} (h : Reachable x y) : ∑ a, y a = ∑ a, x a := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨i, j, hij, rfl⟩ := hs
    rw [sum_move _ hij, ih]

/-! ### Disjoint moves at once -/

/-- Averaging every position with its partner under an involution is reachable. -/
theorem reachable_involution [Finite α] (x : α → ℚ) (σ : α → α) (hσ : ∀ a, σ (σ a) = a) :
    Reachable x (fun a => (x a + x (σ a)) / 2) := by
  classical
  have := Fintype.ofFinite α
  suffices H : ∀ (m : ℕ) (S : Finset α), S.card = m → (∀ a ∈ S, σ a ∈ S) →
      Reachable x (fun a => if a ∈ S then (x a + x (σ a)) / 2 else x a) by
    have := H _ univ rfl (fun a _ => mem_univ _)
    simpa using this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS hcl
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using Reachable.refl' x
  by_cases hfix : σ a = a
  · have hcl' : ∀ b ∈ S.erase a, σ b ∈ S.erase a := by
      intro b hb
      refine mem_erase.mpr ⟨fun h => ?_, hcl b (mem_of_mem_erase hb)⟩
      have : b = a := by rw [← hσ b, h, hfix]
      exact (ne_of_mem_erase hb) this
    have := ih _ (by rw [← hS, card_erase_of_mem ha]; have := card_pos.mpr ⟨a, ha⟩; omega)
      (S.erase a) rfl hcl'
    convert this using 2 with b
    by_cases hb : b = a
    · subst hb; simp [hfix, ha]
    · simp [mem_erase, hb]
  · set T := (S.erase a).erase (σ a)
    have hσa : σ a ∈ S.erase a := mem_erase.mpr ⟨hfix, hcl a ha⟩
    have hT : T.card + 2 = S.card := by
      rw [card_erase_of_mem hσa, card_erase_of_mem ha]
      have : 2 ≤ S.card := by
        have := card_le_card (s := {a, σ a}) (by
          intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact ha
          · rw [mem_singleton.mp hb]; exact hcl a ha)
        rwa [card_pair (Ne.symm hfix)] at this
      omega
    have hclT : ∀ b ∈ T, σ b ∈ T := by
      intro b hb
      have hb1 : b ≠ σ a := ne_of_mem_erase hb
      have hb2 : b ≠ a := ne_of_mem_erase (mem_of_mem_erase hb)
      have hbS : b ∈ S := mem_of_mem_erase (mem_of_mem_erase hb)
      refine mem_erase.mpr ⟨fun h => hb2 ?_, mem_erase.mpr ⟨fun h => hb1 ?_, hcl b hbS⟩⟩
      · rw [← hσ b, h, hσ]
      · rw [← hσ b, h]
    have h1 := ih T.card (by omega) T rfl hclT
    refine h1.trans' ?_
    have hmv := step_move (x := fun b => if b ∈ T then (x b + x (σ b)) / 2 else x b) (Ne.symm hfix)
    convert hmv using 1
    funext b
    have haT : a ∉ T := fun h => (ne_of_mem_erase (mem_of_mem_erase h)) rfl
    have hσaT : σ a ∉ T := fun h => (ne_of_mem_erase h) rfl
    simp only [move, haT, hσaT, ite_false]
    by_cases hb1 : b = σ a
    · subst hb1; simp [hcl a ha, hσ]; ring
    · by_cases hb2 : b = a
      · subst hb2; simp [ha]
      · have : b ∈ T ↔ b ∈ S := by simp [T, mem_erase, hb1, hb2]
        simp [hb1, hb2, this]

/-! ### Doubling every entry -/

theorem reachable_double {w w' : β → ℚ} (h : Reachable w w') :
    Reachable (fun p : β × Bool => w p.1) (fun p => w' p.1) := by
  induction h with
  | refl => exact Reachable.refl' _
  | tail _ hs ih =>
    rename_i u v _
    obtain ⟨i, j, hij, rfl⟩ := hs
    refine ih.trans' ?_
    have h1 : ((i, false) : β × Bool) ≠ (j, false) := by simp [hij]
    have h2 : ((i, true) : β × Bool) ≠ (j, true) := by simp [hij]
    have := (step_move (x := fun p : β × Bool => u p.1) h1).trans' (step_move h2)
    convert this using 1
    funext ⟨b, t⟩
    cases t <;> by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [move, hbi, hbj, hij, Ne.symm hij]

/-- A solvable list stays solvable when every entry is doubled. -/
theorem solvable_double {w : β → ℚ} (h : Solvable w) : Solvable (fun p : β × Bool => w p.1) := by
  obtain ⟨y, hy, hc⟩ := h
  exact ⟨_, reachable_double hy, fun p q => hc _ _⟩

end PairwiseAveragingFull
