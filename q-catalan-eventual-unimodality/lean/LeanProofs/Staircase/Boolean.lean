/-
Staircase unimodality, V3 core (Codex check 15): on functions f supported on k-subsets of an N-set (k ≥ 1),
  ∑_{|Y|=k+1} (Uf)(Y)^2 = ∑_{|C|=k-1} (Df)(C)^2 + (N - 2k) ∑_{|A|=k} f(A)^2,
with (Uf)(Y) = ∑_{A ⊆ Y, |A|=k} f(A) and (Df)(C) = ∑_{A ⊇ C, |A|=k} f(A). Hence U is injective when 2k < N
(this replaces the citation of Gottlieb 1966 / Kantor 1972).
-/
import Mathlib

namespace Staircase.Boolean

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Subsets of `T` of size `m`, as a filter of all `m`-sets. -/
lemma card_subsets_of (m : ℕ) (T : Finset α) :
    (((univ : Finset α).powersetCard m).filter (fun C => C ⊆ T)).card = T.card.choose m := by
  rw [← card_powersetCard]; congr 1; ext C
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto

/-- `m`-sets containing `S`, when `m ≤ |S|`: exactly one if `|S| = m`, none otherwise. -/
lemma card_supersets_of_le (m : ℕ) (S : Finset α) (hm : m ≤ S.card) :
    (((univ : Finset α).powersetCard m).filter (fun Y => S ⊆ Y)).card = if S.card = m then 1 else 0 := by
  have hsub : ((univ : Finset α).powersetCard m).filter (fun Y => S ⊆ Y) ⊆ {S} := by
    intro Y hY
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hY
    rw [mem_singleton]; exact (eq_of_subset_of_card_le hY.2 (by omega)).symm
  split_ifs with h
  · rw [card_eq_one]; refine ⟨S, subset_antisymm hsub ?_⟩
    intro Y hY; rw [mem_singleton] at hY; subst hY; simp [h]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro Y hY
    have := hsub hY; rw [mem_singleton] at this; subst this
    simp only [mem_filter, mem_powersetCard] at hY; exact h hY.1.2

/-- `(k+1)`-sets containing `A` (`|A| = k`) ↔ elements outside `A`. -/
lemma card_supersets_succ (k : ℕ) (A : Finset α) (hA : A.card = k) :
    (((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y)).card = Fintype.card α - k := by
  have : ((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y) =
      (univ \ A).image (fun x => insert x A) := by
    ext Y
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_sdiff, mem_univ]
    constructor
    · rintro ⟨hY, hAY⟩
      have : (Y \ A).card = 1 := by rw [card_sdiff_of_subset hAY, hY, hA]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp this
      refine ⟨x, ?_, ?_⟩
      · have : x ∈ Y \ A := by rw [hx]; exact mem_singleton_self x
        exact (mem_sdiff.mp this).2
      · rw [← sdiff_union_of_subset hAY, hx]; ext; simp [or_comm]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [card_insert_of_notMem hx, hA], subset_insert x A⟩
  rw [this, card_image_of_injOn, card_sdiff_of_subset (subset_univ _), card_univ, hA]
  intro x hx y hy hxy
  simp only [coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, mem_coe, true_and] at hx hy
  simp only at hxy
  have : x ∈ insert y A := by rw [← hxy]; exact mem_insert_self x A
  rcases mem_insert.mp this with h | h
  · exact h
  · exact absurd h hx

/-- The pair count: (# (k+1)-sets ⊇ A ∪ B) − (# (k−1)-sets ⊆ A ∩ B) = (N − 2k) [A = B]. -/
lemma count_diff (k : ℕ) (hk : 1 ≤ k) (A B : Finset α) (hA : A.card = k) (hB : B.card = k) :
    ((((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y ∧ B ⊆ Y)).card : ℤ) -
      (((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∧ C ⊆ B)).card =
      if A = B then (Fintype.card α : ℤ) - 2 * k else 0 := by
  have hU : ((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y ∧ B ⊆ Y) =
      ((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ∪ B ⊆ Y) := by
    ext Y; simp [union_subset_iff]
  have hD : ((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∧ C ⊆ B) =
      ((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∩ B) := by
    ext C; simp [subset_inter_iff]
  rw [hU, hD, card_subsets_of]
  have hsum : (A ∪ B).card + (A ∩ B).card = 2 * k := by rw [card_union_add_card_inter, hA, hB]; ring
  by_cases hAB : A = B
  · subst hAB
    simp only [union_self, inter_self, if_true]
    rw [card_supersets_succ k A hA, hA, Nat.choose_symm_of_eq_add (show k = (k - 1) + 1 by omega),
      Nat.choose_one_right]
    push_cast [show k ≤ Fintype.card α from hA ▸ card_le_univ A]; ring
  · simp only [hAB, if_false]
    have hlt : k + 1 ≤ (A ∪ B).card := by
      by_contra h
      push Not at h
      have h1 : A ∪ B = A := (eq_of_subset_of_card_le subset_union_left (by omega)).symm
      have h2 : A ∪ B = B := (eq_of_subset_of_card_le subset_union_right (by omega)).symm
      exact hAB (h1.symm.trans h2)
    rw [card_supersets_of_le (k + 1) (A ∪ B) hlt]
    split_ifs with h
    · rw [show (A ∩ B).card = k - 1 by omega, Nat.choose_self]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Up map: `(Uf)(Y) = ∑_{A ⊆ Y, |A| = k} f A`. -/
def up (k : ℕ) (f : Finset α → ℝ) (Y : Finset α) : ℝ :=
  ∑ A ∈ (univ : Finset α).powersetCard k, if A ⊆ Y then f A else 0

/-- Down map: `(Df)(C) = ∑_{A ⊇ C, |A| = k} f A`. -/
def down (k : ℕ) (f : Finset α → ℝ) (C : Finset α) : ℝ :=
  ∑ A ∈ (univ : Finset α).powersetCard k, if C ⊆ A then f A else 0

lemma sq_sum_ite (P : Finset (Finset α)) (q : Finset α → Prop) [DecidablePred q] (f : Finset α → ℝ) :
    (∑ A ∈ P, if q A then f A else 0) ^ 2 =
      ∑ A ∈ P, ∑ B ∈ P, if q A ∧ q B then f A * f B else 0 := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  by_cases hA : q A <;> by_cases hB : q B <;> simp [hA, hB]

/-- **Boolean-lattice norm identity** (`k ≥ 1`):
`∑_{|Y|=k+1} (Uf Y)^2 = ∑_{|C|=k-1} (Df C)^2 + (N - 2k) ∑_{|A|=k} (f A)^2`. -/
theorem norm_identity (k : ℕ) (hk : 1 ≤ k) (f : Finset α → ℝ) :
    ∑ Y ∈ (univ : Finset α).powersetCard (k + 1), up k f Y ^ 2 =
      ∑ C ∈ (univ : Finset α).powersetCard (k - 1), down k f C ^ 2 +
        ((Fintype.card α : ℝ) - 2 * k) * ∑ A ∈ (univ : Finset α).powersetCard k, f A ^ 2 := by
  set P := (univ : Finset α).powersetCard k
  have hU : ∑ Y ∈ (univ : Finset α).powersetCard (k + 1), up k f Y ^ 2 =
      ∑ A ∈ P, ∑ B ∈ P, f A * f B *
        ((((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y ∧ B ⊆ Y)).card : ℝ) := by
    unfold up
    simp_rw [sq_sum_ite]
    rw [sum_comm]; refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun B _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    split_ifs <;> simp
  have hD : ∑ C ∈ (univ : Finset α).powersetCard (k - 1), down k f C ^ 2 =
      ∑ A ∈ P, ∑ B ∈ P, f A * f B *
        ((((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∧ C ⊆ B)).card : ℝ) := by
    unfold down
    simp_rw [sq_sum_ite]
    rw [sum_comm]; refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun B _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun C _ => ?_
    split_ifs <;> simp
  rw [hU, hD, mul_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  refine sum_congr rfl fun A hA => ?_
  rw [← sum_sub_distrib]
  have hAk : A.card = k := (mem_powersetCard.mp hA).2
  have : ∀ B ∈ P, f A * f B *
      ((((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y ∧ B ⊆ Y)).card : ℝ) -
      f A * f B * ((((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∧ C ⊆ B)).card : ℝ) =
      if A = B then ((Fintype.card α : ℝ) - 2 * k) * f A ^ 2 else 0 := by
    intro B hB
    have hBk : B.card = k := (mem_powersetCard.mp hB).2
    have hc := count_diff k hk A B hAk hBk
    have hc' : ((((univ : Finset α).powersetCard (k + 1)).filter (fun Y => A ⊆ Y ∧ B ⊆ Y)).card : ℝ) -
        ((((univ : Finset α).powersetCard (k - 1)).filter (fun C => C ⊆ A ∧ C ⊆ B)).card : ℝ) =
        if A = B then (Fintype.card α : ℝ) - 2 * k else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hc
      push_cast at this; rw [this]
    rw [← mul_sub, hc']
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl this, sum_ite_eq P A]
  simp [hA]

/-- **Injectivity of the up map** for `1 ≤ k`, `2k < N`: if `Uf = 0` on `(k+1)`-sets then `f = 0` on `k`-sets. -/
theorem up_injective (k : ℕ) (hk : 1 ≤ k) (hN : 2 * k < Fintype.card α) (f : Finset α → ℝ)
    (h0 : ∀ Y ∈ (univ : Finset α).powersetCard (k + 1), up k f Y = 0) :
    ∀ A ∈ (univ : Finset α).powersetCard k, f A = 0 := by
  have hid := norm_identity k hk f
  have hl : ∑ Y ∈ (univ : Finset α).powersetCard (k + 1), up k f Y ^ 2 = 0 :=
    sum_eq_zero fun Y hY => by rw [h0 Y hY]; ring
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) - 2 * k := by
    have : ((2 * k : ℕ) : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  have hD : 0 ≤ ∑ C ∈ (univ : Finset α).powersetCard (k - 1), down k f C ^ 2 :=
    sum_nonneg fun C _ => sq_nonneg _
  have hS : ∑ A ∈ (univ : Finset α).powersetCard k, f A ^ 2 = 0 := by
    have hS0 : 0 ≤ ∑ A ∈ (univ : Finset α).powersetCard k, f A ^ 2 := sum_nonneg fun A _ => sq_nonneg _
    nlinarith
  intro A hA
  have := (sum_eq_zero_iff_of_nonneg (fun A _ => sq_nonneg (f A))).mp hS A hA
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

end Staircase.Boolean
