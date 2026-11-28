import Mathlib

/-!
# Cycles of a permutation as sets, and their number

The note puts data on the cycles of a permutation `π` (decorations, signs, colours) and counts cycles (Steps 1 to 3
of Section 4). Here a cycle is a set of points, fixed points included: `cyc π x` is the cycle through `x`, `cycles π`
the set of all cycles, and `ncyc π` their number.

* `card_cycles`: `ncyc π` is the number of parts of `π.partition` (the cycle type with the fixed points added).
* `neg_one_pow_ncyc`: `(-1)^(ncyc π) = (-1)^|α| · sign π`, so the parity of the number of cycles is read off the sign.
* `neg_one_pow_ncyc_mul_swap`: composing with a transposition changes the number of cycles by one, in parity; this is
  the merge-or-split of Step 3.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycle of `π` through `x`, as a set of points (`{x}` when `x` is fixed). -/
def cyc (π : Perm α) (x : α) : Finset α := univ.filter (π.SameCycle x)

/-- The cycles of `π`. -/
def cycles (π : Perm α) : Finset (Finset α) := univ.image (cyc π)

/-- The number of cycles of `π`, fixed points included. -/
def ncyc (π : Perm α) : ℕ := (cycles π).card

lemma mem_cyc {π : Perm α} {x y : α} : y ∈ cyc π x ↔ π.SameCycle x y := by simp [cyc]

lemma cyc_of_fixed {π : Perm α} {x : α} (hx : π x = x) : cyc π x = {x} := by
  ext y
  rw [mem_cyc, mem_singleton]
  exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ SameCycle.refl _ _⟩

lemma cyc_of_mem_support {π : Perm α} {x : α} (hx : x ∈ π.support) : cyc π x = (π.cycleOf x).support := by
  ext y
  rw [mem_cyc, mem_support_cycleOf_iff]
  exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩

/-- The cycles are the fixed points, as singletons, and the supports of the cycle factors. -/
lemma cycles_eq (π : Perm α) :
    cycles π = (univ.filter fun x => π x = x).image (fun x => {x}) ∪ π.cycleFactorsFinset.image support := by
  ext C
  simp only [cycles, mem_image, mem_univ, true_and, mem_union, mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : π x = x
    · exact Or.inl ⟨x, hx, (cyc_of_fixed hx).symm⟩
    · have hs : x ∈ π.support := mem_support.2 hx
      exact Or.inr ⟨π.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.2 hs, (cyc_of_mem_support hs).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨x, cyc_of_fixed hx⟩
    · obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
      have hsa : a ∈ π.support := mem_cycleFactorsFinset_support_le hc ha
      refine ⟨a, ?_⟩
      rw [cyc_of_mem_support hsa, ← (eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc a).2 ha]

lemma card_cycleFactorsFinset_eq (π : Perm α) : π.cycleFactorsFinset.card = Multiset.card π.cycleType := by
  rw [cycleType_def, Multiset.card_map]; rfl

/-- The number of cycles is the number of parts of the cycle type with the fixed points added. -/
theorem card_cycles (π : Perm α) : ncyc π = Multiset.card π.partition.parts := by
  rw [ncyc, cycles_eq, card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun a b h => singleton_injective h)]
    rw [card_image_of_injOn]
    · rw [parts_partition, Multiset.card_add, Multiset.card_replicate, card_cycleFactorsFinset_eq, add_comm]
      congr 1
      rw [← card_compl]
      congr 1
      ext x; simp
    · intro c hc d hd h
      obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 (mem_coe.1 hc)).1.nonempty_support
      have h1 := (eq_cycleOf_of_mem_cycleFactorsFinset_iff π c (mem_coe.1 hc) a).2 ha
      have h2 := (eq_cycleOf_of_mem_cycleFactorsFinset_iff π d (mem_coe.1 hd) a).2 (h ▸ ha)
      rw [h1, h2]
  · rw [disjoint_left]
    intro C h1 h2
    simp only [mem_image, mem_filter, mem_univ, true_and] at h1 h2
    obtain ⟨x, -, rfl⟩ := h1
    obtain ⟨c, hc, hcx⟩ := h2
    have := (mem_cycleFactorsFinset_iff.1 hc).1.two_le_card_support
    rw [hcx, card_singleton] at this
    omega

/-- The parity of the number of cycles is read off the sign. -/
theorem neg_one_pow_ncyc (π : Perm α) :
    (-1 : ℤ) ^ ncyc π = (-1) ^ Fintype.card α * (sign π : ℤ) := by
  rw [card_cycles, parts_partition, Multiset.card_add, Multiset.card_replicate, sign_of_cycleType,
    sum_cycleType]
  have hle : #π.support ≤ Fintype.card α := card_le_univ _
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = #π.support + k := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  rw [hk, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add, pow_add, pow_add]
  have : ((-1 : ℤ) ^ #π.support) * (-1) ^ #π.support = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc (-1 : ℤ) ^ Multiset.card π.cycleType * (-1) ^ k
      = ((-1) ^ #π.support * (-1) ^ #π.support) * ((-1) ^ k * (-1) ^ Multiset.card π.cycleType) := by
        rw [this]; ring
    _ = _ := by ring

/-- Composing with a transposition merges two cycles or splits one: the parity of the number of cycles flips. -/
theorem neg_one_pow_ncyc_mul_swap (π : Perm α) {x y : α} (hxy : x ≠ y) :
    (-1 : ℤ) ^ ncyc (π * swap x y) = -(-1) ^ ncyc π := by
  rw [neg_one_pow_ncyc, neg_one_pow_ncyc, Perm.sign_mul, sign_swap hxy]
  push_cast; ring

end Commutator84
