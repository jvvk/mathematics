import Orbit84
import Slice84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem exists_B {k : ℕ} (hk : k+1 < n) :
    ∃ B : Sub n, B.card = k+1 ∧ ∃ a, a ∈ B ∧ ∃ x, x ∉ B := by
  have h0 : (sets n (k+1)).Nonempty :=
    Finset.card_pos.mp (by rw [card_sets]; exact Nat.choose_pos (by omega))
  obtain ⟨B, hB⟩ := h0
  rw [mem_sets] at hB
  have h1 : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := h1
  have h2 : (Bᶜ).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  obtain ⟨x, hx⟩ := h2
  exact ⟨B, hB, a, ha, x, Finset.mem_compl.mp hx⟩

theorem diag_exists {k : ℕ} (hk : k+1 < n) : (slice n (k+1) (k+1) 0 0).Nonempty := by
  obtain ⟨B, hB, a, ha, x, hx⟩ := exists_B hk
  refine ⟨(B, B), ?_⟩
  simp only [slice, mem_filter, mem_product, mem_sets]
  exact ⟨⟨hB, hB⟩, by simp⟩

theorem nested_exists {k : ℕ} (hk : k+1 < n) : (slice n (k+1) k 1 0).Nonempty := by
  obtain ⟨B, hB, a, ha, x, hx⟩ := exists_B hk
  refine ⟨(B, B.erase a), ?_⟩
  have h1 : B \ B.erase a = {a} := by
    ext y
    simp only [mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 ⟨hne, h1⟩
    · intro h
      rw [h]
      exact ⟨ha, fun h => h.1 rfl⟩
  have h2 : B.erase a \ B = ∅ := sdiff_eq_empty_iff_subset.mpr (erase_subset a B)
  simp only [slice, mem_filter, mem_product, mem_sets]
  refine ⟨⟨hB, ?_⟩, ?_, ?_⟩
  · rw [card_erase_of_mem ha]; omega
  · rw [h1]; simp
  · rw [h2]; simp

theorem adj_exists {k : ℕ} (hk : k+1 < n) : (slice n (k+1) (k+1) 1 1).Nonempty := by
  obtain ⟨B, hB, a, ha, x, hx⟩ := exists_B hk
  have hxe : x ∉ B.erase a := fun h => hx (mem_of_mem_erase h)
  refine ⟨(B, insert x (B.erase a)), ?_⟩
  have h1 : B \ insert x (B.erase a) = {a} := by
    ext y
    simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 (Or.inr ⟨hne, h1⟩)
    · intro h
      rw [h]
      refine ⟨ha, ?_⟩
      rintro (h | h)
      · exact hx (h ▸ ha)
      · exact h.1 rfl
  have h2 : insert x (B.erase a) \ B = {x} := by
    ext y
    simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with h | h
      · exact h
      · exact absurd h.2 h2
    · intro h
      rw [h]
      exact ⟨Or.inl rfl, hx⟩
  simp only [slice, mem_filter, mem_product, mem_sets]
  refine ⟨⟨hB, ?_⟩, ?_, ?_⟩
  · rw [card_insert_of_notMem hxe, card_erase_of_mem ha]; omega
  · rw [h1]; simp
  · rw [h2]; simp

end Long
