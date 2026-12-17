import PathDefs
open Classical Finset
noncomputable section
namespace KN
open Rooted
def wordEquiv (s k : ℕ) : W s k ≃ ↥((range s).powersetCard k) where
  toFun a := ⟨(range s).filter (fun i => a.1 i = 1), by
    rw [mem_powersetCard]
    refine ⟨filter_subset _ _, ?_⟩
    have h1 : ∑ i ∈ range s, a.1 i = ∑ i ∈ range s, if a.1 i = 1 then (1:ℤ) else 0 :=
      Finset.sum_congr rfl (fun i _ => by rcases a.2.1 i with h | h <;> simp [h])
    rw [Finset.sum_boole] at h1
    have h2 := h1.symm.trans a.2.2.2
    exact_mod_cast h2⟩
  invFun x := ⟨fun i => if i ∈ x.1 then (1:ℤ) else 0, by
    have hx := mem_powersetCard.1 x.2
    have hsub : x.1 ⊆ range s := hx.1
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ x.1 <;> simp [h]
    · intro i hi
      have : i ∉ x.1 := fun h => by
        have := mem_range.1 (hsub h)
        omega
      simp [this]
    · rw [Finset.sum_ite_mem, inter_eq_right.2 hsub]
      simp [hx.2]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    show (if i ∈ (range s).filter (fun j => a.1 j = 1) then (1:ℤ) else 0) = a.1 i
    by_cases hi : i < s
    · rcases a.2.1 i with h | h <;> simp [h, hi]
    · simp [hi, a.2.2.1 i (not_lt.1 hi)]
  right_inv x := by
    apply Subtype.ext
    ext i
    have hsub : x.1 ⊆ range s := (mem_powersetCard.1 x.2).1
    show i ∈ (range s).filter (fun j => (if j ∈ x.1 then (1:ℤ) else 0) = 1) ↔ i ∈ x.1
    by_cases hi : i ∈ x.1
    · simp [hi, mem_range.1 (hsub hi)]
    · simp [hi]

instance finiteW (s k : ℕ) : Finite (W s k) :=
  Finite.of_equiv _ (wordEquiv s k).symm

theorem word_card (s k : ℕ) : Nat.card (W s k) = s.choose k := by
  rw [Nat.card_congr (wordEquiv s k), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_powersetCard, card_range]

instance finiteX (m n : ℕ) : Finite (X m n) := by
  refine Finite.of_injective
    (β := W (m+n) n × W (m+n) n × W (m+n) n)
    (fun t => (⟨t.1.1, t.2.1⟩, ⟨t.1.2.1, t.2.2.1⟩, ⟨t.1.2.2, t.2.2.2.1⟩)) ?_
  rintro ⟨⟨a, b, c⟩, hp⟩ ⟨⟨a', b', c'⟩, hp'⟩ h
  simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

end KN
