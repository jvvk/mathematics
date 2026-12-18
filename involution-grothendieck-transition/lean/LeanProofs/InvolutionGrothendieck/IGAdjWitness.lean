import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjActive
import LeanProofs.InvolutionGrothendieck.IGSym

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- Ranks at row `p` agree if the comparison `q < value` agrees at all positions `≤ p`. -/
theorem crk_eq_of_agree {z z' : Inv} {q : ℕ} :
    ∀ p, (∀ a, 1 ≤ a → a ≤ p → (q < ev z a ↔ q < ev z' a)) →
      crk z p q = crk z' p q
  | 0, _ => by rw [crk_zero_left, crk_zero_left]
  | p + 1, h => by
    rw [crk_succ, crk_succ,
      crk_eq_of_agree p (fun a h1 h2 => h a h1 (by omega))]
    have hh := h (p + 1) (by omega) le_rfl
    by_cases hq : q < ev z (p + 1)
    · rw [if_pos hq, if_pos (hh.1 hq)]
    · rw [if_neg hq, if_neg (fun h' => hq (hh.2 h'))]

/-- Core witness: if every changed position `≤ d+1` has old and new value `< A`,
then `crk g p (A-1) = crk v p (A-1)` for all `p ≤ d+1`
(in particular `p = d-1, d, d+1`). No further input is needed. -/
theorem adj_witness {v g : Inv} {A i j c k d p : ℕ}
    (hagree : ∀ a, a ≠ i → a ≠ j → a ≠ c → a ≠ k → ev g a = ev v a)
    (hlow : ∀ a, (a = i ∨ a = j ∨ a = c ∨ a = k) → a ≤ d + 1 →
      ev v a < A ∧ ev g a < A)
    (hp : p ≤ d + 1) :
    crk g p (A - 1) = crk v p (A - 1) := by
  apply crk_eq_of_agree
  intro a h1 h2
  by_cases hs : a = i ∨ a = j ∨ a = c ∨ a = k
  · obtain ⟨x, y⟩ := hlow a hs (by omega)
    constructor <;> intro h <;> omega
  · push_neg at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    rw [hagree a s1 s2 s3 s4]

/-- Case `j = e`: values at changed positions `< A` is the hypothesis. -/
theorem adj_witness_j {v g : Inv} {A i j c k d : ℕ}
    (hagree : ∀ a, a ≠ i → a ≠ j → a ≠ c → a ≠ k → ev g a = ev v a)
    (hlow : ∀ a, (a = i ∨ a = j ∨ a = c ∨ a = k) → a ≤ d + 1 →
      ev v a < A ∧ ev g a < A) :
    crk g (d - 1) (A - 1) = crk v (d - 1) (A - 1) ∧
    crk g d (A - 1) = crk v d (A - 1) ∧
    crk g (d + 1) (A - 1) = crk v (d + 1) (A - 1) :=
  ⟨adj_witness hagree hlow (by omega), adj_witness hagree hlow (by omega),
    adj_witness hagree hlow le_rfl⟩

/-- Case `k = e`: needs exactly that, at changed positions `≤ d+1`, old and new
values are `≤ d+1` (from permutation property: the local set is closed under `v`, `g`,
and lies in `[1,e]`), and `d+1 < A` (i.e. `A > k = e`). -/
theorem adj_witness_k {v g : Inv} {A i j c k d : ℕ}
    (hagree : ∀ a, a ≠ i → a ≠ j → a ≠ c → a ≠ k → ev g a = ev v a)
    (hA : d + 1 < A)
    (hval : ∀ a, (a = i ∨ a = j ∨ a = c ∨ a = k) → a ≤ d + 1 →
      ev v a ≤ d + 1 ∧ ev g a ≤ d + 1) :
    crk g (d - 1) (A - 1) = crk v (d - 1) (A - 1) ∧
    crk g d (A - 1) = crk v d (A - 1) ∧
    crk g (d + 1) (A - 1) = crk v (d + 1) (A - 1) := by
  have hlow : ∀ a, (a = i ∨ a = j ∨ a = c ∨ a = k) → a ≤ d + 1 →
      ev v a < A ∧ ev g a < A := by
    intro a hs ha
    obtain ⟨x, y⟩ := hval a hs ha
    omega
  exact adj_witness_j hagree hlow

#print axioms crk_eq_of_agree
#print axioms adj_witness
#print axioms adj_witness_j
#print axioms adj_witness_k

end IG
