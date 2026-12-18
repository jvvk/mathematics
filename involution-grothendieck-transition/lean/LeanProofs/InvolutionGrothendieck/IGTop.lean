import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

/-- Explicit shape of `W_{n,c}` inside `I_N`: reversal on the outer `c` positions on each side,
central points fixed, and everything above `n` fixed. -/
def WForm (n N c : ℕ) (y : Inv) : Prop :=
  y ∈ allInvs N ∧ n < N ∧ 2 * c ≤ n ∧
    ∀ i, 1 ≤ i → i ≤ N →
      ev y i = if i ≤ n then (if i ≤ c ∨ n - c < i then n + 1 - i else i) else i

theorem WForm_of_adm_term {n N c : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hc2 : 2 * c ≤ n)
    (hc : ∀ i, 1 ≤ i → i ≤ n →
      ev y i = if i ≤ c ∨ n - c < i then n + 1 - i else i) :
    WForm n N c y := by
  refine ⟨hA.2.1, hA.1, hc2, fun i h1 h2 => ?_⟩
  by_cases h : i ≤ n
  · rw [if_pos h]; exact hc i h1 h
  · rw [if_neg h]; exact hA.2.2.1 i (by omega) h2

theorem WForm.dominant {n N c : ℕ} {y : Inv} (hw : WForm n N c y) : Dominant N y := by
  intro a b d ha hab hbd hdN hh
  obtain ⟨h1, h2⟩ := hh
  have ea := hw.2.2.2 a ha (by omega)
  have eb := hw.2.2.2 b (by omega) (by omega)
  have ed := hw.2.2.2 d (by omega) hdN
  split_ifs at ea eb ed <;> omega

/-- Admissible marked orbits of `W_{n,c}`: outer arc or central fixed point. -/
theorem WForm.orbit {n N c : ℕ} {y : Inv} {j k : ℕ} (hw : WForm n N c y)
    (hA : Admissible n N y j k) :
    (1 ≤ j ∧ j ≤ c ∧ k = n + 1 - j) ∨ (c < j ∧ j ≤ n - c ∧ k = j) := by
  unfold Admissible at hA
  obtain ⟨hn, _, _, hj1, hjk, hkn, hev⟩ := hA
  have e := hw.2.2.2 j hj1 (by omega)
  rw [hev] at e
  have h2 := hw.2.2.1
  split_ifs at e <;> omega

/-- Involution diagram of `W_{n,c}`: cells `(p,q)` with `1 ≤ q ≤ c`, `q ≤ p ≤ n - q`. -/
theorem WForm.mem_invDiag {n N c : ℕ} {y : Inv} (hw : WForm n N c y) (p q : ℕ) :
    (p, q) ∈ invDiag N y ↔ 1 ≤ q ∧ q ≤ c ∧ q ≤ p ∧ p + q ≤ n := by
  have hn := hw.2.1
  have h2 := hw.2.2.1
  simp only [invDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h3⟩, h4, h5⟩, h6, h7, h8⟩
    have e1 := hw.2.2.2 p h1 h3
    have e2 := hw.2.2.2 q h4 h5
    split_ifs at e1 e2 <;> omega
  · rintro ⟨a, b, c', d⟩
    have e1 := hw.2.2.2 p (by omega) (by omega)
    have e2 := hw.2.2.2 q (by omega) (by omega)
    split_ifs at e1 e2 <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

#print axioms WForm_of_adm_term
#print axioms WForm.dominant
#print axioms WForm.orbit
#print axioms WForm.mem_invDiag

end IG
