import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

theorem crk_zero_left (z : Inv) (q : ℕ) : crk z 0 q = 0 := by
  simp [crk]

theorem crk_right_N {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) :
    ∀ p, p ≤ N → crk z p N = 0
  | 0, _ => crk_zero_left z N
  | p + 1, h => by
    have ih := crk_right_N hz p (by omega)
    have h1 := ev_le hz (a := p + 1) (by omega) h
    have h2 : ¬ N < ev z (p + 1) := by omega
    simp [crk_succ, ih, h2]

theorem crk_bot {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) :
    ∀ p, p ≤ N → crk z p 0 = p
  | 0, _ => crk_zero_left z 0
  | p + 1, h => by
    have ih := crk_bot hz p (by omega)
    have h1 := ev_pos hz (a := p + 1) (by omega) h
    have h2 : 0 < ev z (p + 1) := by omega
    simp [crk_succ, ih, h2]

/-- column step lemma -/
theorem col_step {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) :
    ∀ p, p ≤ N → ∀ q, q + 1 ≤ N →
      crk z p q = crk z p (q + 1) + (if ev z (q + 1) ≤ p then 1 else 0)
  | 0, _, q, hq => by
    have h1 := ev_pos hz (a := q + 1) (by omega) hq
    have h : ¬ ev z (q + 1) ≤ 0 := by omega
    simp [crk_zero_left, h]
  | p + 1, hp, q, hq => by
    have ih := col_step hz p (by omega) q hq
    have h1 : ev z (p + 1) = q + 1 → ev z (q + 1) = p + 1 := fun h => by
      have := ev_invol hz (a := p + 1) (by omega) hp
      rwa [h] at this
    have h2 : ev z (q + 1) = p + 1 → ev z (p + 1) = q + 1 := fun h => by
      have := ev_invol hz (a := q + 1) (by omega) hq
      rwa [h] at this
    rw [crk_succ, crk_succ, ih]
    split_ifs <;> omega

/-- (R3) symmetry -/
theorem crk_symm {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) :
    ∀ p, p ≤ N → ∀ q, q ≤ N → crk z p q + q = crk z q p + p
  | 0, _, q, hq => by
    have h1 := crk_bot hz q hq
    have h2 := crk_zero_left z q
    omega
  | p + 1, hp, q, hq => by
    have ih := crk_symm hz p (by omega) q hq
    have hc := col_step hz q hq p hp
    rw [crk_succ]
    split_ifs at hc ⊢ <;> omega

theorem crk_top {N : ℕ} {z : Inv} (hz : z ∈ allInvs N) {q : ℕ} (hq : q ≤ N) :
    crk z N q = N - q := by
  have h := crk_symm hz N le_rfl q hq
  have h2 := crk_right_N hz q hq
  omega

#print axioms crk_zero_left
#print axioms crk_right_N
#print axioms crk_bot
#print axioms col_step
#print axioms crk_symm
#print axioms crk_top

end IG
