-- IGAlphaRow.lean
import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaRank
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGSym

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- Noncommuting case: θ = susL, row-`d` rank action. -/
theorem crk_theta_row_noncomm {N d : ℕ} {u : Inv} (hd1 : 1 ≤ d) (hdN : d < N)
    (h : ¬ susL N d u = u) {q : ℕ} (hq : q ≠ d) :
    crk (theta N d u) d q = crk u (d - 1) q + if q < ev u (d + 1) then 1 else 0 := by
  have : theta N d u = susL N d u := by unfold theta; rw [if_neg h]
  rw [this]
  exact crk_susL_row hd1 hdN hq

/-- Commuting case (including the arc case): θ = suL, same row formula. -/
theorem crk_theta_row_comm {N d : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) (h : susL N d u = u) {q : ℕ} (hq : q ≠ d) :
    crk (theta N d u) d q = crk u (d - 1) q + if q < ev u (d + 1) then 1 else 0 := by
  have : theta N d u = suL d u := by unfold theta; rw [if_pos h]
  rw [this, crk_suL hd1 u hq]
  have hd : d - 1 + 1 = d := by omega
  have a := crk_succ u (d - 1) q
  rw [hd] at a
  rw [a]
  rcases (susL_fixed_iff hy hd1 hdN).1 h with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rw [p1, p2] <;> split_ifs <;> omega

/-- Row rank action of θ at cells `(d,q)`, `q ≠ d`, for every `u`. -/
theorem crk_theta_row {N d : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) {q : ℕ} (hq : q ≠ d) :
    crk (theta N d u) d q = crk u (d - 1) q + if q < ev u (d + 1) then 1 else 0 := by
  by_cases h : susL N d u = u
  · exact crk_theta_row_comm hy hd1 hdN h hq
  · exact crk_theta_row_noncomm hd1 hdN h hq

/-- Transposed (column `d`) rank action, via symmetry (R3). -/
theorem crk_theta_col {N d : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) {p : ℕ} (hp : p ≤ N) (hpd : p ≠ d) :
    crk (theta N d u) p d + d =
      crk u (d - 1) p + (if p < ev u (d + 1) then 1 else 0) + p := by
  have s := crk_symm (theta_mem hy hd1 hdN) p hp d (by omega)
  have r := crk_theta_row hy hd1 hdN hpd
  omega

/-- Rank control: if the row cell `(d,q)` is outside `R`, ascent at `d`, and the
three R-only neighbor constraints hold, then θ(u) has the rank of `w` at `(d,q)`. -/
theorem row_exact {N d q : ℕ} {u w : Inv} {G : List Inv}
    (hu : u ∈ Kset N w G) (hd1 : 1 ≤ d) (hdN : d < N)
    (hq : q ≠ d) (hqN : q ≤ N) (hasc : ev u d < ev u (d + 1))
    (hnR : (d, q) ∉ Rset N w G)
    -- (C1) J-case: w(d) ≤ q < w(e) forces (d,q) ∈ R
    (C1 : ev w d ≤ q → q < ev w (d + 1) → (d, q) ∈ Rset N w G)
    -- (C2) w(e) ≤ q forces (e,q) ∉ R
    (C2 : (d, q) ∉ Rset N w G → ev w (d + 1) ≤ q → (d + 1, q) ∉ Rset N w G)
    -- (C3) q < w(d) forces (d-1,q) ∉ R
    (C3 : (d, q) ∉ Rset N w G → q < ev w d → (d - 1, q) ∉ Rset N w G) :
    crk (theta N d u) d q = crk w d q := by
  obtain ⟨hy, hdom, heq⟩ := mem_Kset.1 hu
  rw [crk_theta_row hy hd1 hdN hq]
  have hd : d - 1 + 1 = d := by omega
  have a1 := crk_succ u (d - 1) q
  have b1 := crk_succ w (d - 1) q
  have a2 := crk_succ u d q
  have b2 := crk_succ w d q
  rw [hd] at a1 b1
  have e0 := heq d q (by omega) hqN hnR
  have m1 : q < ev w d → crk u (d - 1) q = crk w (d - 1) q :=
    fun h => heq _ _ (by omega) hqN (C3 hnR h)
  have m2 : ev w (d + 1) ≤ q → crk u (d + 1) q = crk w (d + 1) q :=
    fun h => heq _ _ (by omega) hqN (C2 hnR h)
  have m3 : ¬ (ev w d ≤ q ∧ q < ev w (d + 1)) := fun h => hnR (C1 h.1 h.2)
  have c2 := crk_succ u d q
  have c3 := crk_succ w d q
  have a3 : crk u (d + 1) q = crk u d q + if q < ev u (d + 1) then 1 else 0 := c2
  have b3 : crk w (d + 1) q = crk w d q + if q < ev w (d + 1) then 1 else 0 := c3
  clear c2 c3 a2 b2
  split_ifs at a1 b1 a3 b3 ⊢ <;> omega

#print axioms crk_theta_row
#print axioms crk_theta_col
#print axioms row_exact

end IG
