import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaRank
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGSym

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- Rows below `d` of `susL`, in column `d`. -/
theorem crk_susL_colLow {N d : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) :
    ∀ p, p < d →
      crk (susL N d u) p d = crk u p (d + 1) + if ev u d ≤ p then 1 else 0 := by
  intro p
  induction p with
  | zero =>
    intro _
    have := ev_pos hu (a := d) hd1 (by omega)
    simp [crk_zero_left]
    omega
  | succ p ih =>
    intro hp
    have c1 := crk_succ (susL N d u) p d
    have c2 := crk_succ u p (d + 1)
    have x := ev_susL (N := N) (d := d) (u := u) (a := p + 1) (by omega) (by omega)
    have s : sv d (p + 1) = p + 1 := by unfold sv; split_ifs <;> omega
    rw [s] at x
    rw [x] at c1
    have ih' := ih (by omega)
    have i1 := ev_invol hu (a := p + 1) (by omega) (by omega)
    have i2 := ev_invol hu (a := d) hd1 (by omega)
    have j1 : ev u (p + 1) = d → ev u d = p + 1 := fun h => by
      rw [h] at i1; exact i1
    have j2 : ev u d = p + 1 → ev u (p + 1) = d := fun h => by
      rw [h] at i2; exact i2
    have g : d < sv d (ev u (p + 1)) ↔ (ev u (p + 1) = d ∨ d + 1 < ev u (p + 1)) := by
      unfold sv; split_ifs <;> omega
    split_ifs at c1 c2 ih' ⊢ <;> omega

/-- The corner cell of `susL`. -/
theorem crk_susL_corner {N d : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) :
    crk (susL N d u) d d = crk u (d - 1) (d + 1) + (if ev u d ≤ d - 1 then 1 else 0)
      + (if d < sv d (ev u (d + 1)) then 1 else 0) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hs : e + 1 - 1 = e := by omega
  rw [hs]
  have low := crk_susL_colLow (N := N) (d := e + 1) (u := u) hu hd1 hdN e (by omega)
  have c := crk_succ (susL N (e + 1) u) e (e + 1)
  have x := ev_susL (N := N) (d := e + 1) (u := u) (a := e + 1) (by omega) (by omega)
  have s1 : sv (e + 1) (e + 1) = e + 1 + 1 := by unfold sv; split_ifs <;> omega
  rw [s1] at x
  rw [c, x, low]

theorem corner_desc {N d t : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) (ht : t ≠ d + 1) (h1 : ev u (d + 1) < t) (h2 : t ≤ ev u d) :
    (d + 1 < t → crk (theta N d u) d d + 1 = crk u (d + 1) (d + 1)) ∧
    (t ≤ d → crk (theta N d u) d d + 1 = crk u (d - 1) (d - 1)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hnc : susL N (e + 1) u ≠ u := by
    intro h
    rw [susL_fixed_iff hu hd1 hdN] at h
    omega
  have hth : theta N (e + 1) u = susL N (e + 1) u := by
    unfold theta; rw [if_neg hnc]
  rw [hth, crk_susL_corner hu hd1 hdN]
  have g : e + 1 < sv (e + 1) (ev u (e + 1 + 1)) ↔
      (ev u (e + 1 + 1) = e + 1 ∨ e + 1 + 1 < ev u (e + 1 + 1)) := by
    unfold sv; split_ifs <;> omega
  have k1 : ev u (e + 1) = e + 1 + 1 → ev u (e + 1 + 1) = e + 1 := fun h => by
    have := ev_invol hu (a := e + 1) hd1 (by omega)
    rwa [h] at this
  have k2 : ev u (e + 1 + 1) = e + 1 → ev u (e + 1) = e + 1 + 1 := fun h => by
    have := ev_invol hu (a := e + 1 + 1) (by omega) (by omega)
    rwa [h] at this
  have a1 := crk_succ u (e + 1) (e + 1 + 1)
  have a2 := crk_succ u e (e + 1 + 1)
  have c1 := col_step hu (p := e) (by omega) e (by omega)
  have c2 := col_step hu (p := e) (by omega) (e + 1) (by omega)
  constructor <;> intro ht' <;> (try simp only [Nat.add_sub_cancel]) <;>
    split_ifs at * <;> omega

theorem corner_asc {N d t : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hdN : d < N) (ht : t ≠ d + 1) (h1 : ev u d < t) (h2 : t ≤ ev u (d + 1)) :
    (d + 1 < t → crk (theta N d u) d d = crk u (d - 1) (d - 1) + 1) ∧
    (t ≤ d → crk (theta N d u) d d = crk u (d + 1) (d + 1) + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hnc : susL N (e + 1) u ≠ u := by
    intro h
    rw [susL_fixed_iff hu hd1 hdN] at h
    omega
  have hth : theta N (e + 1) u = susL N (e + 1) u := by
    unfold theta; rw [if_neg hnc]
  rw [hth, crk_susL_corner hu hd1 hdN]
  have g : e + 1 < sv (e + 1) (ev u (e + 1 + 1)) ↔
      (ev u (e + 1 + 1) = e + 1 ∨ e + 1 + 1 < ev u (e + 1 + 1)) := by
    unfold sv; split_ifs <;> omega
  have k1 : ev u (e + 1) = e + 1 + 1 → ev u (e + 1 + 1) = e + 1 := fun h => by
    have := ev_invol hu (a := e + 1) hd1 (by omega)
    rwa [h] at this
  have k2 : ev u (e + 1 + 1) = e + 1 → ev u (e + 1) = e + 1 + 1 := fun h => by
    have := ev_invol hu (a := e + 1 + 1) (by omega) (by omega)
    rwa [h] at this
  have a1 := crk_succ u (e + 1) (e + 1 + 1)
  have a2 := crk_succ u e (e + 1 + 1)
  have c1 := col_step hu (p := e) (by omega) e (by omega)
  have c2 := col_step hu (p := e) (by omega) (e + 1) (by omega)
  constructor <;> intro ht' <;> (try simp only [Nat.add_sub_cancel]) <;>
    split_ifs at * <;> omega

#print axioms crk_susL_corner
#print axioms corner_desc
#print axioms corner_asc

end IG
