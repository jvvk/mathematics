import Mathlib
import LeanProofs.InvolutionGrothendieck.IGSym
import LeanProofs.InvolutionGrothendieck.IGThetaRank
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGAlphaRow
import LeanProofs.InvolutionGrothendieck.IGCorner
import LeanProofs.InvolutionGrothendieck.IGFlip

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem crk_theta_le_desc {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (hdesc : ev x (d + 1) < ev x d) {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    crk (theta N d x) p q ≤ crk x p q := by
  have hd : d - 1 + 1 = d := by omega
  by_cases hpd : p = d
  · by_cases hqd : q = d
    · rw [hpd, hqd]
      by_cases h : susL N d x = x
      · rcases (susL_fixed_iff hx hd1 hd2).1 h with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exfalso; omega
        · have hz : theta N d x = suL d x := by unfold theta; rw [if_pos h]
          have hm := theta_mem hx hd1 hd2
          have e1 : ev (theta N d x) d = d := by
            rw [hz, ev_suL hd1]; unfold sv; split_ifs <;> omega
          have e2 : ev (theta N d x) (d + 1) = d + 1 := by
            rw [hz, ev_suL hd1]; unfold sv; split_ifs <;> omega
          have a := crk_succ (theta N d x) (d - 1) d
          rw [hd] at a
          rw [e1] at a
          have c := col_step hm (d - 1) (by omega) d (by omega)
          rw [e2] at c
          have o := crk_theta_off hx hd1 hd2 (p := d - 1) (q := d + 1)
            (by omega) (by omega) (by omega) (by omega)
          have f := corner_psi hx hd1 hd2
          unfold psi at f
          split_ifs at a c f <;> omega
      · have c := corner_theta_noncomm hx hd1 hd2 h
        have f := corner_psi hx hd1 hd2
        rw [c, f]
        unfold phi psi
        split_ifs <;> omega
    · rw [hpd]
      rw [crk_theta_row hx hd1 hd2 hqd]
      have a := crk_succ x (d - 1) q
      rw [hd] at a
      split_ifs at a ⊢ <;> omega
  · by_cases hqd : q = d
    · rw [hqd]
      have s := crk_symm hx p hp d (by omega)
      have a := crk_succ x (d - 1) p
      rw [hd] at a
      have c := crk_theta_col hx hd1 hd2 hp hpd
      split_ifs at a c <;> omega
    · rw [crk_theta_off hx hd1 hd2 hp hq hpd hqd]

theorem crk_theta_ge_asc {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (hasc : ev x d < ev x (d + 1)) {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    crk x p q ≤ crk (theta N d x) p q := by
  have hy := theta_mem hx hd1 hd2
  have hdesc := (theta_flip_asc hx hd1 hd2).1 hasc
  have := crk_theta_le_desc hy hd1 hd2 hdesc hp hq
  rwa [theta_invol hx hd1 hd2] at this

#print axioms crk_theta_le_desc
#print axioms crk_theta_ge_asc

end IG
