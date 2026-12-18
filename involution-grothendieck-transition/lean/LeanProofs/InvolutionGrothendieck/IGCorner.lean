import Mathlib
import LeanProofs.InvolutionGrothendieck.IGSym
import LeanProofs.InvolutionGrothendieck.IGThetaRank
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

set_option maxHeartbeats 5000000

namespace IG

def psi (d : ℕ) (x : Inv) : ℕ :=
  (if ev x (d + 1) ≤ d - 1 then 1 else 0) + (if d < ev x d then 1 else 0)

def phi (d : ℕ) (x : Inv) : ℕ :=
  (if ev x d ≤ d - 1 then 1 else 0) + (if d + 1 < ev x (d + 1) then 1 else 0)

theorem corner_psi {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    crk x d d = crk x (d - 1) (d + 1) + psi d x := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := crk_succ x e (e + 1)
  have h2 := col_step hx e (by omega) (e + 1) (by omega)
  unfold psi
  simp only [Nat.add_sub_cancel]
  split_ifs at h1 h2 ⊢ <;> omega

theorem corner_phi {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N)
    (hnc : susL N d x ≠ x) :
    crk (susL N d x) d d = crk x (d - 1) (d + 1) + phi d x := by
  have hs := susL_mem hx hd1 hd2
  have hne : ev x (d + 1) ≠ d := by
    intro hc
    have hinv := ev_invol hx (a := d + 1) (by omega) (by omega)
    rw [hc] at hinv
    exact hnc ((susL_fixed_iff hx hd1 hd2).2 (Or.inr ⟨hinv, hc⟩))
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := crk_succ (susL N (e + 1) x) e (e + 1)
  have h2 := col_step hs e (by omega) (e + 1) (by omega)
  have h3 := crk_susL_low (N := N) (d := e + 1) (u := x) (q := e + 1 + 1)
    (by omega) e (by omega) (by omega)
  have s1 : sv (e + 1) (e + 1) = e + 1 + 1 := by unfold sv; split_ifs <;> omega
  have s2 : sv (e + 1) (e + 1 + 1) = e + 1 := by unfold sv; split_ifs <;> omega
  have ea : ev (susL N (e + 1) x) (e + 1) = sv (e + 1) (ev x (e + 1 + 1)) := by
    rw [ev_susL (by omega) (by omega), s1]
  have eb : ev (susL N (e + 1) x) (e + 1 + 1) = sv (e + 1) (ev x (e + 1)) := by
    rw [ev_susL (by omega) (by omega), s2]
  rw [ea] at h1
  rw [eb] at h2
  unfold phi
  simp only [Nat.add_sub_cancel]
  unfold sv at h1 h2
  split_ifs at h1 h2 ⊢ <;> omega

theorem corner_theta_noncomm {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (h : susL N d x ≠ x) :
    crk (theta N d x) d d = crk x (d - 1) (d + 1) + phi d x := by
  unfold theta
  rw [if_neg h]
  exact corner_phi hx hd1 hd2 h

/-- Commuting case with both `d`, `d+1` fixed. -/
theorem corner_comm_eq {d : ℕ} {x : Inv} (hd1 : 1 ≤ d)
    (hf : ev x d = d ∧ ev x (d + 1) = d + 1) : psi d x = phi d x := by
  have a := hf.1
  have b := hf.2
  unfold psi phi
  simp only [a, b]
  split_ifs <;> omega

theorem corner_theta_comm {N d : ℕ} {x : Inv} (hx : x ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (hf : ev x d = d ∧ ev x (d + 1) = d + 1) :
    crk x d d = crk x (d - 1) (d + 1) + phi d x := by
  rw [corner_psi hx hd1 hd2, corner_comm_eq hd1 hf]

#print axioms corner_psi
#print axioms corner_phi
#print axioms corner_theta_noncomm
#print axioms corner_comm_eq
#print axioms corner_theta_comm

end IG
