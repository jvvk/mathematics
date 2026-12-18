-- IGThetaPerm.lean
import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTheta

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem ev_ext {N : ℕ} {y z : Inv} (hy : y ∈ allInvs N) (hz : z ∈ allInvs N)
    (h : ∀ a, 1 ≤ a → a ≤ N → ev y a = ev z a) : y = z := by
  have hl1 := mem_allInvs_length hy
  have hl2 := mem_allInvs_length hz
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have e1 : ev y (i + 1) = y[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi]
  have e2 : ev z (i + 1) = z[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi']
  rw [← e1, ← e2]
  exact h (i + 1) (by omega) (by omega)

theorem susL_mem {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    susL N d y ∈ allInvs N := by
  have hr : ∀ i, 1 ≤ i → i ≤ N →
      1 ≤ ev (susL N d y) i ∧ ev (susL N d y) i ≤ N := by
    intro i h1 h2
    rw [ev_susL h1 h2]
    obtain ⟨a, b⟩ := sv_range hd1 hd2 h1 h2
    obtain ⟨c, e⟩ := ev_range hy a b
    exact sv_range hd1 hd2 c e
  refine mem_allInvs_of (by simp [susL]) hr ?_
  intro i h1 h2
  obtain ⟨c, e⟩ := hr i h1 h2
  obtain ⟨a, b⟩ := sv_range hd1 hd2 h1 h2
  rw [ev_susL c e, ev_susL h1 h2]
  simp only [sv_invol]
  rw [ev_invol hy a b, sv_invol]

theorem susL_susL {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    susL N d (susL N d y) = y := by
  apply ev_ext (susL_mem (susL_mem hy hd1 hd2) hd1 hd2) hy
  intro a h1 h2
  obtain ⟨p, q⟩ := sv_range hd1 hd2 h1 h2
  rw [ev_susL h1 h2, ev_susL p q]
  simp only [sv_invol]

theorem suL_suL (d : ℕ) (y : Inv) : suL d (suL d y) = y := by
  unfold suL
  rw [List.map_map]
  have : (sv d ∘ sv d) = id := funext (sv_invol d)
  rw [this, List.map_id]

theorem suL_mem {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N)
    (h : susL N d y = y) : suL d y ∈ allInvs N := by
  have key := (susL_eq_iff hy).1 h
  have hr : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ ev (suL d y) i ∧ ev (suL d y) i ≤ N := by
    intro i h1 h2
    rw [ev_suL hd1]
    obtain ⟨a, b⟩ := ev_range hy h1 h2
    exact sv_range hd1 hd2 a b
  refine mem_allInvs_of (by simp [suL, mem_allInvs_length hy]) hr ?_
  intro i h1 h2
  obtain ⟨c, e⟩ := ev_range hy h1 h2
  rw [ev_suL hd1, ev_suL hd1, key (ev y i) c e, ev_invol hy h1 h2]

theorem theta_mem {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    theta N d y ∈ allInvs N := by
  unfold theta
  split_ifs with h
  · exact suL_mem hy hd1 hd2 h
  · exact susL_mem hy hd1 hd2

theorem theta_invol {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    theta N d (theta N d y) = y := by
  by_cases h : susL N d y = y
  · have hz : theta N d y = suL d y := by unfold theta; rw [if_pos h]
    rw [hz]
    have hm := suL_mem hy hd1 hd2 h
    have hf : susL N d (suL d y) = suL d y := by
      rw [susL_fixed_iff hm hd1 hd2, ev_suL hd1, ev_suL hd1]
      rcases (susL_fixed_iff hy hd1 hd2).1 h with ⟨p, q⟩ | ⟨p, q⟩
      · right
        rw [p, q]
        simp [sv]
      · left
        rw [p, q]
        simp [sv]
    have : theta N d (suL d y) = suL d (suL d y) := by
      unfold theta; rw [if_pos hf]
    rw [this, suL_suL]
  · have hz : theta N d y = susL N d y := by unfold theta; rw [if_neg h]
    rw [hz]
    have h2 := susL_susL hy hd1 hd2
    have hn : susL N d (susL N d y) ≠ susL N d y := by
      rw [h2]
      exact fun e => h e.symm
    have : theta N d (susL N d y) = susL N d (susL N d y) := by
      unfold theta; rw [if_neg hn]
    rw [this, h2]

theorem theta_main (N d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < N) :
    ∀ y ∈ allInvs N, susL N d y ∈ allInvs N ∧ theta N d y ∈ allInvs N ∧
      theta N d (theta N d y) = y := fun _ hy =>
  ⟨susL_mem hy hd1 hd2, theta_mem hy hd1 hd2, theta_invol hy hd1 hd2⟩

#print axioms susL_mem
#print axioms theta_mem
#print axioms theta_invol
#print axioms theta_main

end IG
