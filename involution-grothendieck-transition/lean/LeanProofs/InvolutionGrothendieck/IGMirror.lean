import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

set_option maxHeartbeats 5000000

namespace IG

def revI (N : ℕ) (y : Inv) : Inv :=
  (List.range N).map fun s => N + 1 - ev y (N - s)

theorem ev_revI {N : ℕ} {y : Inv} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ N) :
    ev (revI N y) i = N + 1 - ev y (N + 1 - i) := by
  have hl : i - 1 < (revI N y).length := by simp [revI]; omega
  have e : N - (i - 1) = N + 1 - i := by omega
  rw [ev_getElem hl]
  simp only [revI, List.getElem_map, List.getElem_range]
  rw [e]

theorem revI_mem {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) : revI N y ∈ allInvs N := by
  have hr : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ ev (revI N y) i ∧ ev (revI N y) i ≤ N := by
    intro i h1 h2
    rw [ev_revI h1 h2]
    have := ev_range hy (a := N + 1 - i) (by omega) (by omega)
    omega
  refine mem_allInvs_of (by simp [revI]) hr ?_
  intro i h1 h2
  obtain ⟨c, e⟩ := hr i h1 h2
  rw [ev_revI c e, ev_revI h1 h2]
  have hb := ev_range hy (a := N + 1 - i) (by omega) (by omega)
  have : N + 1 - (N + 1 - ev y (N + 1 - i)) = ev y (N + 1 - i) := by omega
  rw [this, ev_invol hy (a := N + 1 - i) (by omega) (by omega)]
  omega

theorem revI_revI {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) : revI N (revI N y) = y := by
  apply ev_ext (revI_mem (revI_mem hy)) hy
  intro a h1 h2
  rw [ev_revI h1 h2, ev_revI (i := N + 1 - a) (by omega) (by omega)]
  have : N + 1 - (N + 1 - a) = a := by omega
  rw [this]
  have := ev_range hy h1 h2
  omega

theorem revI_desc {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    ev (revI N y) (N - d + 1) < ev (revI N y) (N - d) ↔ ev y (d + 1) < ev y d := by
  have h1 := ev_revI (N := N) (y := y) (i := N - d) (by omega) (by omega)
  have h2 := ev_revI (N := N) (y := y) (i := N - d + 1) (by omega) (by omega)
  have e1 : N + 1 - (N - d) = d + 1 := by omega
  have e2 : N + 1 - (N - d + 1) = d := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
  have r1 := ev_range hy (a := d + 1) (by omega) (by omega)
  have r2 := ev_range hy (a := d) (by omega) (by omega)
  omega

theorem sv_rev {N d e x : ℕ} (hde : d + e = N) (hx1 : 1 ≤ x) (hx2 : x ≤ N) :
    sv e (N + 1 - x) = N + 1 - sv d x := by
  unfold sv
  split_ifs <;> omega

theorem susL_rev {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    susL N (N - d) (revI N y) = revI N (susL N d y) := by
  apply ev_ext (susL_mem (revI_mem hy) (by omega) (by omega))
    (revI_mem (susL_mem hy hd1 hd2))
  intro a h1 h2
  have hb := sv_range (d := N - d) (N := N) (by omega) (by omega) h1 h2
  rw [ev_susL h1 h2, ev_revI hb.1 hb.2, ev_revI h1 h2]
  have e1 : N + 1 - sv (N - d) a = sv d (N + 1 - a) :=
    (sv_rev (d := N - d) (e := d) (N := N) (by omega) h1 h2).symm
  rw [e1]
  have hq := sv_range hd1 hd2 (x := N + 1 - a) (by omega) (by omega)
  have hc := ev_range hy (a := sv d (N + 1 - a)) hq.1 hq.2
  rw [ev_susL (a := N + 1 - a) (by omega) (by omega)]
  exact sv_rev (d := d) (e := N - d) (N := N) (by omega) hc.1 hc.2

theorem susL_fix_rev {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    susL N (N - d) (revI N y) = revI N y ↔ susL N d y = y := by
  rw [susL_rev hy hd1 hd2]
  constructor
  · intro h
    have := congrArg (revI N) h
    rwa [revI_revI (susL_mem hy hd1 hd2), revI_revI hy] at this
  · intro h
    rw [h]

theorem suL_rev {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N)
    (h : susL N d y = y) : suL (N - d) (revI N y) = revI N (suL d y) := by
  have h' := (susL_fix_rev hy hd1 hd2).2 h
  apply ev_ext (suL_mem (revI_mem hy) (by omega) (by omega) h')
    (revI_mem (suL_mem hy hd1 hd2 h))
  intro a h1 h2
  rw [ev_suL (d := N - d) (by omega), ev_revI h1 h2, ev_revI h1 h2]
  have hc := ev_range hy (a := N + 1 - a) (by omega) (by omega)
  rw [ev_suL hd1]
  exact sv_rev (d := d) (e := N - d) (N := N) (by omega) hc.1 hc.2

theorem theta_rev {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    theta N (N - d) (revI N y) = revI N (theta N d y) := by
  unfold theta
  by_cases h : susL N d y = y
  · have h' := (susL_fix_rev hy hd1 hd2).2 h
    rw [if_pos h', if_pos h]
    exact suL_rev hy hd1 hd2 h
  · have h' : ¬ susL N (N - d) (revI N y) = revI N y :=
      fun x => h ((susL_fix_rev hy hd1 hd2).1 x)
    rw [if_neg h', if_neg h]
    exact susL_rev hy hd1 hd2

#print axioms ev_revI
#print axioms revI_mem
#print axioms revI_revI
#print axioms revI_desc
#print axioms theta_rev

end IG
