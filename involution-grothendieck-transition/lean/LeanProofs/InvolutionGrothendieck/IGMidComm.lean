import Mathlib
import LeanProofs.InvolutionGrothendieck.IGArcMove
import LeanProofs.InvolutionGrothendieck.IGKSet
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem sv_ne' {d x : ℕ} (h1 : x ≠ d) (h2 : x ≠ d + 1) : sv d x = x := by
  unfold sv; rw [if_neg h1, if_neg h2]

theorem mid_comm {N n d j k : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hj : 1 ≤ j)
    (hjd : j < d) (hdk : d + 1 < k) (hkn : k ≤ n) (hnN : n < N)
    (ej : ev y j = k) (ek : ev y k = j) (et : ev y (n + 1) = n + 1)
    (hne : susL N d y ≠ y) :
    theta N d (tau y k (n + 1)) = tau (theta N d y) k (n + 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : d < N := by omega
  have hw : theta N d y = susL N d y := by unfold theta; rw [if_neg hne]
  have hyw := susL_mem hy hd1 hd2
  have sj : sv d j = j := sv_ne' (by omega) (by omega)
  have sk : sv d k = k := sv_ne' (by omega) (by omega)
  have st : sv d (n + 1) = n + 1 := sv_ne' (by omega) (by omega)
  have wj : ev (susL N d y) j = k := by
    rw [ev_susL (N := N) (d := d) (u := y) hj (by omega), sj, ej, sk]
  have wk : ev (susL N d y) k = j := by
    rw [ev_susL (N := N) (d := d) (u := y) (by omega) (by omega), sk, ek, sj]
  have wt : ev (susL N d y) (n + 1) = n + 1 := by
    rw [ev_susL (N := N) (d := d) (u := y) (by omega) (by omega), st, et, st]
  have hz := arc_tau3 (y := y) (a := j) (b := k) (c := n + 1) (by omega) (by omega) ej ek et
  have hz' := arc_tau3 (y := susL N d y) (a := j) (b := k) (c := n + 1)
    (by omega) (by omega) wj wk wt
  obtain ⟨zmem, za, zc, zb, zo⟩ :=
    arc_core hy hj (by omega) (by omega) (by omega) ej ek et
  obtain ⟨cmem, ca, cc, cb, co⟩ :=
    arc_core hyw hj (by omega) (by omega) (by omega) wj wk wt
  rw [hw, hz, hz']
  have hnf : susL N d (upd y [(j, n + 1), (n + 1, j), (k, k)]) ≠
      upd y [(j, n + 1), (n + 1, j), (k, k)] := by
    intro h
    rw [susL_fixed_iff zmem hd1 hd2] at h
    have zd := zo d hd1 (by omega) (by omega) (by omega) (by omega)
    have zd1 := zo (d + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [zd, zd1] at h
    exact hne ((susL_fixed_iff hy hd1 hd2).2 h)
  have hth : theta N d (upd y [(j, n + 1), (n + 1, j), (k, k)]) =
      susL N d (upd y [(j, n + 1), (n + 1, j), (k, k)]) := by
    unfold theta; rw [if_neg hnf]
  rw [hth]
  apply inv_ext (susL_mem zmem hd1 hd2) cmem
  intro i h1 h2
  rw [ev_susL (N := N) (d := d) h1 h2]
  by_cases hij : i = j
  · rw [hij, sj, za, ca, st]
  by_cases hit : i = n + 1
  · rw [hit, st, zc, cc, sj]
  by_cases hik : i = k
  · rw [hik, sk, zb, cb, sk]
  have hs1 : sv d i ≠ j := fun h => hij (by
    have := sv_invol d i
    rw [h, sj] at this
    exact this.symm)
  have hs2 : sv d i ≠ k := fun h => hik (by
    have := sv_invol d i
    rw [h, sk] at this
    exact this.symm)
  have hs3 : sv d i ≠ n + 1 := fun h => hit (by
    have := sv_invol d i
    rw [h, st] at this
    exact this.symm)
  have hr := sv_range hd1 hd2 h1 h2
  rw [zo (sv d i) hr.1 hr.2 hs1 hs2 hs3, co i h1 h2 hij hik hit,
    ev_susL (N := N) (d := d) h1 h2]

#print axioms mid_comm

end IG
