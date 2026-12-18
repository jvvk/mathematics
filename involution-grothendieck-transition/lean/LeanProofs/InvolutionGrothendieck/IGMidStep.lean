import Mathlib
import LeanProofs.InvolutionGrothendieck.IGSelector
import LeanProofs.InvolutionGrothendieck.IGMidGen
import LeanProofs.InvolutionGrothendieck.IGMidComm

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem mid_step_aux {N n d j k t : ℕ} {v : Inv} (hF : FreeLaw N)
    (hA : Admissible n N v j k) (hI : Interior n j k v)
    (hW : Admissible n N (theta N d v) j k) (hIw : Interior n j k (theta N d v))
    (hjd : j < d) (hdk : d + 1 < k) (ht1 : 1 ≤ t) (ht2 : t ≤ N) (ht : t ≠ d + 1)
    (hv : CutD d t v) (W : Witness N d t v [tau v k (n + 1)]) :
    StepCert N d v j k := by
  have hA0 := hA
  have hW0 := hW
  have hjk : j < k := by omega
  obtain ⟨hn, hy, hfix, hj1, hjk', hkn, hev⟩ := hA0
  have hd1 : 1 ≤ d := by omega
  have hd2 : d < N := by omega
  have hnc := susL_ne_of_cutD hy hd1 hd2 ht hv
  have hcomm := mid_comm hy hj1 hjd hdk hkn hn hev (adm_ev_k hA)
    (hfix (n + 1) (by omega) (by omega)) hnc
  have hmin := phiMinus_interior hF hA hI hjk
  have hmin' := phiMinus_interior hF hW hIw hjk
  have hpl := phiPlus_interior hF hA hI hjk
  have hpl' := phiPlus_interior hF hW hIw hjk
  have e1 : ¬ (j = d ∨ k = d) := by omega
  have e2 : ¬ (j = d + 1 ∨ k = d + 1) := by omega
  have sj : sv d j = j := sv_ne' (by omega) (by omega)
  have sk : sv d k = k := sv_ne' (by omega) (by omega)
  unfold StepCert
  dsimp only
  rw [if_neg e1, if_neg e2, sj, sk]
  constructor
  · have h := selector_TD (N := N) (d := d) (t := t) (v := v) (H := [])
      (fun h hh => by simp at hh) hy (fun h hh => by simp at hh) hd1 hd2 ht1 ht2 ht hv
    simp only [KmFin, Kminus, hmin, hmin']
    exact h
  · have hmem : tau v k (n + 1) ∈ allInvs N := (interior_arc_move hA hjk).1
    have h := selector_TD (N := N) (d := d) (t := t) (v := v) (H := [tau v k (n + 1)])
      W hy (fun h hh => by
        rw [List.mem_singleton] at hh
        subst hh
        exact hmem) hd1 hd2 ht1 ht2 ht hv
    simp only [List.map_cons, List.map_nil, hcomm] at h
    simp only [KpFin, Kplus, hpl, hpl']
    exact h

#print axioms mid_step_aux

end IG
