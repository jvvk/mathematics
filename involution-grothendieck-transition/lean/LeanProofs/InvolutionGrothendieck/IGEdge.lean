import Mathlib
import LeanProofs.InvolutionGrothendieck.IGApply
import LeanProofs.InvolutionGrothendieck.IGWeights

open IGF

namespace IG

section Edge

variable {S : Type*} [CommRing S] [IsDomain S]

theorem edge_main (β : S) (G : Inv → P S) (N : ℕ) (hg : IsInvGroth β N G)
    (v : Inv) (j k d : ℕ) (e : Edge N v j k d)
    (h : Main β G N v j k) :
    Main β G N (theta N d v) (sv d j) (sv d k) := by
  intro _ _ _
  have hv := h e.v_mem e.mark e.jk
  obtain ⟨c1, c2⟩ := e.cert
  have h1 := apply_step β N G hg v j k d e (KmFin N v j)
    (KmFin N (theta N d v) (sv d j)) Finset.subset_union_left
    (j = d ∨ k = d) c1
  have h2 := apply_step β N G hg v j k d e (KpFin N v k)
    (KpFin N (theta N d v) (sv d k)) Finset.subset_union_right
    (j = d + 1 ∨ k = d + 1) c2
  exact weight_step β d j k e.jk e.not_dd (Dop β d) (Dop_spec β d)
    (Sy β G N v (KmFin N v j)) (Sy β G N v (KpFin N v k))
    (Sy β G N (theta N d v) (KmFin N (theta N d v) (sv d j)))
    (Sy β G N (theta N d v) (KpFin N (theta N d v) (sv d k)))
    hv h1 h2

end Edge

end IG

#print axioms IG.edge_main
