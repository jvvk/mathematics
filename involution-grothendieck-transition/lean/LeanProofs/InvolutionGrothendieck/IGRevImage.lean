import LeanProofs.InvolutionGrothendieck.IGRevGen
import LeanProofs.InvolutionGrothendieck.IGRevK

open IGF

namespace IG

theorem rev_image {n N j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hF : FreeLaw N) :
    (KmFin N (revI N v) (N+1-k)).image (revI N) = KpFin N v k := by
  ext x
  rw [Finset.mem_image]
  have hv : v ∈ allInvs N := hA.2.1
  have hg : ∀ g ∈ phiPlus N v k, g ∈ allInvs N := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := (mem_phiPlus_free hF hA g).1 hg
    exact tau_mem hv hl.1.1 hl.1.2.1 hl.2
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_KmFin_Kset] at hy
    have hyI : y ∈ allInvs N := (mem_Kset.1 hy).1
    have hrI : revI N y ∈ allInvs N := revI_mem hyI
    rw [mem_KpFin]
    unfold Kplus
    rw [← rev_kset (G := phiPlus N v k) (H := phiMinus N (revI N v) (N+1-k)) hv hrI hg
      (fun h => rev_gen hA hF h)]
    rw [revI_revI hyI]
    exact hy
  · intro hx
    rw [mem_KpFin] at hx
    unfold Kplus at hx
    have hxI : x ∈ allInvs N := (mem_Kset.1 hx).1
    refine ⟨revI N x, ?_, revI_revI hxI⟩
    rw [mem_KmFin_Kset]
    exact (rev_kset (G := phiPlus N v k) (H := phiMinus N (revI N v) (N+1-k)) hv hxI hg
      (fun h => rev_gen hA hF h)).2 hx

end IG

#print axioms IG.rev_image
