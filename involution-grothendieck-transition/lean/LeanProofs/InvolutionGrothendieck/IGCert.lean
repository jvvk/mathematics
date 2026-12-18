import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFixBase
import LeanProofs.InvolutionGrothendieck.IGFixedChain
import LeanProofs.InvolutionGrothendieck.IGAssembly
import LeanProofs.InvolutionGrothendieck.IGArcBase
import LeanProofs.InvolutionGrothendieck.IGCover
import LeanProofs.InvolutionGrothendieck.IGSimple

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem WForm.fixedCert {n N c j : ℕ} {y : Inv} (hw : WForm n N c y)
    (hF : FreeLaw N) (hA : Admissible n N y j j) (hc : c < j) (hj : j ≤ n - c) :
    FixedCert N y j j := by
  obtain ⟨h, hzp, hzm⟩ := hw.fixedData hF hA hc hj
  obtain ⟨c1⟩ := IGFixedChain hw (t := j) (by omega) hj
  rw [← hzp] at c1
  obtain ⟨m, hm⟩ : ∃ m, m = j - (c + 1) := ⟨_, rfl⟩
  rw [← hm] at c1
  refine ⟨h, hw.dominant, c + 1, m, by omega, c1, ?_⟩
  cases m with
  | zero =>
    show h.zm = none
    rw [hzm, if_pos (by omega)]
  | succ l =>
    have hjc : ¬ j = c + 1 := by omega
    refine ⟨tau y (j - 1) j, by rw [hzm, if_neg hjc], ?_⟩
    obtain ⟨c2⟩ := IGFixedChain hw (t := j - 1) (by omega) (by omega)
    rw [if_neg (by omega)] at c2
    have e2 : j - 1 + 1 = j := by omega
    rw [e2] at c2
    have hl : j - 1 - (c + 1) = l := by omega
    rw [hl] at c2
    exact ⟨c2⟩

theorem terminal_cert {n N c j k : ℕ} {y : Inv} (hw : WForm n N c y)
    (hF : FreeLaw N) (hA : Admissible n N y j k) :
    ArcBase N y j k ∨ FixedCert N y j k := by
  rcases hw.orbit hA with ⟨h1, hj, hk⟩ | ⟨hc, hj, rfl⟩
  · exact Or.inl (hw.arcBase hF hA h1 hj hk)
  · exact Or.inr (hw.fixedCert hF hA hc hj)

theorem terminal_main {S : Type*} [CommRing S] [IsDomain S] (β : S) (G : Inv → P S)
    {n N c j k : ℕ} {y : Inv}
    (hg : IsInvGroth β N G) (hB : SimpleTransLaw β N G) (hF : FreeLaw N)
    (hw : WForm n N c y) (hA : Admissible n N y j k) :
    Main β G N y j k := by
  have hD := dChainIdN_of hg hB
  rcases terminal_cert hw hF hA with h | h
  · exact arc_main β G hg h
  · exact fixedCert_main β G (fun hy hdy c => ChainCert.G_z hg hy hdy hD c) h

#print axioms WForm.fixedCert
#print axioms terminal_cert
#print axioms terminal_main

end IG
