import LeanProofs.InvolutionGrothendieck.IGStable
open IGF

namespace IG

/-- The two-sided transition and stabilization at the first allowed host size.
The cited inputs are explicit: the Marberg–Wen properties (`hg`), the base family `Ĝ_{s_m} = x_1 ⊕ ⋯ ⊕ x_m`
(`hT`, MMY (2.16) with Fomin–Kirillov), the free-rise criterion (`hF`, `hB`) and the rank facts (`hL`). -/
theorem theorem_2_3 {S : Type*} [CommRing S] [IsDomain S] (β : S) (G : Inv → P S)
    {n N j k : ℕ} {y : Inv} (hy : Admissible n N y j k)
    (hg : IsInvGroth β N G) (hT : SimpleTransLaw β N G)
    (hF : FreeLaw N) (hB : FreeLaw (n+1)) (hL : RankLaws N) :
    (1 + MvPolynomial.C β * xsP β j k) * Sy β G N y (KmFin N y j)
        = Sy β G N y (KpFin N y k) ∧
    (∃ x, Admissible n (n+1) x j k ∧ Pad (n+1) N x = y ∧
      KmFin N y j = (KmFin (n+1) x j).image (Pad (n+1) N) ∧
      KpFin N y k = (KpFin (n+1) x k).image (Pad (n+1) N)) := by
  exact ⟨transition_all β G N hg hT hF hL n y j k hy hy.2.1 hy.2.2.2.2.2.2 hy.2.2.2.2.1,
    stable hy hB hF⟩

#print axioms all_steps
#print axioms threshold_all_eq
#print axioms transition_all
#print axioms stable
#print axioms theorem_2_3
end IG
