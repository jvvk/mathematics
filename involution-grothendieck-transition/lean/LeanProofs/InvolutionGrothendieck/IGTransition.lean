import LeanProofs.InvolutionGrothendieck.IGFarBoth
import LeanProofs.InvolutionGrothendieck.IGRightChoice

namespace IG
open IGF

theorem all_steps {N : ℕ} (hF : FreeLaw N) : Remaining N where
  adj := by
    intro n y j k hA d hU hm
    exact adjacent_cert hF hA hU hm
  left := by
    intro n y j k hA d hU hnm hd2 hno hnm2
    have hs := left_shape hA hU hd2 hno
    obtain ⟨hn, _, _, h1, hjk, hkn, _⟩ := id hA
    have hdn := hU.2.1
    refine far_cert hA hU (Or.inl (by omega)) hF ?_ ?_
    · rcases hs with ⟨h, _⟩ | ⟨hkj, _, h0, _, _, hi⟩
      · exact Or.inl (Or.inr (Or.inl h))
      · by_cases hj : j = d + 2
        · exact Or.inr ⟨hkj, hj, h0⟩
        · exact Or.inl (Or.inr (Or.inr ⟨by omega, hi (d+2) le_rfl hd2, h0⟩))
    · exact Or.inl (Or.inl (by omega))
  right := by
    intro n y j k hA d hU hnm hk hno hnm2 _
    have hno' : ∀ e, k ≤ e → e < d → ¬ UA n y e := by
      intro e hke hed hu
      rcases Nat.eq_or_lt_of_le hke with h | h
      · exact hnm2 e hu (Or.inr (Or.inl h.symm))
      · exact hno e h hed hu
    refine far_cert hA hU (Or.inr hk) hF ?_ ?_
    · exact Or.inl (Or.inl hk)
    · exact right_choice hA hU hk hno'

theorem transition_all {S : Type*} [CommRing S] [IsDomain S] (β : S) (G : Inv → P S)
    (N : ℕ) (hg : IsInvGroth β N G) (hB : SimpleTransLaw β N G) (hF : FreeLaw N)
    (hL : RankLaws N) : TransitionGoal β G N :=
  transition_remaining β G N hg hB hF hL (all_steps hF)

end IG

#print axioms IG.all_steps
#print axioms IG.transition_all
