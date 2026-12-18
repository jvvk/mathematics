import Mathlib
import LeanProofs.InvolutionGrothendieck.IGReduction
import LeanProofs.InvolutionGrothendieck.IGMidCut

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- The three remaining cases, with `Pred` replaced by `StepCert`. -/
structure Remaining (N : ℕ) : Prop where
  adj : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → Meets d j k →
    StepCert N d (theta N d y) (sv d j) (sv d k)
  left : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → ¬ Meets d j k →
    d + 2 ≤ j → (∀ e, d < e → e < j → ¬ UA n y e) →
    (∀ e, UA n y e → ¬ Meets e j k) →
    StepCert N d (theta N d y) (sv d j) (sv d k)
  right : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → ¬ Meets d j k →
    k < d → (∀ e, k < e → e < d → ¬ UA n y e) →
    (∀ e, UA n y e → ¬ Meets e j k) → (∀ e, UA n y e → ¬ e < j) →
    StepCert N d (theta N d y) (sv d j) (sv d k)

theorem cases_remaining {N : ℕ} (hF : FreeLaw N) (hL : RankLaws N)
    (hR : Remaining N) : Cases N where
  term := by
    intro n y j k hA hnu c hc2 hc
    have hw : WForm n N c y := WForm_of_adm_term hA hc2 hc
    exact terminal_cert hw hF hA
  adj := by
    intro n y j k hA d hd hm
    exact pred_of_step hL hA hd (hR.adj n y j k hA d hd hm)
  left := by
    intro n y j k hA d hd hm h2 h3 h4
    exact pred_of_step hL hA hd (hR.left n y j k hA d hd hm h2 h3 h4)
  right := by
    intro n y j k hA d hd hm h2 h3 h4 h5
    exact pred_of_step hL hA hd (hR.right n y j k hA d hd hm h2 h3 h4 h5)
  mid := by
    intro n y j k hA hM hex
    obtain ⟨d, hd⟩ := hex
    exact ⟨d, mid_pred hL hF hA hM hd⟩

section Red2

variable {S : Type*} [CommRing S] [IsDomain S]

theorem transition_remaining (β : S) (G : Inv → P S) (N : ℕ)
    (hg : IsInvGroth β N G) (hB : SimpleTransLaw β N G) (hF : FreeLaw N)
    (hL : RankLaws N) (hR : Remaining N) : TransitionGoal β G N :=
  transition_of_cases β G N hg (cases_remaining hF hL hR) (dChainIdN_of hg hB)

end Red2

#print axioms cases_remaining
#print axioms transition_remaining

end IG
