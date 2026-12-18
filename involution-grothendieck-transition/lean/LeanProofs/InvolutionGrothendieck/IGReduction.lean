import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCert
import LeanProofs.InvolutionGrothendieck.IGPred

open IGF

namespace IG

/-- The single remaining concrete step-certificate proposition. -/
def Steps (N : ℕ) : Prop :=
  ∀ n y j k, Admissible n N y j k → (∃ d, UA n y d) →
    ∃ d, UA n y d ∧ StepCert N d (theta N d y) (sv d j) (sv d k)

theorem coverage_of_steps {N : ℕ} (hF : FreeLaw N) (hL : RankLaws N)
    (hS : Steps N) : Coverage N := by
  intro n y j k hA
  by_cases h : ∃ d, UA n y d
  · right; right
    obtain ⟨d, hd, hc⟩ := hS n y j k hA h
    obtain ⟨v, j', k', hp⟩ := pred_of_step hL hA hd hc
    exact ⟨v, j', k', d, hp⟩
  · have hnu : ∀ d, 1 ≤ d → d < n → ¬ UsableAsc y d :=
      fun d h1 h2 hu => h ⟨d, h1, h2, hu⟩
    have ha : ∀ d, 1 ≤ d → d < n → ev y d < ev y (d+1) →
        ev y d = d ∧ ev y (d+1) = d+1 := by
      intro d h1 h2 h3
      by_contra hne
      apply hnu d h1 h2
      exact ⟨h3, fun hh => hne ⟨hh.1, hh.2⟩, fun hh => by omega⟩
    obtain ⟨c, hc2, hc⟩ := terminal n y
      (fun i h1 h2 => Adm_range hA h1 h2)
      (fun i h1 h2 => Adm_invol hA h1 h2) ha
    have hw : WForm n N c y := WForm_of_adm_term hA hc2 hc
    rcases terminal_cert hw hF hA with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

section Red

variable {S : Type*} [CommRing S] [IsDomain S]

theorem transition_from_steps (β : S) (G : Inv → P S) (N : ℕ)
    (hg : IsInvGroth β N G) (hB : SimpleTransLaw β N G) (hF : FreeLaw N)
    (hL : RankLaws N) (hS : Steps N) : TransitionGoal β G N :=
  transition_of_family β G N hg hB (coverage_of_steps hF hL hS)

theorem from_steps (β : S) (G : Inv → P S) (N : ℕ)
    (hg : IsInvGroth β N G) (hB : SimpleTransLaw β N G) (hF : FreeLaw N)
    (hL : RankLaws N) (hS : Steps N) (n : ℕ) (y : Inv) (j k : ℕ)
    (hA : Admissible n N y j k) (hy : y ∈ allInvs N) (hk : ev y j = k) (hjk : j ≤ k) :
    (1 + MvPolynomial.C β * xsP β j k) * Sy β G N y (KmFin N y j)
      = Sy β G N y (KpFin N y k) := by
  have h : Main β G N y j k := transition_from_steps β G N hg hB hF hL hS n y j k hA
  exact h hy hk hjk

end Red

#print axioms coverage_of_steps
#print axioms transition_from_steps
#print axioms from_steps

end IG
