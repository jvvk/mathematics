import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTerminal
import LeanProofs.InvolutionGrothendieck.IGPath
import LeanProofs.InvolutionGrothendieck.IGAssembly
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

/-- Predecessor step: an admissible `v` with an `Edge` at `d` and `θ_d v = y`
mapping the marked orbit `(j',k')` to `(j,k)`. -/
def Pred (n N : ℕ) (y : Inv) (j k d : ℕ) : Prop :=
  ∃ v j' k', Admissible n N v j' k' ∧ Edge N v j' k' d ∧
    theta N d v = y ∧ sv d j' = j ∧ sv d k' = k

/-- Usable ascents inside `[1, n)`. -/
def UA (n : ℕ) (y : Inv) : ℕ → Prop :=
  fun d => 1 ≤ d ∧ d < n ∧ UsableAsc y d

/-- Paper-level case analysis (named hypotheses; not proved here). -/
structure Cases (N : ℕ) : Prop where
  term : ∀ n y j k, Admissible n N y j k →
    (∀ d, 1 ≤ d → d < n → ¬ UsableAsc y d) →
    ∀ c, 2 * c ≤ n →
      (∀ i, 1 ≤ i → i ≤ n →
        ev y i = if i ≤ c ∨ n - c < i then n + 1 - i else i) →
      ArcBase N y j k ∨ FixedCert N y j k
  adj : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → Meets d j k →
    Pred n N y j k d
  left : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → ¬ Meets d j k →
    d + 2 ≤ j → (∀ e, d < e → e < j → ¬ UA n y e) →
    (∀ e, UA n y e → ¬ Meets e j k) → Pred n N y j k d
  right : ∀ n y j k, Admissible n N y j k → ∀ d, UA n y d → ¬ Meets d j k →
    k < d → (∀ e, k < e → e < d → ¬ UA n y e) →
    (∀ e, UA n y e → ¬ Meets e j k) → (∀ e, UA n y e → ¬ e < j) →
    Pred n N y j k d
  mid : ∀ n y j k, Admissible n N y j k →
    (∀ e, UA n y e → j < e ∧ e + 1 < k) → (∃ d, UA n y d) →
    ∃ d, Pred n N y j k d

theorem coverage_of_cases {N : ℕ} (hC : Cases N) : Coverage N := by
  intro n y j k hA
  by_cases h : ∃ d, UA n y d
  · right; right
    rcases select (UA n y) j k h with ⟨d, hd, hm⟩ | ⟨d, hd, hm, h2, h3, h4⟩ |
        ⟨d, hd, hm, h2, h3, h4, h5⟩ | hmid
    · obtain ⟨v, j', k', hp⟩ := hC.adj n y j k hA d hd hm
      exact ⟨v, j', k', d, hp⟩
    · obtain ⟨v, j', k', hp⟩ := hC.left n y j k hA d hd hm h2 h3 h4
      exact ⟨v, j', k', d, hp⟩
    · obtain ⟨v, j', k', hp⟩ := hC.right n y j k hA d hd hm h2 h3 h4 h5
      exact ⟨v, j', k', d, hp⟩
    · obtain ⟨d, v, j', k', hp⟩ := hC.mid n y j k hA hmid h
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
    rcases hC.term n y j k hA hnu c hc2 hc with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

section Trans

variable {S : Type*} [CommRing S] [IsDomain S]

theorem transition_of_cases (β : S) (G : Inv → P S) (N : ℕ)
    (hg : IsInvGroth β N G) (hC : Cases N) (hD : DChainIdN β N) :
    TransitionGoal β G N :=
  combine β G N hg (coverage_of_cases hC)
    (fun {y} {a} {k} {z} hy dom c => ChainCert.G_z hg hy dom hD c)

end Trans

#print axioms coverage_of_cases
#print axioms transition_of_cases

end IG
