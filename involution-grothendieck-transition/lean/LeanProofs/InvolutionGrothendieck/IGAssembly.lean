import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFixed
import LeanProofs.InvolutionGrothendieck.IGEdge
import LeanProofs.InvolutionGrothendieck.IGInduct

open IGF

namespace IG

section Assembly

variable {S : Type*} [CommRing S] [IsDomain S]

/-- Purely combinatorial certificate for a marked central fixed point. -/
def FixedCert (N : ℕ) (y : Inv) (j k : ℕ) : Prop :=
  ∃ h : FixedBase N y j k, Dominant N y ∧ ∃ a k' : ℕ, j = a + k' ∧
    ∃ _c : ChainCert N y a k' h.zp,
      (match k' with
        | 0 => h.zm = none
        | l + 1 => ∃ w, h.zm = some w ∧ Nonempty (ChainCert N y a l w))

/-- Purely combinatorial coverage condition. -/
def Coverage (N : ℕ) : Prop :=
  ∀ n y j k, Admissible n N y j k →
    ArcBase N y j k ∨ FixedCert N y j k ∨
    ∃ v j' k' d, Admissible n N v j' k' ∧ Edge N v j' k' d ∧
      theta N d v = y ∧ sv d j' = j ∧ sv d k' = k

lemma xsP_self (β : S) (j : ℕ) : xsP β j j = MvPolynomial.X j := by
  simp [xsP]

theorem fixedCert_main (β : S) (G : Inv → P S) {N : ℕ} {y : Inv} {j k : ℕ}
    (hchain : ∀ {y : Inv} {a k : ℕ} {z : Inv}, y ∈ allInvs N → Dominant N y →
      ChainCert N y a k z → G z = G y * Hrec β a k)
    (hc : FixedCert N y j k) : Main β G N y j k := by
  obtain ⟨h, dom, a, k', hj, c, hz⟩ := hc
  have hGz := hchain h.hy dom c
  have hp : FixedPolyId β G y j h.zm h.zp := by
    unfold FixedPolyId
    subst hj
    cases k' with
    | zero =>
      have hz' : h.zm = none := hz
      simp only [xsP_self, hz', hGz, Hrec, add_zero]
      ring
    | succ l =>
      obtain ⟨w, hw, ⟨c2⟩⟩ := hz
      have hGw := hchain h.hy dom c2
      simp only [xsP_self, hw, hGz, hGw, Hrec, ← add_assoc]
      ring
  exact fixed_main β G h hp

theorem combine (β : S) (G : Inv → P S) (N : ℕ) (hg : IsInvGroth β N G)
    (hc : Coverage N)
    (hchain : ∀ {y : Inv} {a k : ℕ} {z : Inv}, y ∈ allInvs N → Dominant N y →
      ChainCert N y a k z → G z = G y * Hrec β a k) :
    TransitionGoal β G N := by
  refine transition_conditional β G N
    (fun y j k => ArcBase N y j k ∨ FixedCert N y j k) ?_ ?_ ?_
  · intro y j k hb
    rcases hb with hb | hb
    · exact arc_main β G hg hb
    · exact fixedCert_main β G hchain hb
  · intro v j k d e hm
    exact edge_main β G N hg v j k d e hm
  · intro n y j k hA
    rcases hc n y j k hA with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end Assembly

#print axioms fixedCert_main
#print axioms combine

end IG
