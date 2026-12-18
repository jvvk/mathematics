import LeanProofs.InvolutionGrothendieck.IGTFCrossGen
import LeanProofs.InvolutionGrothendieck.IGTFCrossFace
import LeanProofs.InvolutionGrothendieck.IGBetaCells

open IGF
namespace IG

/-- Every active rise on the minus side crosses the marked arc. -/
def CrossingRises (v : Inv) (j : ℕ) : Prop :=
  ∀ i, FreeIn v i j → j < ev v i

theorem tf_cross {n N j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hjk : j < k) (hc : CrossingRises v j) :
    ∀ t, ThresholdFace N v (phiMinus N v j) j t ∧
      ThresholdFace N v (phiMinus N v j) k t := by
  have hL := cross_generators hA hF hjk hc
  have hvk := adm_ev_k hA
  obtain ⟨hn, hv, _, hj1, _, hkn, hvj⟩ := hA
  have hJ : j ≤ N := by omega
  have hK : k ≤ N := by omega
  have hD := cross_dual hv hj1 hJ hK hvj hL
  intro t
  exact ⟨tf_cross_law hv hK hJ hvk hD, tf_cross_law hv hJ hK hvj hL⟩

theorem threshold_fixed_or_cross {n N j k p t : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hp : p = j ∨ p = k) (ht : t < ev v p)
    (hc : j = k ∨ CrossingRises v j) :
    ThresholdFace N v (phiMinus N v j) p t := by
  by_cases he : j = k
  · subst k
    have h : p = j := hp.elim id id
    subst p
    rw [hA.2.2.2.2.2.2] at ht
    exact tf_fixed hA hF ht
  have h := tf_cross hA hF (lt_of_le_of_ne hA.2.2.2.2.1 he) (hc.resolve_left he) t
  rcases hp with h' | h'
  · rw [h']; exact h.1
  · rw [h']; exact h.2

#print axioms tf_cross
#print axioms threshold_fixed_or_cross

theorem adjBeta_fixed_or_cross {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d + 1) < ev v d)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hprof : RowProfile N d (theta N d v) (phiMinus N (theta N d v) (sv d j)))
    (hgap : GapProfile N d v (HDesc N d v j))
    (hc : j = k ∨ CrossingRises v j) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  exact adjBeta_of_profiles hA hd hn hm he hF hW hvd hR hprof hgap
    (threshold_fixed_or_cross hA hF (hm.imp Eq.symm Eq.symm) hvd hc)

#print axioms adjBeta_fixed_or_cross
end IG
