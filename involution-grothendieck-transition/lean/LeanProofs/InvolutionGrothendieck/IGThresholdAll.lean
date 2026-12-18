import LeanProofs.InvolutionGrothendieck.IGTFArc
import LeanProofs.InvolutionGrothendieck.IGThresholdEquality

namespace IG
open IGF

theorem threshold_all {n N j k p t : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hp : p = j ∨ p = k) (ht : t < ev v p) :
    ThresholdFace N v (phiMinus N v j) p t := by
  rcases hA.2.2.2.2.1.eq_or_lt with e | h
  · subst k
    have : p = j := hp.elim id id
    subst p
    rw [hA.2.2.2.2.2.2] at ht
    exact tf_fixed hA hF ht
  · exact tf_arc hA hF h hp

theorem threshold_all_eq {n N j k p t : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hp : p = j ∨ p = k) (ht : t < ev v p) :
    {x : Inv | x ∈ Kset N v (phiMinus N v j) ∧ t < ev x p} =
      {x : Inv | x ∈ Kset N v (FilterAt (phiMinus N v j) p t) ∧ t < ev x p} :=
  threshold_face_eq (threshold_all hA hF hp ht)

#print axioms threshold_all_eq
end IG
