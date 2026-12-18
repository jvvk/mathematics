import LeanProofs.InvolutionGrothendieck.IGTFSixRank
import LeanProofs.InvolutionGrothendieck.IGTFCrossLaw
import LeanProofs.InvolutionGrothendieck.IGTFFixed

open IGF
namespace IG

theorem cross_generators {n N j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hjk : j < k) (hc : ∀ i, FreeIn v i j → j < ev v i) :
    CrossLaw N j k v (phiMinus N v j) := by
  have hv := hA.2.1
  have hvj := hA.2.2.2.2.2.2
  have hk : k ≤ N := hA.2.2.2.2.2.1.trans hA.1.le
  have gen : ∀ i, FreeIn v i j → CrossGen N j k v (tau v i j) i := by
    intro i hi
    have hck := hi.2.2.1
    rw [hvj] at hck
    have hjc := hc i hi
    exact ⟨mark_value hv hi.1 hi.2.1 hjk hk hvj hck,
      (arc_six_general hv hi.1 hi.2.1 hjc hck hk rfl hvj).1,
      fun p q hp _ => six_rank hv hi.1 hi.2.1 hjc hck hk rfl hvj p q hp⟩
  refine ⟨fun i h => Or.inl (hc i ((freeIn_iff_freeRise v i j).2 h)), ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := (mem_phiMinus_free hF hA g).1 hg
    exact ⟨i,(freeIn_iff_freeRise v i j).1 hi,gen i hi⟩
  · intro i hi
    have h := (freeIn_iff_freeRise v i j).2 hi
    exact ⟨_,(mem_phiMinus_free hF hA _).2 ⟨i,h,rfl⟩,gen i h⟩

#print axioms cross_generators
end IG
