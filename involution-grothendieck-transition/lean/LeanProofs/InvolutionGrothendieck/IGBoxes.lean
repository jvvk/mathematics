import LeanProofs.InvolutionGrothendieck.IGStairs
import LeanProofs.InvolutionGrothendieck.IGThresholdEquality
namespace IG
open IGF

theorem all_support {N i j k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hjk : j ≤ k)
    (hk : k ≤ N) (hvj : ev v j = k) (hi : FreeRise v j i) :
    ∀ p q, p ≤ N → (crk (tau v i j) p q ≠ crk v p q ↔
      (i ≤ p ∧ p < j ∧ ev v i ≤ q ∧ q < k) ∨
      (ev v i ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)) := by
  rcases hjk.eq_or_lt with h | h
  · subst j
    exact (fixed_rank hv hi.1 hi.2.1 hk hvj (hi.2.2.1.trans_eq hvj)).2
  · exact (arc_data hv h hk hvj hi).2.2

theorem all_boxes {n N j k p q : ℕ} {v : Inv} (ha : Admissible n N v j k)
    (hf : FreeLaw N) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ inD v j p q ∨ inD v j q p := by
  have hv := ha.2.1
  have hvj := ha.2.2.2.2.2.2
  have hk := ha.2.2.2.2.2.1.trans ha.1.le
  rw [mem_Rset_iff hp hq]
  constructor
  · rintro ⟨g,hg,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free hf ha g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    rcases ((all_support hv ha.2.2.2.2.1 hk hvj h) p q hp).1 hne with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨i,h,a,b,c,by omega⟩
    · exact Or.inr ⟨i,h,c,d,a,by omega⟩
  · rintro (⟨i,h,a,b,c,d⟩|⟨i,h,a,b,c,d⟩)
    all_goals
      refine ⟨tau v i j,(mem_phiMinus_free hf ha _).2 ⟨i,(freeIn_iff_freeRise v i j).2 h,rfl⟩,?_⟩
      apply ((all_support hv ha.2.2.2.2.1 hk hvj h) p q hp).2
      omega

#print axioms all_boxes
end IG
