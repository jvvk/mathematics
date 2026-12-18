import LeanProofs.InvolutionGrothendieck.IGPadCells
import LeanProofs.InvolutionGrothendieck.IGTailK
import LeanProofs.InvolutionGrothendieck.IGPadInv

namespace IG
open IGF

theorem pad_sets {B N : ℕ} {v w : Inv} {G H : List Inv} (h : B ≤ N)
    (hw : w ∈ allInvs N) (ht : FixTail B N w) (he : Agrees B v w)
    (m : GenMatch B N G H) :
    (Kset N w H).toFinset = (Kset B v G).toFinset.image (Pad B N) := by
  ext x
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · intro hx
    have hxa := mem_Kset.1 hx
    have htail := k_tail hw ht m.2.2 hx
    obtain ⟨a, haI, rfl⟩ := unpad h hxa.1 htail
    have hP := pad_inv h haI
    refine ⟨a, ?_, rfl⟩
    rw [mem_Kset]
    refine ⟨haI, ?_, ?_⟩
    · intro p q hp hq
      rw [agree_rank he hp q,agree_rank hP.2.1 hp q]
      exact hxa.2.1 p q (hp.trans h) (hq.trans h)
    · intro p q hp hq hr
      rw [agree_rank he hp q,agree_rank hP.2.1 hp q]
      exact hxa.2.2 p q (hp.trans h) (hq.trans h) (fun hh => hr ((agree_region h he m hp hq).2 hh))
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨haI,dom,eq⟩ := mem_Kset.1 ha
    obtain ⟨hxI,he',ht'⟩ := pad_inv h haI
    refine mem_Kset.2 ⟨hxI,?_,?_⟩
    · intro p q hp hq
      by_cases b : p ≤ B ∧ q ≤ B
      · rw [← agree_rank he b.1 q,← agree_rank he' b.1 q]
        exact dom p q b.1 b.2
      · exact (rank_tail hxI hw ht' ht hp hq (by omega)).ge
    · intro p q hp hq hr
      by_cases b : p ≤ B ∧ q ≤ B
      · rw [← agree_rank he b.1 q,← agree_rank he' b.1 q]
        exact eq p q b.1 b.2 (fun hh => hr ((agree_region h he m b.1 b.2).1 hh))
      · exact rank_tail hxI hw ht' ht hp hq (by omega)

#print axioms pad_sets
end IG
