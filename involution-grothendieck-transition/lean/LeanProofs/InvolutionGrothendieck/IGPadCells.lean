import LeanProofs.InvolutionGrothendieck.IGPadTau
open IGF
namespace IG

theorem agree_rank {B p : ℕ} {x y : Inv} (h : Agrees B x y) (hp : p ≤ B) (q : ℕ) :
    crk x p q = crk y p q := by
  apply crk_eq_of_agree
  intro a ha hb
  rw [h a ha (hb.trans hp)]

theorem agree_region {B N p q : ℕ} {v w : Inv} {G H : List Inv} (h : B ≤ N)
    (he : Agrees B v w) (m : GenMatch B N G H) (hp : p ≤ B) (hq : q ≤ B) :
    (p,q) ∈ Rset B v G ↔ (p,q) ∈ Rset N w H := by
  rw [mem_Rset_iff hp hq,mem_Rset_iff (hp.trans h) (hq.trans h),agree_rank he hp q]
  constructor
  · rintro ⟨g,hg,hne⟩
    obtain ⟨a,ha,he'⟩ := m.1 g hg
    rw [agree_rank he' hp q] at hne
    exact ⟨a,ha,hne⟩
  · rintro ⟨a,ha,hne⟩
    obtain ⟨g,hg,he'⟩ := m.2.1 a ha
    exact ⟨g,hg,by rw [agree_rank he' hp q]; exact hne⟩

end IG
