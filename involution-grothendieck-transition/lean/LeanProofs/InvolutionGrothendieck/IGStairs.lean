import LeanProofs.InvolutionGrothendieck.IGLowRank
import LeanProofs.InvolutionGrothendieck.IGTFSixRank
import LeanProofs.InvolutionGrothendieck.IGTFFixed

namespace IG
open IGF

def markJ (v : Inv) (i j : ℕ) := if ev v i < i ∨ j < ev v i then ev v i else j

theorem arc_data {N i j k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hjk : j < k)
    (hk : k ≤ N) (hvj : ev v j = k) (hi : FreeRise v j i) :
    ev (tau v i j) k = i ∧ ev (tau v i j) j = markJ v i j ∧
    ∀ p q, p ≤ N → (crk (tau v i j) p q ≠ crk v p q ↔
      (i ≤ p ∧ p < j ∧ ev v i ≤ q ∧ q < k) ∨
      (ev v i ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)) := by
  obtain ⟨h1,hij,hck,_⟩ := hi
  rw [hvj] at hck
  refine ⟨mark_value hv h1 hij hjk hk hvj hck, ?_⟩
  have hne : ev v i ≠ j := by
    intro h
    have := ev_invol hv h1 (by omega)
    rw [h, hvj] at this
    omega
  unfold markJ
  rcases lt_or_gt_of_ne hne with h|h
  · have hg := (tau_low hv h1 hij h hjk hk rfl hvj).1
    exact ⟨by rw [hg]; split_ifs <;> omega, low_rank hv h1 hij h hjk hk rfl hvj⟩
  · rw [if_pos (Or.inr h)]
    exact ⟨(arc_six_general hv h1 hij h hck hk rfl hvj).1, six_rank hv h1 hij h hck hk rfl hvj⟩

theorem staircase {n N j k p q : ℕ} {v : Inv} (ha : Admissible n N v j k)
    (hf : FreeLaw N) (hjk : j < k) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ inD v j p q ∨ inD v j q p := by
  have hv := ha.2.1
  have hvj := ha.2.2.2.2.2.2
  have hk := ha.2.2.2.2.2.1.trans ha.1.le
  rw [mem_Rset_iff hp hq]
  constructor
  · rintro ⟨g,hg,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free hf ha g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    rcases ((arc_data hv hjk hk hvj h).2.2 p q hp).1 hne with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨i,h,a,b,c,by omega⟩
    · exact Or.inr ⟨i,h,c,d,a,by omega⟩
  · rintro (⟨i,h,a,b,c,d⟩|⟨i,h,a,b,c,d⟩)
    all_goals
      refine ⟨tau v i j,(mem_phiMinus_free hf ha _).2 ⟨i,(freeIn_iff_freeRise v i j).2 h,rfl⟩,?_⟩
      apply ((arc_data hv hjk hk hvj h).2.2 p q hp).2
      omega

#print axioms arc_data
#print axioms staircase
end IG
