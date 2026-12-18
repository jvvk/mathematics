import LeanProofs.InvolutionGrothendieck.IGRevRank
import LeanProofs.InvolutionGrothendieck.IGKequal

namespace IG
open IGF

theorem rev_kset {N : ℕ} {v x : Inv} {G H : List Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hg : ∀ g ∈ G, g ∈ allInvs N) (hh : ∀ h, h ∈ H ↔ ∃ g ∈ G, revI N g = h) : (revI N x ∈ Kset N (revI N v) H ↔ x ∈ Kset N v G) := by
  have hr : ∀ p q, p ≤ N → q ≤ N → ((p,q) ∈ Rset N (revI N v) H ↔ (N-q,N-p) ∈ Rset N v G) := by
    intro p q hp hq
    rw [mem_Rset_iff hp hq, mem_Rset_iff (Nat.sub_le N q) (Nat.sub_le N p)]
    constructor
    · rintro ⟨h, hhH, hne⟩
      obtain ⟨g, hgG, rfl⟩ := (hh h).1 hhH
      refine ⟨g, hgG, ?_⟩
      rw [rev_rank (hg g hgG) p q hp hq, rev_rank hv p q hp hq] at hne
      exact hne
    · rintro ⟨g, hgG, hne⟩
      refine ⟨revI N g, (hh _).2 ⟨g, hgG, rfl⟩, ?_⟩
      rw [rev_rank (hg g hgG) p q hp hq, rev_rank hv p q hp hq]
      exact hne
  rw [mem_Kset, mem_Kset]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨hx, ?_, ?_⟩
    · intro p q hp hq
      have := h1 (N-q) (N-p) (Nat.sub_le N q) (Nat.sub_le N p)
      rw [rev_rank hv _ _ (Nat.sub_le N q) (Nat.sub_le N p),
        rev_rank hx _ _ (Nat.sub_le N q) (Nat.sub_le N p),
        Nat.sub_sub_self hp, Nat.sub_sub_self hq] at this
      exact this
    · intro p q hp hq hn
      have hn' : (N-q, N-p) ∉ Rset N (revI N v) H := by
        intro hm
        apply hn
        have := (hr (N-q) (N-p) (Nat.sub_le N q) (Nat.sub_le N p)).1 hm
        rwa [Nat.sub_sub_self hp, Nat.sub_sub_self hq] at this
      have := h2 (N-q) (N-p) (Nat.sub_le N q) (Nat.sub_le N p) hn'
      rw [rev_rank hv _ _ (Nat.sub_le N q) (Nat.sub_le N p),
        rev_rank hx _ _ (Nat.sub_le N q) (Nat.sub_le N p),
        Nat.sub_sub_self hp, Nat.sub_sub_self hq] at this
      exact this
  · rintro ⟨_, h1, h2⟩
    refine ⟨revI_mem hx, ?_, ?_⟩
    · intro p q hp hq
      rw [rev_rank hv p q hp hq, rev_rank hx p q hp hq]
      exact h1 _ _ (Nat.sub_le N q) (Nat.sub_le N p)
    · intro p q hp hq hn
      have hn' : (N-q, N-p) ∉ Rset N v G := fun hm => hn ((hr p q hp hq).2 hm)
      have := h2 (N-q) (N-p) (Nat.sub_le N q) (Nat.sub_le N p) hn'
      rw [rev_rank hv p q hp hq, rev_rank hx p q hp hq]
      exact this

end IG

#print axioms IG.rev_kset
