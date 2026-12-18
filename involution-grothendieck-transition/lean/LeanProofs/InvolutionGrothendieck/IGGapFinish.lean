import LeanProofs.InvolutionGrothendieck.IGGapRow

namespace IG
open IGF

def GapProfile (N d : ℕ) (v : Inv) (H : List Inv) : Prop :=
 (∀ q, q ≤ N → q ≠ d → (d,q) ∉ Rset N v H → crk v d q ≠ crk (theta N d v) d q → (d-1,q) ∉ Rset N v H ∨ (d+1,q) ∉ Rset N v H) ∧
 ((d,d) ∉ Rset N v H → crk v d d ≠ crk (theta N d v) d d → (d < ev v d ∧ (d,d-1) ∉ Rset N v H) ∨ (ev v (d+1) ≤ d ∧ (d,d+1) ∉ Rset N v H))

theorem remove_cross {N d : ℕ} {v x : Inv} {H : List Inv} (hd : 1 ≤ d) (hn : d < N)
    (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hH : ∀ g ∈ H, g ∈ allInvs N)
    (hdesc : ev v (d+1) < ev v d) (hgap : GapProfile N d v H)
    (hdom : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q)
    (heq : ∀ p q, p ≤ N → q ≤ N → (p,q) ∉ Rset N v H →
      crk v p q = crk (theta N d v) p q → crk x p q = crk v p q) :
    x ∈ Kset N v H := by
  have off : ∀ p q, p ≤ N → q ≤ N → p ≠ d → q ≠ d → (p,q) ∉ Rset N v H →
      crk x p q = crk v p q := by
    intro p q hp hq hpd hqd hR
    apply heq p q hp hq hR
    exact (crk_theta_off hv hd hn hp hq hpd hqd).symm
  have sym : ∀ p q, p ≤ N → q ≤ N → (p,q) ∉ Rset N v H → (q,p) ∉ Rset N v H := by
    intro p q hp hq hnot hmem
    apply hnot
    rw [mem_Rset_iff hp hq]
    rw [mem_Rset_iff hq hp] at hmem
    obtain ⟨g, hg, hne⟩ := hmem
    refine ⟨g, hg, ?_⟩
    have h1 := crk_symm (hH g hg) p hp q hq
    have h2 := crk_symm hv p hp q hq
    omega
  have row : ∀ q, q ≤ N → q ≠ d → (d,q) ∉ Rset N v H → crk x d q = crk v d q := by
    intro q hq hqd hR
    by_cases hdiff : crk v d q = crk (theta N d v) d q
    · exact heq d q hn.le hq hR hdiff
    · have hg := hgap.1 q hq hqd hR hdiff
      apply gap_row hd hn hv hdesc hqd hdiff (hdom d q hn.le hq)
      rcases hg with h | h
      · left
        exact off (d-1) q (by omega) hq (by omega) hqd h
      · right
        exact off (d+1) q (by omega) hq (by omega) hqd h
  have col : ∀ p, p ≤ N → p ≠ d → (p,d) ∉ Rset N v H → crk x p d = crk v p d := by
    intro p hp hpd hR
    have h1 := row p hp hpd (sym p d hp hn.le hR)
    have h2 := crk_symm hx d hn.le p hp
    have h3 := crk_symm hv d hn.le p hp
    omega
  rw [mem_Kset]
  refine ⟨hx, hdom, ?_⟩
  intro p q hp hq hR
  by_cases hpd : p = d
  · by_cases hqd : q = d
    · rw [hpd, hqd] at hR ⊢
      by_cases hdiff : crk v d d = crk (theta N d v) d d
      · exact heq d d hn.le hn.le hR hdiff
      · rcases hgap.2 hR hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · apply gap_force hd (hdom d d hn.le hn.le)
          left
          exact ⟨h1, col (d-1) (by omega) (by omega) (sym d (d-1) hn.le (by omega) h2)⟩
        · apply gap_force hd (hdom d d hn.le hn.le)
          right
          exact ⟨h1, col (d+1) (by omega) (by omega) (sym d (d+1) hn.le (by omega) h2)⟩
    · rw [hpd] at hR ⊢
      exact row q hq hqd hR
  · by_cases hqd : q = d
    · rw [hqd] at hR ⊢
      exact col p hp hpd hR
    · exact off p q hp hq hpd hqd hR

#print axioms remove_cross

end IG
