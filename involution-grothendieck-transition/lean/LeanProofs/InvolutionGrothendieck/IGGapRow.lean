import LeanProofs.InvolutionGrothendieck.IGMono
import LeanProofs.InvolutionGrothendieck.IGPull

namespace IG
open IGF

theorem gap_force {d q : ℕ} {v x : Inv} (hd : 1 ≤ d)
    (hdom : crk v d q ≤ crk x d q)
    (h : (q < ev v d ∧ crk x (d-1) q = crk v (d-1) q) ∨
      (ev v (d+1) ≤ q ∧ crk x (d+1) q = crk v (d+1) q)) :
    crk x d q = crk v d q := by
  have hk : d - 1 + 1 = d := by omega
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
  · have h1 := crk_succ x (d-1) q
    have h2 := crk_succ v (d-1) q
    rw [hk] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h1 := crk_succ x d q
    have h2 := crk_succ v d q
    split_ifs at h1 h2 <;> omega

theorem gap_row {N d q : ℕ} {v x : Inv} (hd : 1 ≤ d) (hn : d < N)
    (hv : v ∈ allInvs N) (hdesc : ev v (d+1) < ev v d) (hq : q ≠ d)
    (hdiff : crk v d q ≠ crk (theta N d v) d q)
    (hdom : crk v d q ≤ crk x d q)
    (h : crk x (d-1) q = crk v (d-1) q ∨ crk x (d+1) q = crk v (d+1) q) :
    crk x d q = crk v d q := by
  have hk : d - 1 + 1 = d := by omega
  have h1 := crk_theta_row hv hd hn hq
  have h2 := crk_succ v (d-1) q
  rw [hk] at h2
  have hq' : ev v (d+1) ≤ q ∧ q < ev v d := by
    split_ifs at h1 h2 <;> omega
  rcases h with h | h
  · exact gap_force hd hdom (Or.inl ⟨hq'.2, h⟩)
  · exact gap_force hd hdom (Or.inr ⟨hq'.1, h⟩)

end IG

#print axioms IG.gap_force
#print axioms IG.gap_row
