import LeanProofs.InvolutionGrothendieck.IGWindows

open IGF

namespace IG

set_option maxHeartbeats 3000000 in
theorem strip_row {N d q : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hd : 1 ≤ d) (hn : d < N)
    (hdesc : ev v (d+1) < ev v d) (hna : ev v d ≠ d+1) (hnb : ev v (d+1) ≠ d)
    (hne : susL N d v ≠ v) :
    (crk v d q ≠ crk (theta N d v) d q ↔ sv d (ev v (d+1)) ≤ q ∧ q < sv d (ev v d)) := by
  by_cases hq : q = d
  · rw [hq, corner_psi hv hd hn, corner_theta_noncomm hv hd hn hne]
    simp only [psi, phi, sv]
    split_ifs <;> omega
  · have h1 : crk v d q = crk v (d-1) q + if q < ev v d then 1 else 0 := by
      have := crk_succ v (d-1) q
      rwa [Nat.sub_add_cancel hd] at this
    rw [h1, crk_theta_row hv hd hn hq]
    simp only [sv]
    split_ifs <;> omega

end IG

#print axioms IG.strip_row
