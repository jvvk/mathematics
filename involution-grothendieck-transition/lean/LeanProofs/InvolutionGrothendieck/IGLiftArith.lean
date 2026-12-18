import LeanProofs.InvolutionGrothendieck.IGDiag

set_option maxHeartbeats 3000000

namespace IG
open IGF

theorem lift_arith {N d : ℕ} {w x : Inv} (hw : w ∈ allInvs N) (hx : x ∈ allInvs N)
    (hd : 1 ≤ d) (hn : d < N) (ha : ev w d < ev w (d+1)) (hb : ev x (d+1) < ev x d)
    (hle : ∀ p q, p ≤ N → q ≤ N → crk w p q ≤ crk x p q) :
    crk w (d-1) (d+1) + max 1 (phi d w) ≤ crk x (d-1) (d+1) + psi d x ∧
    crk w (d-1) (d+1) + psi d w ≤ crk x (d-1) (d+1) + phi d x := by
  have h1 := hle (d-1) (d+1) (by omega) (by omega)
  have h2 := hle (d-1) (d-1) (by omega) (by omega)
  have h3 := hle (d+1) (d+1) (by omega) (by omega)
  have lw := diag_low hw hd hn
  have hw' := diag_high hw hd hn
  have lx := diag_low hx hd hn
  have hx' := diag_high hx hd hn
  rw [lw, lx] at h2
  rw [hw', hx'] at h3
  clear lw lx hw' hx'
  have noRight : ev w d ≠ d + 1 := by
    intro hh
    have hi := ev_invol hw (a := d) hd (by omega)
    rw [hh] at hi
    omega
  have noLeft : ev w (d+1) ≠ d := by
    intro hh
    have hi := ev_invol hw (a := d+1) (by omega) (by omega)
    rw [hh] at hi
    omega
  unfold phi psi
  constructor
  · split_ifs at h2 h3 ⊢ <;> omega
  · split_ifs at h2 h3 ⊢ <;> omega

#print axioms lift_arith

end IG
