import LeanProofs.InvolutionGrothendieck.IGMono

namespace IG
open IGF

theorem lift_row {N d q : ℕ} {w x : Inv} (hw : w ∈ allInvs N) (hx : x ∈ allInvs N)
    (hd : 1 ≤ d) (hn : d < N) (hq : q ≠ d)
    (ha : ev w d < ev w (d+1)) (hb : ev x (d+1) < ev x d)
    (hle : ∀ p, p ≤ N → crk w p q ≤ crk x p q) :
    crk (theta N d w) d q ≤ crk x d q ∧ crk w d q ≤ crk (theta N d x) d q := by
  have h1 := hle (d-1) (by omega)
  have h2 := hle (d+1) (by omega)
  have hd1 : d - 1 + 1 = d := by omega
  have e1 := crk_succ w (d-1) q
  have e2 := crk_succ x (d-1) q
  have e3 := crk_succ w d q
  have e4 := crk_succ x d q
  rw [hd1] at e1 e2
  have t1 := crk_theta_row hw hd hn hq
  have t2 := crk_theta_row hx hd hn hq
  rw [t1, t2]
  constructor <;> split_ifs at * <;> omega

#print axioms lift_row
end IG
