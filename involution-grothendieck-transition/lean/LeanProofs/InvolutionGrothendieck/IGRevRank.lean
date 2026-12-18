import LeanProofs.InvolutionGrothendieck.IGMirror
import LeanProofs.InvolutionGrothendieck.IGSym

open IGF

namespace IG

theorem rev_rank {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) (p q : ℕ) (hp : p ≤ N) (hq : q ≤ N) : crk (revI N y) p q = crk y (N-q) (N-p) := by
  have key : ∀ p, p ≤ N → crk (revI N y) p q + q = crk y (N-p) (N-q) + p := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [crk_zero_left]
      simp only [Nat.sub_zero]
      rw [crk_top hy (by omega)]
      omega
    | succ p ih =>
      intro hp1
      have h := ih (by omega)
      rw [crk_succ]
      have e := ev_revI (y := y) (i := p+1) (by omega) (by omega)
      have e2 : N + 1 - (p+1) = N - p := by omega
      rw [e2] at e
      have hN : N - p = (N-(p+1)) + 1 := by omega
      have c := crk_succ y (N-(p+1)) (N-q)
      rw [← hN] at c
      have r := ev_range hy (a := N-p) (by omega) (by omega)
      rw [e]
      split_ifs at c ⊢ <;> omega
  have k := key p hp
  have s := crk_symm hy (N-p) (by omega) (N-q) (by omega)
  omega

end IG

#print axioms IG.rev_rank
