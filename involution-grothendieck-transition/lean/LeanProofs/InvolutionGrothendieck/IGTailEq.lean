import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
import LeanProofs.InvolutionGrothendieck.IGSym
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

theorem crk_tail_eq {N d : ℕ} {g v : Inv} (hg : g ∈ allInvs N) (hv : v ∈ allInvs N)
    {q : ℕ} (hoff : ∀ a, d < a → a ≤ N → (q < ev g a ↔ q < ev v a)) (hq : q ≤ N) :
    ∀ t p, p + t = N → d ≤ p → crk g p q = crk v p q := by
  intro t
  induction t with
  | zero =>
    intro p hp _
    have h : p = N := by omega
    rw [h, crk_top hg hq, crk_top hv hq]
  | succ t ih =>
    intro p hp hdp
    have h := ih (p + 1) (by omega) (by omega)
    have h1 := IG.crk_succ g p q
    have h2 := IG.crk_succ v p q
    have he := hoff (p + 1) (by omega) (by omega)
    split_ifs at h1 h2 <;> omega


#print axioms crk_tail_eq
end IG
