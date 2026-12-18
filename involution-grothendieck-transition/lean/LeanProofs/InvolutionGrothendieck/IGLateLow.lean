import LeanProofs.InvolutionGrothendieck.IGInactive

namespace IG
open IGF

theorem fd_late {N j k a : ℕ} {v x : Inv} (D : FaceData N j k v x)
    (h1 : 1 ≤ a) (ha : a < j) (hd : ev x a ≠ ev v a) (hxj : j < ev x j) :
    j < ev v a := by
  by_contra hlt
  have hjk := D.hjk
  have hj1 := D.hj1
  have hj := D.hj
  have hle : ev v a ≤ j := by omega
  have haN : a ≤ N := by have := D.hj; omega
  have hne : ev v a ≠ j := by
    intro h
    have := ev_invol D.hv h1 haN
    rw [h, D.hvk] at this
    omega
  have hlj : ev v a < j := by omega
  have hc := late_clean D.hv D.hx D.hj1 D.hj D.hjk D.hk D.hvk hxj D.dom D.eq
  have side : ∀ a', 1 ≤ a' → a' ≤ j - 1 → (j < ev x a' ↔ j < ev v a') := by
    intro a' ha1 ha2
    obtain ⟨p, rfl⟩ : ∃ p, a' = p + 1 := ⟨a' - 1, by omega⟩
    have hjN := D.hj
    have e1 := crk_succ x p j
    have e2 := crk_succ v p j
    have c1 := hc p (by omega)
    have c2 := hc (p + 1) (by omega)
    split_ifs at e1 e2 <;> omega
  apply hd
  apply keep_low D.hv D.hx D.hj D.hjk D.hvk (by omega) (by omega) D.dom side _ (fun _ => fd_bound D) a h1 (by omega) hlj
  intro z hz hza hzj hch _ 
  by_contra hn
  have hp := (ev_range D.hv hz (by omega)).1
  have := (fd_inactive D hp hzj (fd_inverse D hz (by omega) hch) hn).2.2.2
  omega

#print axioms fd_late
end IG
