import Mathlib
import LeanProofs.InvolutionGrothendieck.IGRevCase1
import LeanProofs.InvolutionGrothendieck.IGRevCase2
import LeanProofs.InvolutionGrothendieck.IGRevCase3
import LeanProofs.InvolutionGrothendieck.IGRevCase4
import LeanProofs.InvolutionGrothendieck.IGRevCase5
import LeanProofs.InvolutionGrothendieck.IGRevCase6

namespace IG
open IGF

theorem rev_tau {N k l : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ N) (hvk : ev v k ≤ k) (hvl : ev v k < ev v l) : revI N (tau v k l) = tau (revI N v) (N+1-l) (N+1-k) := by
  have h1 := ev_invol hv hk (by omega : k ≤ N)
  have h2 := ev_invol hv (by omega : 1 ≤ l) hl
  have r1 := ev_range hv hk (by omega : k ≤ N)
  have r2 := ev_range hv (by omega : 1 ≤ l) hl
  generalize hj : ev v k = j at *
  generalize hc : ev v l = c at *
  obtain ⟨r1a, r1b⟩ := r1
  obtain ⟨r2a, r2b⟩ := r2
  rcases lt_or_eq_of_le hvk with hlt | heq
  · have hck : c ≠ k := by
      intro h
      rw [h, hj] at h2
      omega
    rcases lt_trichotomy c l with hcl | hcl | hcl
    · rcases lt_or_gt_of_ne hck with hck' | hck'
      · exact rev_case6 (a := j) (b := c) (c := k) (d := l) hv r1a hvl hck' hkl hl h1 h2 hj hc
      · exact rev_case4 (a := j) (b := k) (c := c) (d := l) hv r1a hlt hck' hcl hl h1 hj h2 hc
    · exact rev_case5 (a := j) (b := k) (c := l) hv r1a hlt hkl hl h1 hj (by rw [hc]; exact hcl)
    · exact rev_case3 (a := j) (b := k) (c := l) (d := c) hv r1a hlt hkl hcl r2b h1 hj hc h2
  · have hk' : ev v k = k := by rw [hj]; exact heq
    have hck : c ≠ k := by
      intro h
      rw [h, hj] at h2
      omega
    rcases lt_trichotomy c l with hcl | hcl | hcl
    · have hkc : k < c := by omega
      exact rev_case1 (a := k) (b := c) (c := l) hv hk hkc hcl hl hk' h2 hc
    · exact rev_case0 (a := k) (b := l) hv hk hkl hl hk' (by rw [hc]; exact hcl)
    · exact rev_case2 (a := k) (b := l) (c := c) hv hk hkl hcl r2b hk' hc h2

#print axioms rev_tau

end IG
