import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPair
import LeanProofs.InvolutionGrothendieck.IGTop
import LeanProofs.InvolutionGrothendieck.IGFixDiag

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem chain_core {n N c t r : ℕ} {y : Inv} (hw : WForm n N c y)
    (hct : c + 1 ≤ t) (htn : t ≤ n - c)
    (hr : r = if t = n - c then n + 1 else t + 1) :
    Nonempty (ChainCert N y (c + 1) (t - (c + 1)) (tau y t r)) := by
  have hn := hw.2.1
  have h2c := hw.2.2.1
  have hr' : (t = n - c ∧ r = n + 1) ∨ (t < n - c ∧ r = t + 1) := by
    split_ifs at hr with h
    · left; exact ⟨h, hr⟩
    · right; exact ⟨by omega, hr⟩
  have hfix : ∀ i, c < i → i ≤ n - c → ev y i = i := by
    intro i h1 h2
    have e := hw.2.2.2 i (by omega) (by omega)
    rw [if_pos (by omega), if_neg (by omega)] at e
    exact e
  have htr : t < r := by omega
  have hrN : r ≤ N := by omega
  have hyr : ev y r = r := by
    rcases hr' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have e := hw.2.2.2 r (by omega) (by omega)
      rw [if_neg (by omega)] at e
      exact e
    · exact hfix r (by omega) (by omega)
  have hne : c + 1 ≠ r := by omega
  have hu : pairUp y (c + 1) r ∈ allInvs N :=
    pairUp_mem hw.1 (by omega) (by omega) hrN (hfix _ (by omega) (by omega)) hyr
  have hua : ev (pairUp y (c + 1) r) (c + 1) = r := by
    rw [ev_pairUp hw.1 hne (by omega) (by omega), if_pos rfl]
  have hur : ev (pairUp y (c + 1) r) r = c + 1 := by
    rw [ev_pairUp hw.1 hne (by omega) (by omega), if_neg (by omega), if_pos rfl]
  have huo : ∀ i, 1 ≤ i → i ≤ N → i ≠ c + 1 → i ≠ r →
      ev (pairUp y (c + 1) r) i = ev y i := by
    intro i h1 h2 ha hr2
    rw [ev_pairUp hw.1 hne h1 h2, if_neg ha, if_neg hr2]
  obtain ⟨hd, hdisj, hdiag⟩ := fixed_terminal_diag (a := c + 1) hw rfl hct htn hr hu hua hur huo
  refine ⟨⟨pairUp y (c + 1) r, hu, hd, hdisj, hdiag,
    fun i => pairUp y (c + 1 + i) r, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show pairUp y (c + 1 + (t - (c + 1))) r = tau y t r
    have e : c + 1 + (t - (c + 1)) = t := by omega
    rw [e, tau_eq_pairUp htr (hfix t (by omega) htn) hyr]
  · intro i hi
    exact pairUp_mem hw.1 (by omega) (by omega) hrN (hfix _ (by omega) (by omega)) hyr
  · intro i hi
    omega
  · intro i hi
    have hne2 : c + 1 + i ≠ r := by omega
    have h1 : ev (pairUp y (c + 1 + i) r) (c + 1 + i + 1) = c + 1 + i + 1 := by
      rw [ev_pairUp hw.1 hne2 (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      exact hfix _ (by omega) (by omega)
    have h2 : ev (pairUp y (c + 1 + i) r) (c + 1 + i) = r := by
      rw [ev_pairUp hw.1 hne2 (by omega) (by omega), if_pos rfl]
    show ev (pairUp y (c + 1 + i) r) (c + 1 + i + 1) < ev (pairUp y (c + 1 + i) r) (c + 1 + i)
    rw [h1, h2]; omega
  · intro i hi
    have h := theta_pairUp (y := y) (N := N) (d := c + 1 + i) (r := r) hw.1
      (by omega) (by omega) hrN (hfix (c + 1 + i) (by omega) (by omega))
      (hfix (c + 1 + i + 1) (by omega) (by omega)) hyr
    show pairUp y (c + 1 + (i + 1)) r = theta N (c + 1 + i) (pairUp y (c + 1 + i) r)
    exact h.symm
  · intro i hi
    rw [hfix _ (by omega) (by omega), hfix _ (by omega) (by omega)]
    omega
  · have := hw.2.1; omega

theorem IGFixedChain {n N c t : ℕ} {y : Inv} (hw : WForm n N c y)
    (hct : c + 1 ≤ t) (htn : t ≤ n - c) :
    Nonempty (ChainCert N y (c + 1) (t - (c + 1))
      (tau y t (if t = n - c then n + 1 else t + 1))) :=
  chain_core hw hct htn rfl

#print axioms chain_core
#print axioms IGFixedChain

end IG
