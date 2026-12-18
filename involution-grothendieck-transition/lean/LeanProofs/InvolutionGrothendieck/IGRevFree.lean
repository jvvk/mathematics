import LeanProofs.InvolutionGrothendieck.IGRevRank
import LeanProofs.InvolutionGrothendieck.IGKequal

namespace IG
open IGF

theorem rev_free {N k l : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ N) :
    FreeIn (revI N v) (N+1-l) (N+1-k) ↔ FreeIn v k l := by
  have rl := ev_range hv (a := l) (by omega) hl
  have rk := ev_range hv (a := k) hk (by omega)
  have fl : ev (revI N v) (N+1-l) = N + 1 - ev v l := by
    rw [ev_revI (by omega) (by omega)]
    have : N + 1 - (N + 1 - l) = l := by omega
    rw [this]
  have fk : ev (revI N v) (N+1-k) = N + 1 - ev v k := by
    rw [ev_revI (by omega) (by omega)]
    have : N + 1 - (N + 1 - k) = k := by omega
    rw [this]
  unfold FreeIn
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hk, hkl, ?_, ?_⟩
    · rw [fl, fk] at h3; omega
    · rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have rt := ev_range hv (a := t) (by omega) (by omega)
      apply h4
      refine ⟨N+1-t, by omega, by omega, ?_, ?_⟩
      · rw [fl, ev_revI (by omega) (by omega)]
        have : N + 1 - (N + 1 - t) = t := by omega
        rw [this]; omega
      · rw [fk, ev_revI (by omega) (by omega)]
        have : N + 1 - (N + 1 - t) = t := by omega
        rw [this]; omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [fl, fk]; omega
    · rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have rs := ev_range hv (a := N+1-s) (by omega) (by omega)
      have fs : ev (revI N v) s = N + 1 - ev v (N+1-s) := ev_revI (by omega) (by omega)
      rw [fl, fs] at hs3
      rw [fk, fs] at hs4
      apply h4
      refine ⟨N+1-s, by omega, by omega, ?_, ?_⟩
      · omega
      · omega

end IG

#print axioms IG.rev_free
