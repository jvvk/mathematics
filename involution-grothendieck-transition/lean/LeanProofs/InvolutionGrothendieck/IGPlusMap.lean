import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjMap
import LeanProofs.InvolutionGrothendieck.IGPlusActive
import LeanProofs.InvolutionGrothendieck.IGPlusSupport

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_plus_map {n N d j k : ℕ} {v : Inv} (hF : FreeLaw N)
    (hA : Admissible n N v j k)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d ∨ k = d)
    (hdn : j ≠ d + 1 ∧ k ≠ d + 1)
    (hc : ∀ g ∈ phiPlus N v k, CutD d (ev v (d + 1) + 1) g) :
    ∀ g, g ∈ phiPlus N (theta N d v) (sv d k) ↔
      g ∈ (phiPlus N v k).map (theta N d) := by
  intro g
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA'
  have hs : susL N d v ≠ v := by
    intro h
    rcases (susL_fixed_iff hv hd1 hd2).1 h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
  have hθ : theta N d v = susL N d v := by
    unfold theta; rw [if_neg hs]
  have hne2 : ev v (d + 1) + 1 ≠ d + 1 := by
    intro h
    have h1 : ev v (d + 1) = d := by omega
    have i2 := gen_ev_invol hv (i := d + 1) (by omega) (by omega)
    rw [h1] at i2
    exact hne i2
  have key : ∀ l, FreeOut N v k l →
      theta N d (tau v k l) = tau (theta N d v) (sv d k) l := by
    intro l hl
    obtain ⟨a, b, c, e⟩ := adj_plus_free_local hA hdesc hne hmark hdn l hl
    have hi1 : 1 ≤ k := hl.1.1
    have hij : k < l := hl.1.2.1
    have hjN : l ≤ N := hl.2
    have hmem : tau v k l ∈ phiPlus N v k :=
      (mem_phiPlus_free hF hA (tau v k l)).2 ⟨l, hl, rfl⟩
    have hg := hc _ hmem
    have hgm := tau_mem hv hi1 hij hjN
    have hE : d ∉ [k, l, ev v k, ev v l] ∨ d + 1 ∉ [k, l, ev v k, ev v l] :=
      Or.inr (by intro h; simp at h; omega)
    rw [theta_eq_susL_of_cutD hgm hd1 hd2 hne2 hg, hθ,
      tau_relabel hv hd1 hd2 hi1 hij hjN hE,
      sv_of_ne (d := d) (x := l) (by omega) (by omega)]
  rw [mem_phiPlus_free hF hW g, List.mem_map]
  constructor
  · rintro ⟨l, hf, rfl⟩
    have hf' := (adj_plus_free hA hd1 hd2 hdesc hne hmark hdn l).2 hf
    exact ⟨tau v k l, (mem_phiPlus_free hF hA (tau v k l)).2 ⟨l, hf', rfl⟩,
      key l hf'⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, hf, rfl⟩ := (mem_phiPlus_free hF hA a).1 ha
    exact ⟨l, (adj_plus_free hA hd1 hd2 hdesc hne hmark hdn l).1 hf, (key l hf).symm⟩

#print axioms adj_plus_map

end IG
