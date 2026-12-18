import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
import LeanProofs.InvolutionGrothendieck.IGTauRelabel
import LeanProofs.InvolutionGrothendieck.IGKequal
import LeanProofs.InvolutionGrothendieck.IGCut
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_map {n N d j k : ℕ} {v : Inv} (hF : FreeLaw N)
    (hA : Admissible n N v j k)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d + 1 ∨ k = d + 1)
    (hdn : j ≠ d ∧ k ≠ d)
    (hc : ∀ g ∈ phiMinus N v j, CutD d (ev v d) g) :
    ∀ g, g ∈ phiMinus N (theta N d v) (sv d j) ↔
      g ∈ (phiMinus N v j).map (theta N d) := by
  intro g
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA'
  have hs : susL N d v ≠ v := by
    intro h
    rcases (susL_fixed_iff hv hd1 hd2).1 h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
  have hθ : theta N d v = susL N d v := by
    unfold theta; rw [if_neg hs]
  have key : ∀ i, FreeIn v i j →
      theta N d (tau v i j) = tau (theta N d v) i (sv d j) := by
    intro i hf
    obtain ⟨a, b, c, e, f⟩ := adj_free_local hA hdesc hne hmark hdn i hf
    have hi1 : 1 ≤ i := hf.1
    have hij : i < j := hf.2.1
    have hjN : j ≤ N := by omega
    have hmem : tau v i j ∈ phiMinus N v j :=
      (mem_phiMinus_free hF hA (tau v i j)).2 ⟨i, hf, rfl⟩
    have hg := hc _ hmem
    have hgm := tau_mem hv hi1 hij hjN
    have hE : d ∉ [i, j, ev v i, ev v j] ∨ d + 1 ∉ [i, j, ev v i, ev v j] :=
      Or.inl (by intro h; simp at h; omega)
    rw [theta_eq_susL_of_cutD hgm hd1 hd2 hne hg, hθ,
      tau_relabel hv hd1 hd2 hi1 hij hjN hE,
      sv_of_ne (d := d) (x := i) (by omega) (by omega)]
  rw [mem_phiMinus_free hF hW g, List.mem_map]
  constructor
  · rintro ⟨i, hf, rfl⟩
    have hf' := (adj_free hA hd1 hd2 hdesc hne hmark hdn i).2 hf
    exact ⟨tau v i j, (mem_phiMinus_free hF hA (tau v i j)).2 ⟨i, hf', rfl⟩,
      key i hf'⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hf, rfl⟩ := (mem_phiMinus_free hF hA a).1 ha
    exact ⟨i, (adj_free hA hd1 hd2 hdesc hne hmark hdn i).1 hf, (key i hf).symm⟩

#print axioms adj_map

end IG
