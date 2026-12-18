import Mathlib
import LeanProofs.InvolutionGrothendieck.IGArcK
import LeanProofs.InvolutionGrothendieck.IGArcDiag
import LeanProofs.InvolutionGrothendieck.IGGenerators
import LeanProofs.InvolutionGrothendieck.IGBase

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem WForm.arcBase {n N c j k : ℕ} {y : Inv} (hw : WForm n N c y) (hF : FreeLaw N)
    (hA : Admissible n N y j k) (h1 : 1 ≤ j) (hj : j ≤ c) (hk : k = n + 1 - j) :
    ArcBase N y j k := by
  subst hk
  have h2c := hw.2.2.1
  have hif : ¬ (n + 1 - j < n - c) := by omega
  obtain ⟨gm, ga, gd, gb, go⟩ := arc_move hw h1 hj
  have go' : ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ n + 1 → i ≠ n + 1 - j →
      ev (tau y (n + 1 - j) (n + 1)) i = ev y i :=
    fun i a b c' d e => go i a b c' e d
  have hplus : ∀ v, v ∈ phiPlus N y (n + 1 - j) ↔ v = tau y (n + 1 - j) (n + 1) := by
    intro v
    rw [mem_phiPlus hF hw hA v, if_neg hif]
  have hnil : phiMinus N y j = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro v hv
    have := (mem_phiMinus hF hw hA v).1 hv
    obtain ⟨⟨⟨a, b, c'⟩, d⟩, _⟩ := this
    omega
  refine ⟨hw.1, hw.dominant, by omega, tau y (n + 1 - j) (n + 1), gm,
    arc_dominant hw h1 hj rfl go' ga gd gb, ?_, arc_not_mem hw h1 hj rfl,
    arc_invDiag hw h1 hj rfl go' ga gd gb, ?_, ?_⟩
  · have := linv_plus hF hw hA
    rwa [if_neg hif] at this
  · unfold KmFin Kminus
    rw [hnil]
    exact Kset_nil_toFinset hw.1
  · unfold KpFin
    exact WForm.arcK hw h1 hj rfl hplus

#print axioms WForm.arcBase

end IG
