import Mathlib
import LeanProofs.InvolutionGrothendieck.IGGenerators
import LeanProofs.InvolutionGrothendieck.IGFixK
import LeanProofs.InvolutionGrothendieck.IGBase

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem WForm.fixedData {n N c j : ℕ} {y : Inv}
    (hF : FreeLaw N) (hw : WForm n N c y) (hA : Admissible n N y j j)
    (hc : c < j) (hj : j ≤ n - c) :
    ∃ h : FixedBase N y j j,
      h.zp = tau y j (if j = n - c then n + 1 else j + 1) ∧
      h.zm = (if j = c + 1 then none else some (tau y (j - 1) j)) := by
  have hy : y ∈ allInvs N := hA.2.1
  have hlp : (if j < n - c then j + 1 else n + 1)
      = (if j = n - c then n + 1 else j + 1) := by
    split_ifs <;> omega
  have hlin := linv_plus hF hw hA
  rw [hlp] at hlin
  have hne : y ≠ tau y j (if j = n - c then n + 1 else j + 1) := by
    intro e
    rw [← e] at hlin
    omega
  have hKp : KpFin N y j = {y, tau y j (if j = n - c then n + 1 else j + 1)} := by
    unfold KpFin Kplus
    exact WForm.pairK hw hc hj rfl (fun v => by rw [mem_phiPlus hF hw hA v, hlp])
  by_cases h : j = c + 1
  · have hphi : phiMinus N y j = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun v hv => by
        obtain ⟨⟨_, h2⟩, _⟩ := (mem_phiMinus hF hw hA v).1 hv
        omega
    refine ⟨⟨hy, rfl, tau y j (if j = n - c then n + 1 else j + 1), hlin, hne, hKp,
      none, ?_, ?_⟩, rfl, ?_⟩
    · show KmFin N y j = {y}
      unfold KmFin Kminus
      rw [hphi]
      exact Kset_nil_toFinset hy
    · intro w e
      cases e
    · rw [if_pos h]
  · have hj1 : c + 1 < j := by omega
    have hl2 := linv_minus hF hw hA ⟨hc, hj, rfl⟩ hj1
    have hne2 : y ≠ tau y (j - 1) j := by
      intro e
      rw [← e] at hl2
      omega
    have hKm : KmFin N y j = {y, tau y (j - 1) j} := by
      unfold KmFin Kminus
      refine WForm.pairK (t := j - 1) hw (by omega) (by omega) ?_ ?_
      · rw [if_neg (by omega)]
        omega
      · intro v
        rw [mem_phiMinus hF hw hA v]
        constructor
        · rintro ⟨_, h'⟩
          exact h'
        · intro h'
          exact ⟨⟨⟨hc, hj, rfl⟩, hj1⟩, h'⟩
    refine ⟨⟨hy, rfl, tau y j (if j = n - c then n + 1 else j + 1), hlin, hne, hKp,
      some (tau y (j - 1) j), ?_, ?_⟩, rfl, ?_⟩
    · exact hKm
    · intro w e
      have := Option.some.inj e
      subst this
      exact ⟨hl2, hne2⟩
    · rw [if_neg h]

#print axioms WForm.fixedData

end IG
