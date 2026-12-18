import LeanProofs.InvolutionGrothendieck.IGMixCut
import LeanProofs.InvolutionGrothendieck.IGMixOut
import LeanProofs.InvolutionGrothendieck.IGMixGlue
import LeanProofs.InvolutionGrothendieck.IGMixPair
import LeanProofs.InvolutionGrothendieck.IGMixCorner

namespace IG
open IGF

theorem mixed_step {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) (hF : FreeLaw N) :
    StepTD N d (KmFin N v j) (KmFin N w j) := by
  refine mix_glue (mix_single M hF) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset] at hx
    rw [mem_KmFin_Kset]
    refine Kset_mono_sub ?_ x hx
    intro g hg
    have hg' : g = tau v d j := List.mem_singleton.mp hg
    subst hg'
    have ht := (mix_filter M hF (mix_d M) (tau v d j)).2 rfl
    exact List.mem_of_mem_filter ht
  · intro x hx
    rw [List.mem_toFinset] at hx
    refine ⟨(mix_out M hx).1, ?_⟩
    rw [mem_KmFin_Kset]
    exact (mix_out M hx).2
  · intro x hxK hxT
    rw [mem_KmFin_Kset] at hxK ⊢
    by_cases h : ev x j ≤ ev v (d+1)
    · exact mix_theta M hF (mix_d M) hxK (mix_pair M hF hxK h)
    · exfalso
      have hlt : ev v (d+1) < ev x j := by omega
      have hdesc := M.D.desc
      have hfix := M.fix
      have hj := M.hj
      have ht : ev v (d+1) < j := by omega
      have hface := tf_fixed_closed M.D.V hF ht x hxK hlt
      apply hxT
      rw [List.mem_toFinset]
      refine Kset_mono_sub ?_ x hface
      intro g hg
      have hg1 := (mix_filter M hF (mix_d M) g).1 hg
      rw [hg1]
      simp

end IG

#print axioms IG.mixed_step
