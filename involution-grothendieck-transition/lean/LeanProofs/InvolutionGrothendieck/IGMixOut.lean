import LeanProofs.InvolutionGrothendieck.IGMixSingle

namespace IG
open IGF

theorem mix_out {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) {x : Inv}
    (hx : x ∈ Kset N v [tau v d j]) :
    ev x (d+1) < ev x d ∧ theta N d x ∉ Kset N v (phiMinus N v j) := by
  have W := mix_witness M
  have hd1 := M.D.hd
  have hd2 := M.D.hn
  have hcv : CutD d (ev v d) v := ⟨le_refl _, M.D.desc⟩
  have hc := witness_cutD W hd1 hd2 (by rw [M.fix]; exact hd1)
    (by rw [M.fix]; omega) M.D.ne hx hcv
  obtain ⟨c1, c2⟩ := hc
  rw [M.fix] at c1 c2
  have ag := witness_agree W hd1 hd2 (by rw [M.fix]; omega) hx
    (p := d-1) (by omega) (by omega)
  rw [M.fix] at ag
  refine ⟨by omega, ?_⟩
  intro hmem
  have hK := (mem_Kset.mp hmem).2.1 d (d-1) (by omega) (by omega)
  have hxA := (mem_Kset.mp hx).1
  have row := crk_theta_row hxA hd1 hd2 (q := d-1) (by omega)
  have hn : ¬ (d-1 < ev x (d+1)) := by omega
  rw [if_neg hn, add_zero] at row
  have hs := crk_succ v (d-1) (d-1)
  have h1 : d - 1 + 1 = d := by omega
  rw [h1, M.fix, if_pos (by omega)] at hs
  omega

#print axioms mix_out

end IG
