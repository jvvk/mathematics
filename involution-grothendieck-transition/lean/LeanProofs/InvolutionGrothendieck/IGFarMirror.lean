import LeanProofs.InvolutionGrothendieck.IGFarData
open IGF

namespace IG

theorem far_mirror {n N d j k : ℕ} {v w : Inv} (V : Admissible n N v j k)
    (W : Admissible n N w j k) (hd : 1 ≤ d) (hn : d < N) (hF : FreeLaw N)
    (h : StepTD N (N-d) (KmFin N (revI N v) (N+1-k)) (KmFin N (revI N w) (N+1-k))) :
    StepTD N d (KpFin N v k) (KpFin N w k) := by
  have hmem : ∀ u ∈ KmFin N (revI N v) (N+1-k), u ∈ allInvs N := by
    intro u hu
    rw [mem_KmFin_Kset, mem_Kset] at hu
    exact hu.1
  have hv : ∀ x ∈ (↑((KmFin N (revI N v) (N+1-k)) ∪
      (KmFin N (revI N v) (N+1-k)).image (theta N (N-d))) : Set Inv), x ∈ allInvs N := by
    intro x hx
    have hx' := Finset.mem_coe.mp hx
    rcases Finset.mem_union.mp hx' with h1 | h1
    · exact hmem _ h1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      exact theta_mem (hmem a ha) (by omega) (by omega)
  have res := stepTD_mirror N (N-d) (KmFin N (revI N v) (N+1-k))
    (KmFin N (revI N w) (N+1-k)) (revI N)
    (by
      intro u hu
      have hu' := hmem u hu
      exact theta_rev hu' (d := N-d) (by omega) (by omega))
    (by
      intro u hu
      exact revI_desc (hmem u hu) (d := N-d) (by omega) (by omega))
    (by
      intro u hu
      have hu' := hmem u hu
      have hr := revI_mem hu'
      have h1 := revI_desc hu' (d := N-d) (by omega) (by omega)
      have n1 : ev (revI N u) (N-(N-d)) ≠ ev (revI N u) (N-(N-d)+1) := fun h => by
        have := ev_inj hr (by omega) (by omega) (by omega) (by omega) h
        omega
      have n2 : ev u (N-d) ≠ ev u (N-d+1) := fun h => by
        have := ev_inj hu' (by omega) (by omega) (by omega) (by omega) h
        omega
      omega)
    (by
      intro x hx y hy hxy
      have ax := hv x hx
      have ay := hv y hy
      calc x = revI N (revI N x) := (revI_revI ax).symm
        _ = revI N (revI N y) := by rw [hxy]
        _ = y := revI_revI ay)
    h
  rw [show N-(N-d)=d by omega, rev_image V hF, rev_image W hF] at res
  exact res

end IG

#print axioms IG.far_mirror
