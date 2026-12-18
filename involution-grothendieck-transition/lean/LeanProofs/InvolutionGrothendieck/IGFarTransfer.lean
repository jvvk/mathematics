import LeanProofs.InvolutionGrothendieck.IGFarData

namespace IG
open IGF

theorem far_transfer {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w) (hF : FreeLaw N)
    {H : List Inv} (W : Witness N d (ev v d) v H)
    (hH : ∀ g, g ∈ H ↔ ∃ i, 1 ≤ i ∧ i < j ∧ FreeRise w j (sv d i) ∧ tau v i j = g) :
    StepTD N d (Kset N v H).toFinset (KmFin N w j) := by
  have hd := D.hd
  have hn := D.hn
  have hv := D.V.2.1
  have hfar := D.far
  have hjk := D.V.2.2.2.2.1
  have hjN := le_trans hjk D.V.2.2.2.2.2.1
  have hvj := D.V.2.2.2.2.2.2
  have ha := ev_range hv hd hn.le
  have hcut : CutD d (ev v d) v := ⟨le_rfl,D.desc⟩
  have hg : ∀ g ∈ H, g ∈ allInvs N := by
    intro g h
    obtain ⟨i,hi,hij,_,rfl⟩ := (hH g).mp h
    exact tau_mem hv hi hij hjN
  have hc := desc_cutD_of_witness hd ha.1 hcut W
  have heq : ∀ i, 1 ≤ i → i < j → FreeRise w j (sv d i) →
      theta N d (tau v i j) = tau w (sv d i) j := by
    intro i hi hij hr
    have h := (hH _).mpr ⟨i,hi,hij,hr,rfl⟩
    have hne := D.ne
    have hf : d ∉ [i,j,ev v i,ev v j] ∨ d+1 ∉ [i,j,ev v i,ev v j] := by
      have hb : ev v (d+1) ≠ d := by
        intro he
        have := ev_invol hv (a:=d+1) (by omega) hn
        rw [he] at this
        contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      by_cases h1 : i = d
      · rw [h1]; omega
      by_cases h2 : i = d+1
      · rw [h2]; omega
      omega
    have e : susL N d v = w := (theta_eq_susL_of_cutD hv hd hn D.ne hcut).symm.trans D.th
    rw [theta_eq_susL_of_cutD (hg _ h) hd hn D.ne (hc _ h),tau_relabel hv hd hn hi hij hjN hf,
        e,sv_fix_aux (by omega : j ≠ d) (by omega)]
  have hmap : ∀ g, g ∈ H.map (theta N d) ↔ g ∈ phiMinus N w j := by
    intro g
    rw [List.mem_map,mem_phiMinus_free_closed hF D.W]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨i,hi,hij,hr,rfl⟩ := (hH _).mp hu
      exact ⟨_,(freeIn_iff_freeRise _ _ _).mpr hr,(heq i hi hij hr).symm⟩
    · rintro ⟨i,hfi,rfl⟩
      have hi := hfi.1
      have hij := hfi.2.1
      have hs := (sv_range hd hn hi (hij.le.trans hjN)).1
      have ht : sv d i < j := (sv_lt_fix (by omega) (by omega)).mpr hij
      have hr : FreeRise w j (sv d (sv d i)) := by
        rw [sv_invol]; exact (freeIn_iff_freeRise _ _ _).mp hfi
      exact ⟨_,(hH _).mpr ⟨_,hs,ht,hr,rfl⟩,by rw [heq _ hs ht hr,sv_invol]⟩
  have h := selector_TD W hv hg hd hn ha.1 ha.2 D.ne hcut
  rw [D.th,Kset_congr hmap] at h
  exact h

#print axioms far_transfer
end IG
