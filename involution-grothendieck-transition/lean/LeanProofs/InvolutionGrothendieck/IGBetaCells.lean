import LeanProofs.InvolutionGrothendieck.IGFaceCells
import LeanProofs.InvolutionGrothendieck.IGBetaLocal
import LeanProofs.InvolutionGrothendieck.IGAdjCutRight

open IGF
namespace IG

theorem beta_cells {n N d j k p : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hvd : ev v (d+1) < ev v d) (hp : d ≤ p) (hpe : p ≤ d+1) :
    (p, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j) := by
  have hv := hA.2.1
  have hb := ev_range hv (by omega : 1 ≤ d+1) (by omega : d+1 ≤ N)
  intro hu
  obtain ⟨g, hg, hne⟩ := (mem_Rset_iff (by omega) (by omega)).1 hu
  obtain ⟨i, hi, rfl⟩ := (mem_phiMinus_free hF hA g).1 hg
  have hvk := adm_ev_k hA
  obtain ⟨hnN, _, _, hj1, hjk, hkn, hvj⟩ := hA
  obtain ⟨hi1, hij, hlt, hfree⟩ := hi
  rw [hvj] at hlt
  have ht := tau_mem hv hi1 hij (by omega)
  apply hne
  by_cases hkd : k = d
  · refine crk_desc_eq (d := d-1) ht hv ?_ (by omega) (N-p) p (by omega) (by omega)
    intro a ha haN
    exact tau_ev_off hv (by omega) haN (by omega) (by omega) (by omega) (by omega)
  · have hjd : j = d := hm.resolve_right hkd
    rw [hjd] at hij hvj hfree hvk ht ⊢
    have htk := mark_value hv hi1 hij (by omega : d < k) (by omega) hvj hlt
    have hti := ev_invol ht (a := k) (by omega) (by omega)
    rw [htk] at hti
    refine face_cells hv ht hi1 hij (by omega) (by omega) hb.1 (by omega) hlt hp hpe
      rfl hvj hvk (ev_invol hv hi1 (by omega)) hti htk ?_ ?_ ?_
    · intro hc
      exact arc_six_general hv hi1 hij hc hlt (by omega) rfl hvj
    · intro a ha hN h1 h2 h3 h4
      exact tau_ev_off hv ha hN h1 h2 h3 (by omega)
    · intro hib hbd
      have hbv := ev_invol hv (a := d+1) (by omega) (by omega)
      by_contra hc
      apply hfree
      refine ⟨ev v (d+1), hib, ?_, ?_, ?_⟩
      · by_contra h
        have e : ev v (d+1) = d := by omega
        rw [e, hvj] at hbv
        omega
      · have hne : ev v i ≠ d+1 := by
          intro eq
          have h := ev_invol hv hi1 (by omega)
          rw [eq] at h
          omega
        omega
      · omega

#print axioms beta_cells

theorem adjBeta_of_profiles {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d + 1) < ev v d)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hprof : RowProfile N d (theta N d v) (phiMinus N (theta N d v) (sv d j)))
    (hgap : GapProfile N d v (HDesc N d v j))
    (ht : ThresholdFace N v (phiMinus N v j) d (ev v (d+1))) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  exact adjBeta_local hA hd hn hm he hF hW hvd hR hprof hgap
    (beta_cells hA hd hn hm he hF hvd le_rfl (by omega))
    (beta_cells hA hd hn hm he hF hvd (by omega) le_rfl) ht

#print axioms adjBeta_of_profiles
end IG
