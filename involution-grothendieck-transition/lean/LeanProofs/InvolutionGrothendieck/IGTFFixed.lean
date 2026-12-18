import LeanProofs.InvolutionGrothendieck.IGTFFixedRank
import LeanProofs.InvolutionGrothendieck.IGTFPrefix
import LeanProofs.InvolutionGrothendieck.IGTFChange
import LeanProofs.InvolutionGrothendieck.IGKequal
import LeanProofs.InvolutionGrothendieck.IGFaceStep

namespace IG
open IGF

theorem freeIn_iff_freeRise (y : Inv) (i j : ℕ) : FreeIn y i j ↔ FreeRise y j i := by
  unfold FreeIn FreeRise
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, c, fun s h1 h2 h3 => d ⟨s, h1, h2, h3.1, h3.2⟩⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, c, fun ⟨s, h1, h2, h3, h4⟩ => d s h1 h2 ⟨h3, h4⟩⟩

theorem tf_fixed {n N j t : ℕ} {v : Inv} (hA : Admissible n N v j j) (hF : FreeLaw N)
    (ht : t < j) : ThresholdFace N v (phiMinus N v j) j t := by
  have hA0 := hA
  obtain ⟨hnN, hv, hfa, h1j, hjk, hkn, hfix⟩ := hA0
  have hjN : j ≤ N := by omega
  intro x hx htx
  obtain ⟨hxA, hdom, hres⟩ := mem_Kset.1 hx
  have heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → crk x p q = crk v p q := by
    intro p q hp hq hnd
    apply hres p q hp hq
    intro hmem
    obtain ⟨g, hg, hne⟩ := (mem_Rset_iff hp hq).1 hmem
    obtain ⟨i, hfi, rfl⟩ := (mem_phiMinus_free hF hA g).1 hg
    have hfr := (freeIn_iff_freeRise v i j).1 hfi
    obtain ⟨hi1, hij, hlt, _⟩ := hfi
    rw [hfix] at hlt
    have hiN : i ≤ N := by omega
    have := (fixed_rank hv hi1 hij hjN hfix hlt).2 p q hp
    have h2 := this.1 hne
    rcases h2 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact hnd ⟨i, hfr, a1, a2, a3, by rw [hfix]; exact a4⟩
    · have hp2 := free_partner hv hjN hfix hfr
      refine hnd ⟨ev v i, hp2, a1, a2, ?_, by rw [hfix]; exact a4⟩
      rw [ev_invol hv hi1 hiN]; exact a3
  have hloc : ∀ a, 1 ≤ a → a ≤ N → a ≠ j → ev x a ≠ ev v a → FreeRise v j a := by
    intro a ha1 haN haj hne
    by_contra hnf
    exact hne (row_locality hv h1j hjN ha1 haN haj hnf heq)
  have htl := tf_low hv hxA hjN ht hfix htx hdom hloc
  refine mem_Kset.2 ⟨hxA, hdom, ?_⟩
  intro p q hp hq hnot
  by_contra hne
  have hlt : crk v p q < crk x p q := lt_of_le_of_ne (hdom p q hp hq) (fun h => hne h.symm)
  have hind : inD v j p q := by
    by_contra hnd
    exact hne (heq p q hp hq hnd)
  obtain ⟨a, _, _, hpj, _, hqj⟩ := hind
  rw [hfix] at hqj
  obtain ⟨i, hi1, hip, hvi, hxi⟩ := crk_change hlt
  have hiN : i ≤ N := by omega
  have hfr : FreeRise v j i :=
    hloc i hi1 hiN (by omega) (by omega)
  have hit : t < i := by
    by_contra h
    have := htl i hi1 (by omega)
    omega
  have hvt : t < ev v i := by
    by_contra h
    have hr := ev_range hv hi1 hiN
    have h1 := htl (ev v i) hr.1 (by omega)
    rw [ev_invol hv hi1 hiN] at h1
    have h2 := ev_invol hxA (a := ev v i) hr.1 hr.2
    rw [h1] at h2
    omega
  have hmemG : tau v i j ∈ phiMinus N v j :=
    (mem_phiMinus_free hF hA _).2 ⟨i, (freeIn_iff_freeRise v i j).2 hfr, rfl⟩
  have hlt2 : ev v i < j := by
    have := hfr.2.2.1
    rw [hfix] at this
    exact this
  have hfx := fixed_rank hv hi1 hfr.2.1 hjN hfix hlt2
  have hgt : t < ev (tau v i j) j := by
    rw [hfx.1]; exact lt_min hit hvt
  have hmem : tau v i j ∈ FilterAt (phiMinus N v j) j t := by
    unfold FilterAt
    exact List.mem_filter.2 ⟨hmemG, decide_eq_true hgt⟩
  have hdiff : crk (tau v i j) p q ≠ crk v p q :=
    (hfx.2 p q hp).2 (Or.inl ⟨hip, hpj, hvi, hqj⟩)
  exact hnot ((mem_Rset_iff hp hq).2 ⟨_, hmem, hdiff⟩)

#print axioms tf_fixed

end IG
