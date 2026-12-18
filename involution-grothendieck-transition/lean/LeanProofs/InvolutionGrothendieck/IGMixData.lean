import LeanProofs.InvolutionGrothendieck.IGFarTransfer
namespace IG
open IGF

structure MixData (N d j : ℕ) (v w : Inv) : Prop where
  D : FarData N d j j v w
  hj : j = d+2
  fix : ev v d = d

theorem fixed_loc {N j : ℕ} {v x : Inv} (hA : ClosedMark N N v j j) (hF : FreeLaw N)
    (hx : x ∈ Kset N v (phiMinus N v j)) :
    ∀ a, 1 ≤ a → a ≤ N → a ≠ j → ev x a ≠ ev v a → FreeRise v j a := by
  have hA0 := hA
  obtain ⟨hnN, hv, hfa, h1j, hjk, hkn, hfix⟩ := hA0
  have hjN : j ≤ N := by omega

  obtain ⟨hxA, hdom, hres⟩ := mem_Kset.1 hx
  have heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → crk x p q = crk v p q := by
    intro p q hp hq hnd
    apply hres p q hp hq
    intro hmem
    obtain ⟨g, hg, hne⟩ := (mem_Rset_iff hp hq).1 hmem
    obtain ⟨i, hfi, rfl⟩ := (mem_phiMinus_free_closed hF hA g).1 hg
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
  exact hloc

end IG
