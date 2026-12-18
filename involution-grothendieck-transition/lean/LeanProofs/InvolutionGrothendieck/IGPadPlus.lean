import LeanProofs.InvolutionGrothendieck.IGPadTau

open IGF

namespace IG

theorem plus_match {n N j k : ℕ} {x y : Inv} (hx : Admissible n (n+1) x j k)
    (hy : Admissible n N y j k) (he : Agrees (n+1) x y) (hf : FreeLaw (n+1))
    (hg : FreeLaw N) :
    GenMatch (n+1) N (phiPlus (n+1) x k) (phiPlus N y k) := by
  have hx' := hx
  obtain ⟨hn, hxm, hxf, hj1, hjk, hkn, hxj⟩ := hx'
  have hy' := hy
  obtain ⟨hnN, hym, hyf, -, -, -, -⟩ := hy'
  have hk : 1 ≤ k := by omega
  have hl : ∀ l, FreeOut N y k l → l ≤ n+1 := by
    intro l hfo
    obtain ⟨⟨h1, h2, h3, h4⟩, hlN⟩ := hfo
    by_contra hc
    push_neg at hc
    have e1 := hyf l (by omega) hlN
    have e2 := hyf (n+1) (by omega) (by omega)
    have e3 := adm_ev_k hy
    exact h4 ⟨n+1, by omega, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g hgm
    rw [mem_phiPlus_free hf hx] at hgm
    obtain ⟨l, ⟨hfl, hlN⟩, rfl⟩ := hgm
    have hkl : k < l := hfl.2.1
    have hfy : FreeIn y k l := (free_agrees he hk hkl hlN).1 hfl
    refine ⟨tau y k l, ?_, ?_⟩
    · rw [mem_phiPlus_free hg hy]
      exact ⟨l, ⟨hfy, by omega⟩, rfl⟩
    · exact tau_agrees hxm hym (by omega) he hk hkl hlN
  · intro h hh
    rw [mem_phiPlus_free hg hy] at hh
    obtain ⟨l, hfo, rfl⟩ := hh
    have hlB := hl l hfo
    have hkl : k < l := hfo.1.2.1
    have hfx : FreeIn x k l := (free_agrees he hk hkl hlB).2 hfo.1
    refine ⟨tau x k l, ?_, ?_⟩
    · rw [mem_phiPlus_free hf hx]
      exact ⟨l, ⟨hfx, hlB⟩, rfl⟩
    · exact tau_agrees hxm hym (by omega) he hk hkl hlB
  · intro h hh
    rw [mem_phiPlus_free hg hy] at hh
    obtain ⟨l, hfo, rfl⟩ := hh
    have hlB := hl l hfo
    have hkl : k < l := hfo.1.2.1
    refine ⟨tau_mem hym hk hkl hfo.2, ?_⟩
    intro a ha1 ha2
    have hek := adm_ev_k hy
    have hl1 : 1 ≤ l := by omega
    have hr := ev_range hxm hl1 hlB
    have hxe := he l hl1 hlB
    have hevl : ev y l ≤ n+1 := by omega
    rw [tau_ev_off hym (by omega) ha2 (by omega) (by omega) (by omega) (by omega)]
    exact hyf a (by omega) ha2

#print axioms plus_match

end IG
