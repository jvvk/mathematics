import LeanProofs.InvolutionGrothendieck.IGPadTau
open IGF
namespace IG

theorem minus_match {n N j k : ℕ} {x y : Inv} (hx : Admissible n (n+1) x j k)
    (hy : Admissible n N y j k) (he : Agrees (n+1) x y) (hf : FreeLaw (n+1))
    (hg : FreeLaw N) :
    GenMatch (n+1) N (phiMinus (n+1) x j) (phiMinus N y j) := by
  obtain ⟨hxN, hxM, hxT, hxj1, hxjk, hxkn, hxk⟩ := hx
  obtain ⟨hyN, hyM, hyT, hyj1, hyjk, hykn, hyk⟩ := hy
  have hBN : n + 1 ≤ N := hyN
  have hjB : j ≤ n + 1 := by omega
  have hjN : j ≤ N := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro g hgm
    rw [mem_phiMinus_free hf ⟨hxN, hxM, hxT, hxj1, hxjk, hxkn, hxk⟩] at hgm
    obtain ⟨i, hfi, rfl⟩ := hgm
    have hfy : FreeIn y i j := (free_agrees he hfi.1 hfi.2.1 hjB).1 hfi
    refine ⟨tau y i j, ?_, ?_⟩
    · rw [mem_phiMinus_free hg ⟨hyN, hyM, hyT, hyj1, hyjk, hykn, hyk⟩]
      exact ⟨i, hfy, rfl⟩
    · exact tau_agrees hxM hyM hBN he hfi.1 hfi.2.1 hjB
  · intro h hh
    rw [mem_phiMinus_free hg ⟨hyN, hyM, hyT, hyj1, hyjk, hykn, hyk⟩] at hh
    obtain ⟨i, hfi, rfl⟩ := hh
    have hfx : FreeIn x i j := (free_agrees he hfi.1 hfi.2.1 hjB).2 hfi
    refine ⟨tau x i j, ?_, ?_⟩
    · rw [mem_phiMinus_free hf ⟨hxN, hxM, hxT, hxj1, hxjk, hxkn, hxk⟩]
      exact ⟨i, hfx, rfl⟩
    · exact tau_agrees hxM hyM hBN he hfi.1 hfi.2.1 hjB
  · intro h hh
    rw [mem_phiMinus_free hg ⟨hyN, hyM, hyT, hyj1, hyjk, hykn, hyk⟩] at hh
    obtain ⟨i, hfi, rfl⟩ := hh
    refine ⟨tau_mem hyM hfi.1 hfi.2.1 hjN, ?_⟩
    intro a ha1 ha2
    have hlt : ev y i < ev y j := hfi.2.2.1
    have hij := hfi.2.1
    have := hyT a (by omega) ha2
    rw [tau_ev_off hyM (by omega) ha2 (by omega) (by omega) (by omega) (by omega)]
    exact this

#print axioms minus_match

end IG
