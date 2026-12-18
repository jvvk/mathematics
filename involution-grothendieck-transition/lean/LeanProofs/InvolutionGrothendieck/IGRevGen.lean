import LeanProofs.InvolutionGrothendieck.IGUnpadded
import LeanProofs.InvolutionGrothendieck.IGRevTau
import LeanProofs.InvolutionGrothendieck.IGRevFree

namespace IG
open IGF

theorem rev_mark {n N j k : ℕ} {v : Inv} (hA : Admissible n N v j k) :
    ClosedMark N N (revI N v) (N+1-k) (N+1-j) := by
  have h1 := hA.2.2.2.1
  have h2 := hA.2.2.2.2.1
  have h3 := hA.2.2.2.2.2.1
  have hn := hA.1
  refine ⟨by omega, revI_mem hA.2.1, ?_, by omega, by omega, by omega, ?_⟩
  · intro i hi hi2
    omega
  · rw [rev_val (by omega) (by omega), adm_ev_k hA]

theorem rev_gen {n N j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hF : FreeLaw N) (h : Inv) :
    h ∈ phiMinus N (revI N v) (N+1-k) ↔ ∃ g ∈ phiPlus N v k, revI N g = h := by
  have hv := hA.2.1
  have hj1 := hA.2.2.2.1
  have hjk := hA.2.2.2.2.1
  have hkn := hA.2.2.2.2.2.1
  have hnN := hA.1
  have hk1 : 1 ≤ k := by omega
  have hvk : ev v k ≤ k := by rw [adm_ev_k hA]; exact hjk
  rw [mem_phiMinus_free_closed hF (rev_mark hA) h]
  constructor
  · rintro ⟨i, hfi, ht⟩
    have h1 := hfi.1
    have h2 := hfi.2.1
    have hl : N+1-i ≤ N := by omega
    have hkl : k < N+1-i := by omega
    have e : N+1-(N+1-i) = i := by omega
    have hf : FreeIn (revI N v) (N+1-(N+1-i)) (N+1-k) := by rw [e]; exact hfi
    have hfv := (rev_free hv hk1 hkl hl).1 hf
    refine ⟨tau v k (N+1-i), (mem_phiPlus_free hF hA _).2 ⟨N+1-i, ⟨hfv, hl⟩, rfl⟩, ?_⟩
    have ht2 := rev_tau hv hk1 hkl hl hvk hfv.2.2.1
    rw [ht2, e]
    exact ht
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨l, ⟨hf, hl⟩, rfl⟩ := (mem_phiPlus_free hF hA g).1 hg
    have hkl : k < l := hf.2.1
    refine ⟨N+1-l, (rev_free hv hk1 hkl hl).2 hf, ?_⟩
    exact (rev_tau hv hk1 hkl hl hvk hf.2.2.1).symm

end IG

#print axioms IG.rev_gen
