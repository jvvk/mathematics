import LeanProofs.InvolutionGrothendieck.IGCandidate

open IGF

namespace IG

theorem regular_witness {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w)
    (hr : Regular v d j k) (hF : FreeLaw N) :
    Witness N d (ev v d) v (phiMinus N v j) := by
  intro h hh p hp1 hp2
  rw [mem_phiMinus_free_closed hF D.V] at hh
  obtain ⟨i, hi, rfl⟩ := hh
  have hfr : FreeRise v j i := (freeIn_iff_freeRise v i j).1 hi
  have hc : Candidate v d j k i := ((cand_rise (d := d) D.V).1 hfr).1
  obtain ⟨_, hv, _, _, hjk, hkN, hvj⟩ := D.V
  have hdN := D.hn
  have hd1 := D.hd
  by_contra hne
  have hs := (all_support hv hjk hkN hvj hfr p (ev v d - 1) (by omega)).1 hne
  rcases hr with h | h | ⟨h1, h2, h3⟩
  · rcases hs with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;> omega
  · rcases hs with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;> omega
  · rcases hs with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
    · exact hc.2.2.2 h1 h2 (by omega) (by omega)
    · exact hc.2.2.2 h1 h2 (by omega) (by omega)

#print axioms regular_witness

end IG
