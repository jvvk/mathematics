import LeanProofs.InvolutionGrothendieck.IGMixFree

open IGF

namespace IG

theorem mix_filter {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) (hF : FreeLaw N)
    (hd : FreeRise v j d) (g : Inv) :
    g ∈ FilterAt (phiMinus N v j) j (ev v (d+1)) ↔ g = tau v d j := by
  have hV := M.D.V
  have hj := M.hj
  have hfix := M.fix
  have hjN : j ≤ N := hV.2.2.2.2.2.1
  have hevj : ev v j = j := hV.2.2.2.2.2.2
  have hv : v ∈ allInvs N := hV.2.1
  have key : ∀ i, FreeRise v j i → ev (tau v i j) j = min i (ev v i) := by
    intro i hi
    have h1 : 1 ≤ i := hi.1
    have h2 : i < j := hi.2.1
    have h3 : ev v i < ev v j := hi.2.2.1
    have h4 : ev v i < j := by omega
    exact (fixed_rank hv h1 h2 hjN hevj h4).1
  simp only [FilterAt, List.mem_filter, decide_eq_true_eq]
  rw [mem_phiMinus_free_closed hF hV]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hlt⟩
    have hr := (freeIn_iff_freeRise _ _ _).1 hi
    rw [key i hr] at hlt
    rcases mix_free M hr with h | h | h
    · rw [h]
    · exfalso
      subst h
      omega
    · exfalso
      omega
  · rintro rfl
    refine ⟨⟨d, (freeIn_iff_freeRise _ _ _).2 hd, rfl⟩, ?_⟩
    rw [key d hd]
    have := M.D.desc
    omega

end IG

#print axioms IG.mix_filter
