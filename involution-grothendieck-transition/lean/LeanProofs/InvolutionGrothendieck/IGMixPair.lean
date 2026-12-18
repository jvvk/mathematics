import LeanProofs.InvolutionGrothendieck.IGMixFree

open IGF

namespace IG

theorem mix_pair {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) (hF : FreeLaw N)
    {x : Inv} (hx : x ∈ Kset N v (phiMinus N v j)) (hle : ev x j ≤ ev v (d+1)) :
    (ev x d = d ∧ ev x (d+1) = d+1) ∨ (ev x d = d+1 ∧ ev x (d+1) = d) := by
  have hA := M.D.V
  have hx' : x ∈ allInvs N := (mem_Kset.mp hx).1
  have hj := M.hj
  have hfix := M.fix
  have hdesc := M.D.desc
  have hd1 := M.D.hd
  obtain ⟨_, hv, _, h1j, _, hjN, hvj⟩ := hA
  have hA2 := M.D.V
  have hloc : ∀ r, 1 ≤ r → r ≤ N → r ≠ j → r ≠ ev v (d+1) → r ≠ d → r ≠ d+1 →
      ev x r = ev v r := by
    intro r hr1 hrN hrj hra hrd hrd1
    by_contra h
    have := mix_free M (fixed_loc hA2 hF hx r hr1 hrN hrj h)
    omega
  have ht : ev x j = ev v (d+1) := by
    by_contra hne
    have h1 := ev_range hx' h1j hjN
    have hl := hloc (ev x j) h1.1 h1.2 (by omega) hne (by omega) (by omega)
    have i1 := ev_invol hx' h1j hjN
    rw [hl] at i1
    have i3 := ev_invol hv h1.1 h1.2
    rw [i1, hvj] at i3
    omega
  have xa : ev x (ev v (d+1)) = j := by
    have := ev_invol hx' h1j hjN
    rw [ht] at this
    exact this
  have hdN : d ≤ N := by omega
  have hd1N : d+1 ≤ N := by omega
  have hA' : ev x d = d ∨ ev x d = d+1 := by
    by_contra hc
    have hinv := ev_invol hx' hd1 hdN
    have hr := ev_range hx' hd1 hdN
    have hrj : ev x d ≠ j := by
      intro e
      rw [e, ht] at hinv
      omega
    have hra : ev x d ≠ ev v (d+1) := by
      intro e
      rw [e, xa] at hinv
      omega
    have hl := hloc (ev x d) hr.1 hr.2 hrj hra (by omega) (by omega)
    rw [hinv] at hl
    have := ev_invol hv hr.1 hr.2
    rw [← hl, hfix] at this
    omega
  have hB' : ev x (d+1) = d ∨ ev x (d+1) = d+1 := by
    by_contra hc
    have hinv := ev_invol hx' (by omega : 1 ≤ d+1) hd1N
    have hr := ev_range hx' (by omega : 1 ≤ d+1) hd1N
    have hrj : ev x (d+1) ≠ j := by
      intro e
      rw [e, ht] at hinv
      omega
    have hra : ev x (d+1) ≠ ev v (d+1) := by
      intro e
      rw [e, xa] at hinv
      omega
    have hl := hloc (ev x (d+1)) hr.1 hr.2 hrj hra (by omega) (by omega)
    rw [hinv] at hl
    have := ev_invol hv hr.1 hr.2
    rw [← hl] at this
    omega
  have i1 := ev_invol hx' hd1 hdN
  have i2 := ev_invol hx' (by omega : 1 ≤ d+1) hd1N
  rcases hA' with h | h <;> rcases hB' with g | g <;>
    rw [h] at i1 <;> rw [g] at i2 <;> omega

#print axioms mix_pair

end IG
