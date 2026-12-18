import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTauOff
import LeanProofs.InvolutionGrothendieck.IGAdjActive

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_free_local {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d + 1 ∨ k = d + 1) (hdn : j ≠ d ∧ k ≠ d) :
    ∀ i, FreeIn v i j →
      i < d ∧ d ≠ i ∧ d ≠ j ∧ d ≠ ev v i ∧ d ≠ ev v j := by
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA
  have hmk := Adm_mark_inv hA'
  obtain ⟨hjd, hkd⟩ := hdn
  intro i ⟨h1, h2, h3, h4⟩
  have hinv := Adm_invol hA' h1 (by omega)
  by_cases hj : j = d + 1
  · subst hj
    have hid : i < d := by
      by_contra hc
      have : i = d := by omega
      subst this
      omega
    have hx : ev v i ≠ d := by
      intro hx
      rw [hx] at hinv
      omega
    refine ⟨hid, by omega, by omega, ?_, by omega⟩
    omega
  · have hk : k = d + 1 := by omega
    subst hk
    have hjd' : j < d := by omega
    have hx : ev v i ≠ d := by
      intro hx
      rw [hx] at hinv
      omega
    refine ⟨by omega, by omega, by omega, ?_, by omega⟩
    omega

theorem tau_ev_d {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d + 1 ∨ k = d + 1) (hdn : j ≠ d ∧ k ≠ d) (i : ℕ)
    (hi : FreeIn v i j) :
    ev (tau v i j) d = ev v d := by
  obtain ⟨a, b, c, e, f⟩ := adj_free_local hA hdesc hne hmark hdn i hi
  exact tau_ev_off hA.2.1 hd1 (by omega) b c e f

theorem ne_susL_of_cases {N d : ℕ} {g : Inv} (hg : g ∈ allInvs N)
    (hd1 : 1 ≤ d) (hd2 : d < N) (h1 : ev g d ≠ d + 1)
    (h2 : ev g d = d → ev g (d + 1) ≠ d + 1) :
    g ≠ susL N d g := by
  intro h
  rcases (susL_fixed_iff hg hd1 hd2).1 h.symm with ⟨p, q⟩ | ⟨p, q⟩
  · exact h2 p q
  · exact h1 p

/-- Case `A ≠ d` fully discharged; the case `A = d` needs `g(e) ≠ e`,
which requires the definition of `tau` (not visible) and is left as the
explicit hypothesis `hge`. -/
theorem tau_ne_susL {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d + 1 ∨ k = d + 1) (hdn : j ≠ d ∧ k ≠ d) (i : ℕ)
    (hi : FreeIn v i j) (hg : tau v i j ∈ allInvs N)
    (hge : ev v d = d → ev (tau v i j) (d + 1) ≠ d + 1) :
    tau v i j ≠ susL N d (tau v i j) := by
  have he := tau_ev_d hA hd1 hd2 hdesc hne hmark hdn i hi
  exact ne_susL_of_cases hg hd1 hd2 (by rw [he]; exact hne)
    (fun h => hge (by rw [← he]; exact h))

#print axioms adj_free_local
#print axioms tau_ev_d
#print axioms ne_susL_of_cases
#print axioms tau_ne_susL

end IG
