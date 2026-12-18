import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
import LeanProofs.InvolutionGrothendieck.IGGenerators

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_plus_free_local {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d ∨ k = d) (hdn : j ≠ d + 1 ∧ k ≠ d + 1) :
    ∀ l, FreeOut N v k l →
      d + 1 < l ∧ d + 1 ≠ k ∧ d + 1 ≠ ev v k ∧ d + 1 ≠ ev v l := by
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA
  have hmk := Adm_mark_inv hA'
  obtain ⟨hj', hk'⟩ := hdn
  intro l hl
  obtain ⟨⟨h1, h2, h3, h4⟩, hlN⟩ := hl
  by_cases hkd : k = d
  · have e1 : ev v k = ev v d := by rw [hkd]
    have hl1 : l ≠ d + 1 := by
      intro h
      rw [h] at h3
      omega
    have hl2 : d + 1 < l := by omega
    refine ⟨hl2, by omega, by omega, ?_⟩
    intro h
    have hi := gen_ev_invol hv (i := l) (by omega) hlN
    rw [← h] at hi
    omega
  · have hj : j = d := hmark.resolve_right hkd
    have e2 : ev v j = ev v d := by rw [hj]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro h
    have hi := gen_ev_invol hv (i := l) (by omega) hlN
    rw [← h] at hi
    omega

theorem tau_ev_e {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d ∨ k = d) (hdn : j ≠ d + 1 ∧ k ≠ d + 1) (l : ℕ)
    (hl : FreeOut N v k l) :
    ev (tau v k l) (d + 1) = ev v (d + 1) := by
  obtain ⟨a, b, c, e⟩ := adj_plus_free_local hA hdesc hne hmark hdn l hl
  exact tau_ev_off hA.2.1 (by omega) (by omega) (by omega) (by omega) c e

theorem tau_plus_ne_susL {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hmark : j = d ∨ k = d) (hdn : j ≠ d + 1 ∧ k ≠ d + 1) (l : ℕ)
    (hl : FreeOut N v k l) (hg : tau v k l ∈ allInvs N)
    (hdt : ev (tau v k l) (d + 1) < ev (tau v k l) d) :
    tau v k l ≠ susL N d (tau v k l) := by
  have he := tau_ev_e hA hd1 hd2 hdesc hne hmark hdn l hl
  refine ne_susL_of_cases hg hd1 hd2 ?_ ?_
  · intro h
    have i1 := gen_ev_invol hg (i := d) hd1 (by omega)
    rw [h] at i1
    rw [he] at i1
    have i2 := gen_ev_invol hA.2.1 (i := d + 1) (by omega) (by omega)
    rw [i1] at i2
    exact hne i2
  · intro h
    omega

#print axioms adj_plus_free_local
#print axioms tau_ev_e
#print axioms tau_plus_ne_susL

end IG
