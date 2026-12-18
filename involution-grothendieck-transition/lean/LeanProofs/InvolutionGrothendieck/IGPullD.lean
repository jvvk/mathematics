import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPull
import LeanProofs.InvolutionGrothendieck.IGSelectRows
import LeanProofs.InvolutionGrothendieck.IGSelectCorner

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem pullD_row {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1)
    {q : ℕ} (hq : q ≤ N) (hqd : q ≠ d) :
    ∃ r s, r ≤ N ∧ s ≤ N ∧
      ∀ u v, u ∈ allInvs N → v ∈ allInvs N → CutD d t u → CutD d t v →
        (crk (theta N d u) d q ≤ crk (theta N d v) d q ↔ crk u r s ≤ crk v r s) := by
  by_cases hQ : q < t
  · refine ⟨d + 1, q, by omega, hq, ?_⟩
    intro u v hu hv bu bv
    have a := (selector_cutD hu hd1 hd2 ht bu hqd).1 hQ
    have b := (selector_cutD hv hd1 hd2 ht bv hqd).1 hQ
    omega
  · have hQ' : t ≤ q := Nat.le_of_not_lt hQ
    refine ⟨d - 1, q, by omega, hq, ?_⟩
    intro u v hu hv bu bv
    have a := (selector_cutD hu hd1 hd2 ht bu hqd).2 hQ'
    have b := (selector_cutD hv hd1 hd2 ht bv hqd).2 hQ'
    omega

theorem pullD {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1) :
    Pull N d (CutD d t) := by
  intro p q hp hq
  by_cases hpd : p = d
  · by_cases hqd : q = d
    · rw [hpd, hqd]
      by_cases h : d + 1 < t
      · refine ⟨d + 1, d + 1, by omega, by omega, ?_⟩
        intro u v hu hv bu bv
        have bu' := bu
        have bv' := bv
        unfold CutD at bu' bv'
        have a := (corner_desc hu hd1 hd2 ht bu'.2 bu'.1).1 h
        have b := (corner_desc hv hd1 hd2 ht bv'.2 bv'.1).1 h
        omega
      · have h' : t ≤ d := by omega
        refine ⟨d - 1, d - 1, by omega, by omega, ?_⟩
        intro u v hu hv bu bv
        have bu' := bu
        have bv' := bv
        unfold CutD at bu' bv'
        have a := (corner_desc hu hd1 hd2 ht bu'.2 bu'.1).2 h'
        have b := (corner_desc hv hd1 hd2 ht bv'.2 bv'.1).2 h'
        omega
    · rw [hpd]
      exact pullD_row hd1 hd2 ht hq hqd
  · by_cases hqd : q = d
    · rw [hqd]
      obtain ⟨r, s, hr, hs, H⟩ := pullD_row (t := t) hd1 hd2 ht hp hpd
      refine ⟨r, s, hr, hs, ?_⟩
      intro u v hu hv bu bv
      have e1 := crk_symm (theta_mem hu hd1 hd2) p hp d (by omega)
      have e2 := crk_symm (theta_mem hv hd1 hd2) p hp d (by omega)
      rw [← H u v hu hv bu bv]
      omega
    · refine ⟨p, q, hp, hq, ?_⟩
      intro u v hu hv bu bv
      rw [crk_theta_off hu hd1 hd2 hp hq hpd hqd,
        crk_theta_off hv hd1 hd2 hp hq hpd hqd]

#print axioms pullD_row
#print axioms pullD

end IG
