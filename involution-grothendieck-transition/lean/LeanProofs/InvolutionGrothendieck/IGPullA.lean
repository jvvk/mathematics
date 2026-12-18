import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPull
import LeanProofs.InvolutionGrothendieck.IGSelectRows
import LeanProofs.InvolutionGrothendieck.IGSelectCorner

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem pullA_row {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1)
    {q : ℕ} (hqd : q ≠ d) :
    ∃ r, r ≤ N ∧ ∀ u v, u ∈ allInvs N → v ∈ allInvs N → CutA d t u → CutA d t v →
      (crk (theta N d u) d q ≤ crk (theta N d v) d q ↔ crk u r q ≤ crk v r q) := by
  by_cases hq : q < t
  · refine ⟨d - 1, by omega, ?_⟩
    intro u v hu hv bu bv
    have a := (selector_cutA hu hd1 hd2 ht bu hqd).1 hq
    have b := (selector_cutA hv hd1 hd2 ht bv hqd).1 hq
    omega
  · refine ⟨d + 1, by omega, ?_⟩
    intro u v hu hv bu bv
    have a := (selector_cutA hu hd1 hd2 ht bu hqd).2 (by omega)
    have b := (selector_cutA hv hd1 hd2 ht bv hqd).2 (by omega)
    omega

theorem pullA_corner {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1) :
    ∃ r, r ≤ N ∧ ∀ u v, u ∈ allInvs N → v ∈ allInvs N → CutA d t u → CutA d t v →
      (crk (theta N d u) d d ≤ crk (theta N d v) d d ↔ crk u r r ≤ crk v r r) := by
  by_cases h : d + 1 < t
  · refine ⟨d - 1, by omega, ?_⟩
    intro u v hu hv bu bv
    obtain ⟨a1, a2⟩ := bu
    obtain ⟨b1, b2⟩ := bv
    have a := (corner_asc hu hd1 hd2 ht a1 a2).1 h
    have b := (corner_asc hv hd1 hd2 ht b1 b2).1 h
    omega
  · refine ⟨d + 1, by omega, ?_⟩
    intro u v hu hv bu bv
    obtain ⟨a1, a2⟩ := bu
    obtain ⟨b1, b2⟩ := bv
    have a := (corner_asc hu hd1 hd2 ht a1 a2).2 (by omega)
    have b := (corner_asc hv hd1 hd2 ht b1 b2).2 (by omega)
    omega

theorem pullA {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1) :
    Pull N d (CutA d t) := by
  intro p q hp hq
  by_cases hpd : p = d
  · by_cases hqd : q = d
    · rw [hpd, hqd]
      obtain ⟨r, hr, H⟩ := pullA_corner (t := t) hd1 hd2 ht
      exact ⟨r, r, hr, hr, fun u v hu hv bu bv => H u v hu hv bu bv⟩
    · rw [hpd]
      obtain ⟨r, hr, H⟩ := pullA_row (t := t) hd1 hd2 ht hqd
      exact ⟨r, q, hr, hq, fun u v hu hv bu bv => H u v hu hv bu bv⟩
  · by_cases hqd : q = d
    · rw [hqd]
      obtain ⟨r, hr, H⟩ := pullA_row (t := t) hd1 hd2 ht hpd
      refine ⟨r, p, hr, hp, ?_⟩
      intro u v hu hv bu bv
      have s1 := crk_symm (theta_mem hu hd1 hd2) p hp d (by omega)
      have s2 := crk_symm (theta_mem hv hd1 hd2) p hp d (by omega)
      rw [← H u v hu hv bu bv]
      omega
    · refine ⟨p, q, hp, hq, ?_⟩
      intro u v hu hv bu bv
      rw [crk_theta_off hu hd1 hd2 hp hq hpd hqd,
        crk_theta_off hv hd1 hd2 hp hq hpd hqd]

#print axioms pullA_row
#print axioms pullA_corner
#print axioms pullA

end IG
