import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFreeTop
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem sv_fix_aux {d a : ℕ} (ha : a ≠ d) (hb : a ≠ d + 1) : sv d a = a := by
  unfold sv; rw [if_neg ha, if_neg hb]

theorem sv_lt_fix {d x a : ℕ} (ha : a ≠ d) (hb : a ≠ d + 1) :
    sv d x < a ↔ x < a := by
  unfold sv
  split_ifs <;> constructor <;> intro h <;> omega

theorem sv_gt_fix {d x a : ℕ} (ha : a ≠ d) (hb : a ≠ d + 1) :
    a < sv d x ↔ a < x := by
  unfold sv
  split_ifs <;> constructor <;> intro h <;> omega

theorem freeIn_far {n N d : ℕ} {v : Inv} {j k : ℕ}
    (hA : Admissible n N v j k) (hd1 : 1 ≤ d) (hdN : d < N)
    (hdesc : ev v (d + 1) < ev v d) (hne : ev v d ≠ d + 1)
    (hj1 : j ≠ d) (hj2 : j ≠ d + 1) (hk1 : k ≠ d) (hk2 : k ≠ d + 1)
    (i : ℕ) (hi1 : i ≠ d) (hi2 : i ≠ d + 1)
    (hv1 : ev v i ≠ d) (hv2 : ev v i ≠ d + 1) :
    FreeIn v i j ↔ FreeIn (theta N d v) i j := by
  obtain ⟨hn, hy, hf, hj, hjk, hkn, hev⟩ := hA
  have hns : susL N d v ≠ v := by
    intro h
    rcases (susL_fixed_iff hy hd1 hdN).1 h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
  have hw : theta N d v = susL N d v := by unfold theta; rw [if_neg hns]
  rw [hw]
  by_cases hij : 1 ≤ i ∧ i < j
  swap
  · unfold FreeIn
    constructor <;> rintro ⟨h1, h2, -⟩ <;> exact absurd ⟨h1, h2⟩ hij
  obtain ⟨hi0, hij'⟩ := hij
  have E : ∀ a, 1 ≤ a → a ≤ N → ev (susL N d v) a = sv d (ev v (sv d a)) :=
    fun a h1 h2 => ev_susL h1 h2
  have hvj1 : ev v j ≠ d := by rw [hev]; exact hk1
  have hvj2 : ev v j ≠ d + 1 := by rw [hev]; exact hk2
  have ewi : ev (susL N d v) i = ev v i := by
    rw [E i hi0 (by omega), sv_fix_aux hi1 hi2, sv_fix_aux hv1 hv2]
  have ewj : ev (susL N d v) j = ev v j := by
    rw [E j hj (by omega), sv_fix_aux hj1 hj2, sv_fix_aux hvj1 hvj2]
  unfold FreeIn
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [ewi, ewj]; exact h3
    · rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have e1 := E s (by omega) (by omega)
      rw [ewi, e1] at hs3
      rw [e1, ewj] at hs4
      apply h4
      exact ⟨sv d s, (sv_gt_fix hi1 hi2).2 hs1, (sv_lt_fix hj1 hj2).2 hs2,
        (sv_gt_fix hv1 hv2).1 hs3, (sv_lt_fix hvj1 hvj2).1 hs4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [ewi, ewj] at h3; exact h3
    · rintro ⟨s, hs1, hs2, hs3, hs4⟩
      obtain ⟨hb1, hb2⟩ := sv_range hd1 hdN (show 1 ≤ s by omega) (show s ≤ N by omega)
      have e1 := E (sv d s) hb1 hb2
      rw [sv_invol] at e1
      apply h4
      refine ⟨sv d s, (sv_gt_fix hi1 hi2).2 hs1, (sv_lt_fix hj1 hj2).2 hs2, ?_, ?_⟩
      · rw [ewi, e1]; exact (sv_gt_fix hv1 hv2).2 hs3
      · rw [e1, ewj]; exact (sv_lt_fix hvj1 hvj2).2 hs4

#print axioms freeIn_far

end IG
