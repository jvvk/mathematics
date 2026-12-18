import LeanProofs.InvolutionGrothendieck.IGCornerBound

open IGF

namespace IG

theorem corner_exact {N d : ℕ} {u w : Inv} {G : List Inv}
    (hu : u ∈ Kset N w G) (hd1 : 1 ≤ d) (hdN : d < N)
    (hasc : ev u d < ev u (d + 1))
    (hnR : (d, d) ∉ Rset N w G)
    (C1 : ev w d ≤ d → d < ev w (d + 1) → (d, d) ∈ Rset N w G)
    (C2 : (d, d) ∉ Rset N w G → ev w (d + 1) ≤ d → (d + 1, d) ∉ Rset N w G)
    (C3 : (d, d) ∉ Rset N w G → d < ev w d → (d - 1, d) ∉ Rset N w G) :
    crk (theta N d u) d d = crk w d d := by
  obtain ⟨huN, hge, hagree⟩ := mem_Kset.mp hu
  have e := hagree d d (by omega) (by omega) hnR
  by_cases h : crk (theta N d u) d d ≤ crk u d d
  · have := crk_theta_ge_asc huN hd1 hdN hasc (p := d) (q := d) (by omega) (by omega)
    omega
  · push Not at h
    have hb := theta_corner_bounds huN hd1 hdN
    have h1 := hb.1 hasc
    have h2 := corner_psi huN hd1 hdN
    have key : ev u d ≤ d ∧ d < ev u (d + 1) := by
      have noRight : ev u d ≠ d + 1 := by
        intro hh
        have hi := ev_invol huN (a := d) hd1 (by omega)
        rw [hh] at hi
        omega
      have noLeft : ev u (d+1) ≠ d := by
        intro hh
        have hi := ev_invol huN (a := d+1) (by omega) (by omega)
        rw [hh] at hi
        omega
      unfold psi at h2
      unfold phi at h1
      split_ifs at h2 h1 <;> refine ⟨?_, ?_⟩ <;> omega
    obtain ⟨k1, k2⟩ := key
    exfalso
    by_cases c3 : d < ev w d
    · have hR := C3 hnR c3
      have a := hagree (d - 1) d (by omega) (by omega) hR
      have s1 := crk_succ w (d - 1) d
      have s2 := crk_succ u (d - 1) d
      rw [show d - 1 + 1 = d by omega] at s1 s2
      rw [if_pos c3] at s1
      rw [if_neg (by omega)] at s2
      omega
    · by_cases c2 : ev w (d + 1) ≤ d
      · have hR := C2 hnR c2
        have a := hagree (d + 1) d (by omega) (by omega) hR
        have s1 := crk_succ w d d
        have s2 := crk_succ u d d
        rw [if_neg (by omega)] at s1
        rw [if_pos k2] at s2
        omega
      · exact hnR (C1 (by omega) (by omega))

end IG

#print axioms IG.corner_exact
