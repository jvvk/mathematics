import LeanProofs.InvolutionGrothendieck.IGMono

namespace IG
open IGF

lemma theta_corner_bounds {N d : ℕ} {u : Inv} (hu : u ∈ allInvs N) (hd : 1 ≤ d) (hN : d < N) :
 (ev u d < ev u (d+1) → crk (theta N d u) d d ≤ crk u (d-1) (d+1) + max 1 (phi d u)) ∧
 (ev u (d+1) < ev u d → crk u (d-1) (d+1) + phi d u ≤ crk (theta N d u) d d) := by
  by_cases h : susL N d u = u
  · have hθ : theta N d u = suL d u := by simp [theta, h]
    have hθm := theta_mem hu hd hN
    have hc := corner_psi hθm hd hN
    have hoff := crk_theta_off hu hd hN (p := d-1) (q := d+1) (by omega) (by omega) (by omega) (by omega)
    have hf := (susL_fixed_iff hu hd hN).1 h
    have e1 := ev_suL hd u d
    have e2 := ev_suL hd u (d+1)
    rw [← hθ] at e1 e2
    rcases hf with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a] at e1
      rw [b] at e2
      simp [sv] at e1 e2
      have hpsi : psi d (theta N d u) = 1 := by
        simp only [psi, e1, e2]
        split_ifs <;> omega
      have hphi : phi d u = 0 := by
        simp only [phi, a, b]
        split_ifs <;> omega
      constructor
      · intro _
        rw [hc, hoff, hpsi]
        omega
      · intro hlt
        omega
    · rw [a] at e1
      rw [b] at e2
      simp [sv] at e1 e2
      have hpsi : psi d (theta N d u) = 0 := by
        simp only [psi, e1, e2]
        split_ifs <;> omega
      have hphi : phi d u = 0 := by
        simp only [phi, a, b]
        split_ifs <;> omega
      constructor
      · intro hlt
        omega
      · intro _
        rw [hc, hoff, hpsi]
        omega
  · have := corner_theta_noncomm hu hd hN h
    constructor <;> intro _ <;> omega

#print axioms theta_corner_bounds

end IG
