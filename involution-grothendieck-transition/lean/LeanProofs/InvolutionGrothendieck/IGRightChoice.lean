import LeanProofs.InvolutionGrothendieck.IGFarBridge

open IGF

namespace IG

theorem right_choice {n N d j k : ℕ} {y : Inv} (hA : Admissible n N y j k)
    (hd : UA n y d) (hkd : k < d)
    (hno : ∀ e, k ≤ e → e < d → ¬ UA n y e) :
    FarChoice (revI N (theta N d y)) (N-d) (N+1-k) (N+1-j) := by
  have hsh := right_shape hA hkd hd hno
  have hA' := hA
  obtain ⟨hnN, hy, _, hj1, hjk, hkn, _⟩ := hA'
  have hd' := hd
  obtain ⟨hd1, hdn, _⟩ := hd'
  have hrev : ev (revI N (theta N d y)) (N-d) = N+1 - ev (theta N d y) (d+1) := by
    rw [ev_revI (by omega) (by omega)]
    have : N+1-(N-d) = d+1 := by omega
    rw [this]
  rcases hsh with ⟨_, h2⟩ | ⟨hjk', hfix, _, h2, _⟩
  · left
    unfold Regular
    right; left
    rw [hrev]
    omega
  · have hv : theta N d y = susL N d y := theta_eq_susL_of_UA hy hnN hd
    by_cases hdk : d = k + 1
    · right
      refine ⟨by omega, by omega, ?_⟩
      rw [hrev, h2]
      omega
    · left
      unfold Regular
      right; right
      refine ⟨by omega, ?_, ?_⟩
      · rw [ev_revI (by omega) (by omega)]
        have h3 : ev (theta N d y) (d-1) = d-1 := by
          rw [hv, ev_susL (by omega) (by omega)]
          have hs : sv d (d-1) = d-1 := by
            unfold sv; split_ifs <;> omega
          rw [hs, hfix (d-1) (by omega) (by omega), hs]
        have : N+1-(N-d+2) = d-1 := by omega
        rw [this, h3]
        omega
      · rw [hrev, h2]
        omega

end IG

#print axioms IG.right_choice
