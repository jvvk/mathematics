import LeanProofs.InvolutionGrothendieck.IGRect
import LeanProofs.InvolutionGrothendieck.IGSym

namespace IG
open IGF

theorem crk_change {v x : Inv} {p q : ℕ} (h : crk v p q < crk x p q) :
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ ev v i ≤ q ∧ q < ev x i := by
  induction p with
  | zero =>
    rw [crk_zero_left, crk_zero_left] at h
    omega
  | succ p ih =>
    rw [crk_succ, crk_succ] at h
    by_cases hlt : crk v p q < crk x p q
    · obtain ⟨i, h1, h2, h3, h4⟩ := ih hlt
      exact ⟨i, h1, by omega, h3, h4⟩
    · refine ⟨p + 1, by omega, le_refl _, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        split_ifs at h <;> omega
      · by_contra hc
        push Not at hc
        split_ifs at h <;> omega

theorem free_partner {N j i : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hj : j ≤ N)
    (hf : ev v j = j) (ha : FreeRise v j i) : FreeRise v j (ev v i) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  rw [hf] at h3
  have hiN : i ≤ N := by omega
  obtain ⟨r1, r2⟩ := ev_range hv h1 hiN
  have hinv := ev_invol hv h1 hiN
  refine ⟨r1, by omega, ?_, ?_⟩
  · rw [hinv, hf]; omega
  · intro s hs1 hs2 hAB
    obtain ⟨hA, hB⟩ := hAB
    rw [hinv] at hA
    rw [hf] at hB
    have hs1' : 1 ≤ s := by omega

    apply h4 (ev v s) hA hB
    rw [ev_invol hv hs1' (by omega), hf]
    exact ⟨hs1,hs2⟩

#print axioms crk_change
#print axioms free_partner
end IG
