import Mathlib
import LeanProofs.InvolutionGrothendieck.IGInactive

namespace IG
open IGF

theorem early_j {N j k p q t : ℕ} {v x : Inv} (D : FaceData N j k v x) (hp : p < j) (hq : q < k) (hinc : crk v p q < crk x p q) (htx : t < ev x j) (ht : t < j) : Retained v j k p q t := by
  obtain ⟨i, hi1, hip, hc, hq'⟩ := crk_change hinc
  have hij : i < j := lt_of_le_of_lt hip hp
  have hjN := D.hj
  have hjk := D.hjk
  have hiN : i ≤ N := by omega
  have hd : ev x i ≠ ev v i := by omega
  have hinv := ev_invol D.hv hi1 hiN
  have hr := ev_range D.hv hi1 hiN
  by_cases hf : FreeRise v j i
  · by_cases hm : t < markJ v i j
    · exact ⟨i, hf, hm, Or.inl ⟨hip, hp, hc, hq⟩⟩
    · have hcl : ev v i < i ∧ ev v i ≤ t := by
        unfold markJ at hm
        split_ifs at hm with h
        · rcases h with h | h <;> omega
        · omega
      have hne := fd_inverse D hi1 hij hd
      have hcf : FreeRise v j (ev v i) := by
        by_contra hn
        have := (fd_inactive D hr.1 (by omega) hne hn).2.2.2
        omega
      refine ⟨ev v i, hcf, ?_, ?_⟩
      · unfold markJ
        rw [hinv, if_neg (by omega)]
        exact ht
      · rw [hinv]
        by_cases hqj : q < j
        · exact Or.inr ⟨hip, by omega, by omega, hqj⟩
        · exact Or.inl ⟨by omega, hp, by omega, hq⟩
  · obtain ⟨h1, h2, h3, h4⟩ := fd_inactive D hi1 hij hd hf
    refine ⟨ev v i, h1, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold markJ
      rw [hinv, if_pos (Or.inl h2)]
      omega
    · rw [hinv]; omega
    · omega
    · omega
    · omega

#print axioms early_j
end IG
