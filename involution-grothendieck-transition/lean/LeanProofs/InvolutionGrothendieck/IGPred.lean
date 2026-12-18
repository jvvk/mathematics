import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFlip
import LeanProofs.InvolutionGrothendieck.IGJoin

open IGF

namespace IG

/-- Standard rank facts. -/
def RankLaws (N : ℕ) : Prop :=
  (∀ u x : Inv, u ∈ allInvs N → x ∈ allInvs N →
      (∀ p q, p ≤ N → q ≤ N → crk u p q ≤ crk x p q) → linv N u ≤ linv N x) ∧
  (∀ d (u : Inv), 1 ≤ d → d < N → u ∈ allInvs N → ev u d < ev u (d + 1) →
      linv N (theta N d u) = linv N u + 1)

theorem elem_data {N : ℕ} {v u : Inv} {j k : ℕ}
    (hu : u ∈ KmFin N v j ∪ KpFin N v k) :
    u ∈ allInvs N ∧ ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk u p q := by
  rw [Finset.mem_union, mem_KmFin, mem_KpFin] at hu
  rcases hu with h | h
  · simp only [Kminus, mem_Kset] at h
    exact ⟨h.1, h.2.1⟩
  · simp only [Kplus, mem_Kset] at h
    exact ⟨h.1, h.2.1⟩

theorem pred_of_step {n N j k d : ℕ} {y : Inv} (hL : RankLaws N)
    (hA : Admissible n N y j k) (hU : UA n y d)
    (hS : StepCert N d (theta N d y) (sv d j) (sv d k)) : Pred n N y j k d := by
  obtain ⟨hd1, hdn, hua⟩ := hU
  have hU' : UA n y d := ⟨hd1, hdn, hua⟩
  have hasc : ev y d < ev y (d + 1) := hua.1
  obtain ⟨hnN, hy, hf, hj, hjk, hkn, hm⟩ := hA
  have hA' : Admissible n N y j k := ⟨hnN, hy, hf, hj, hjk, hkn, hm⟩
  have hd2 : d < N := by omega
  have hth : theta N d y = susL N d y := theta_eq_susL_of_UA hy hnN hU'
  have hvm : theta N d y ∈ allInvs N := theta_mem hy hd1 hd2
  have hv : ∀ i, 1 ≤ i → i ≤ N → ev (theta N d y) i = sv d (ev y (sv d i)) := by
    intro i h1 h2
    rw [hth, ev_susL h1 h2]
  obtain ⟨hAdm, hnd⟩ := join_transfer hd1 hdn hnN hvm hv hA' hasc
  have hAdm2 := hAdm
  obtain ⟨_, _, _, _, hjk', _, hm'⟩ := hAdm2
  have hedge : Edge N (theta N d y) (sv d j) (sv d k) d := by
    refine ⟨hd1, hd2, hvm, hm', hjk', hnd, ?_, hS, ?_⟩
    · have := hL.2 d y hd1 hd2 hy hasc
      rw [theta_invol hy hd1 hd2]
      exact this
    · intro u hu
      obtain ⟨hum, hrk⟩ := elem_data hu
      have hne : ev u d ≠ ev u (d + 1) := by
        intro h
        have := ev_inj hum hd1 (by omega) (by omega) (by omega) h
        omega
      have hflip := theta_flip_fwd hum hd1 hd2
      have hsh : ev u d < ev u (d + 1) → linv N (theta N d u) = linv N u + 1 :=
        fun h => hL.2 d u hd1 hd2 hum h
      refine ⟨hum, hL.1 _ _ hvm hum hrk, theta_invol hum hd1 hd2, hflip.1, hflip.2,
        ?_, hsh, ?_⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl h
        · exact Or.inr h
      · intro hdesc
        have h1 : ev (theta N d u) d < ev (theta N d u) (d + 1) := hflip.2 hdesc
        have := hL.2 d (theta N d u) hd1 hd2 (theta_mem hum hd1 hd2) h1
        rw [theta_invol hum hd1 hd2] at this
        exact this
  exact ⟨theta N d y, sv d j, sv d k, hAdm, hedge, theta_invol hy hd1 hd2,
    join_sv_sv d j, join_sv_sv d k⟩

#print axioms elem_data
#print axioms pred_of_step

end IG
