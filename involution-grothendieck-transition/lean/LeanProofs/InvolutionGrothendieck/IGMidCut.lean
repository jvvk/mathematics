import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCut
import LeanProofs.InvolutionGrothendieck.IGMidGen
import LeanProofs.InvolutionGrothendieck.IGTheta
import LeanProofs.InvolutionGrothendieck.IGMidStep
import LeanProofs.InvolutionGrothendieck.IGMidShape
import LeanProofs.InvolutionGrothendieck.IGUp
import LeanProofs.InvolutionGrothendieck.IGPred

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem mid_cut {n N j k d : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hI : Interior n j k v) (hj : j < d) (hk : d + 1 < k)
    (hdesc : ev v (d + 1) < ev v d) (hnc : susL N d v ≠ v) :
    ∃ t, 1 ≤ t ∧ t ≤ N ∧ t ≠ d + 1 ∧ CutD d t v ∧
      Witness N d t v [tau v k (n + 1)] := by
  have hn := hA.1
  have hy := hA.2.1
  have hj1 := hA.2.2.2.1
  have hkn := hA.2.2.2.2.2.1
  have hev := hA.2.2.2.2.2.2
  have hjk : j < k := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : d < N := by omega
  have hr := Adm_range hA hd1 (by omega : d ≤ n)
  have hinv := Adm_invol hA hd1 (by omega : d ≤ n)
  have hlt : ev v d < k := by
    by_contra hc
    push_neg at hc
    rcases Nat.eq_or_lt_of_le hc with h | h
    · have := Adm_inj hA hd1 (by omega : d ≤ n) hj1 (by omega : j ≤ n)
        (by rw [hev]; exact h.symm)
      omega
    · have := hI.2 (ev v d) h hr.2
      rw [hinv] at this
      omega
  have hne : ev v d ≠ d + 1 := by
    intro h
    apply hnc
    rw [susL_fixed_iff hy hd1 hd2]
    right
    refine ⟨h, ?_⟩
    have := hinv
    rw [h] at this
    exact this
  refine ⟨ev v d, hr.1, by omega, hne, ⟨le_refl _, hdesc⟩, ?_⟩
  intro g hg p hp1 hp2
  rw [List.mem_singleton] at hg
  subst hg
  rw [interior_arc_crk hA hjk p (ev v d - 1) (by omega)]
  have hc : ¬ ((j ≤ p ∧ p < k ∧ k ≤ ev v d - 1 ∧ ev v d - 1 < n + 1) ∨
      (k ≤ p ∧ p < n + 1 ∧ j ≤ ev v d - 1 ∧ ev v d - 1 < n + 1)) := by omega
  rw [if_neg hc, Nat.add_zero]

theorem mid_step {n N j k d : ℕ} {y : Inv} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hM : ∀ e, UA n y e → j < e ∧ e + 1 < k)
    (hd : UA n y d) : StepCert N d (theta N d y) (sv d j) (sv d k) := by
  obtain ⟨hW, hdesc, hnc, hinv⟩ := up_data hA hd
  have hI := mid_shape hA hM hd
  have hIw := mid_shape_theta hA hM hd
  have hdd := hM d hd
  have sj : sv d j = j := by
    unfold sv
    split_ifs <;> omega
  have sk : sv d k = k := by
    unfold sv
    split_ifs <;> omega
  rw [sj, sk] at hW
  obtain ⟨t, ht1, ht2, ht, hv, W⟩ :=
    mid_cut hW hIw hdd.1 hdd.2 hdesc hnc
  have hW2 : Admissible n N (theta N d (theta N d y)) j k := by
    rw [hinv]; exact hA
  have hIw2 : Interior n j k (theta N d (theta N d y)) := by
    rw [hinv]; exact hI
  have key := mid_step_aux (n := n) (N := N) (d := d) (j := j) (k := k) (t := t)
    (v := theta N d y) hF hW hIw hW2 hIw2 hdd.1 hdd.2 ht1 ht2 ht hv W
  rw [sj, sk]
  exact key

theorem mid_pred {n N j k d : ℕ} {y : Inv} (hL : RankLaws N) (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hM : ∀ e, UA n y e → j < e ∧ e + 1 < k)
    (hd : UA n y d) : Pred n N y j k d :=
  pred_of_step hL hA hd (mid_step hF hA hM hd)

#print axioms mid_cut
#print axioms mid_step
#print axioms mid_pred

end IG
