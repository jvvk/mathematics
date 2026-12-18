import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAscFree
import LeanProofs.InvolutionGrothendieck.IGFlip

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem sv_big {d x : ℕ} (h : d + 1 < x) : sv d x = x := by
  unfold sv; split_ifs <;> omega

theorem sv_small {d x : ℕ} (h : x < d) : sv d x = x := by
  unfold sv; split_ifs <;> omega

theorem left_shape {n N : ℕ} {y : Inv} {j k d : ℕ} (hA : Admissible n N y j k)
    (hu : UA n y d) (hd2 : d + 2 ≤ j)
    (hno : ∀ e, d < e → e < j → ¬ UA n y e) :
    (k < ev (theta N d y) d ∧ ev (theta N d y) (d + 1) < ev (theta N d y) d) ∨
    (k = j ∧ ev y d < d ∧ ev (theta N d y) d = d ∧
      ev (theta N d y) (d + 1) = ev y d ∧
      ev (theta N d y) (d + 1) < ev (theta N d y) d ∧
      ∀ i, d + 2 ≤ i → i ≤ j → ev (theta N d y) i = i) := by
  obtain ⟨hnN, hy, _, hj1, hjk, hkn, hmark⟩ := id hA
  have hv : theta N d y = susL N d y := theta_eq_susL_of_UA hy hnN hu
  obtain ⟨hd1, hdn, hasc, hn1, hn2⟩ := hu
  have s1 : sv d d = d + 1 := by simp [sv]
  have s2 : sv d (d + 1) = d := by simp [sv]
  have e1 : ev (theta N d y) d = sv d (ev y (d + 1)) := by
    rw [hv, ev_susL hd1 (by omega), s1]
  have e2 : ev (theta N d y) (d + 1) = sv d (ev y d) := by
    rw [hv, ev_susL (by omega) (by omega), s2]
  have hnj : ∀ e, d + 1 ≤ e → e < j → ¬ UA n y e :=
    fun e h1 h2 => hno e (by omega) h2
  have hf := ascfree_adm hA (R := j) (L := d + 1) (by omega) (by omega) (by omega)
    (by rw [hmark]; exact hjk) hnj
  rcases hf with hlt | hall
  · rw [hmark] at hlt
    left
    have h3 : sv d (ev y d) < sv d (ev y (d + 1)) :=
      sv_lt hasc (fun h => by omega)
    rw [sv_big (x := ev y (d + 1)) (by omega)] at h3
    rw [e1, e2, sv_big (x := ev y (d + 1)) (by omega)]
    exact ⟨hlt, h3⟩
  · right
    have hfj := hall j (by omega) le_rfl
    have hb := hall (d + 1) le_rfl (by omega)
    have ha : ev y d < d := by
      have : ev y d ≠ d := fun h => hn1 ⟨h, hb⟩
      omega
    have h1' : ev (theta N d y) d = d := by rw [e1, hb, s2]
    have h2' : ev (theta N d y) (d + 1) = ev y d := by
      rw [e2]; exact sv_small ha
    refine ⟨by omega, ha, h1', h2', ?_, ?_⟩
    · rw [h1', h2']; exact ha
    · intro i hi1 hi2
      rw [hv, ev_susL (by omega) (by omega), sv_big (x := i) (by omega),
        hall i (by omega) hi2, sv_big (x := i) (by omega)]

#print axioms left_shape

end IG
