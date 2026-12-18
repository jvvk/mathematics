import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

theorem join_sv_sv (d x : ℕ) : sv d (sv d x) = x := by
  unfold sv
  split_ifs <;> omega

theorem join_sv_range {n d x : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (h1 : 1 ≤ x) (h2 : x ≤ n) :
    1 ≤ sv d x ∧ sv d x ≤ n := by
  unfold sv
  split_ifs <;> omega

theorem join_sv_big {n d x : ℕ} (hdn : d < n) (h : n < x) : sv d x = x := by
  unfold sv
  split_ifs <;> omega

theorem join_not_mark {n N d : ℕ} {y : Inv} {j k : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n)
    (h : Admissible n N y j k) (hasc : ev y d < ev y (d + 1)) :
    ¬ (j = d ∧ k = d + 1) := by
  obtain ⟨hn, hy, hf, hj, hjk, hkn, hm⟩ := h
  rintro ⟨a, b⟩
  rw [a, b] at hm
  have e := ev_invol hy (a := d) hd1 (by omega)
  rw [hm] at e
  omega

theorem join_transfer {n N d : ℕ} {y v : Inv} {j k : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hnN : n < N) (hvm : v ∈ allInvs N)
    (hv : ∀ i, 1 ≤ i → i ≤ N → ev v i = sv d (ev y (sv d i)))
    (h : Admissible n N y j k) (hasc : ev y d < ev y (d + 1)) :
    Admissible n N v (sv d j) (sv d k) ∧ ¬ (sv d j = d ∧ sv d k = d + 1) := by
  have hne := join_not_mark hd1 hdn h hasc
  obtain ⟨hn, hy, hf, hj, hjk, hkn, hm⟩ := h
  have rj := join_sv_range hd1 hdn hj (by omega : j ≤ n)
  have rk := join_sv_range hd1 hdn (by omega : 1 ≤ k) hkn
  refine ⟨⟨hn, hvm, ?_, rj.1, ?_, rk.2, ?_⟩, ?_⟩
  · intro i hi1 hi2
    rw [hv i (by omega) hi2, join_sv_big hdn hi1, hf i hi1 hi2, join_sv_big hdn hi1]
  · unfold sv
    split_ifs <;> omega
  · rw [hv _ rj.1 (by omega), join_sv_sv, hm]
  · unfold sv
    split_ifs <;> omega

#print axioms join_sv_sv
#print axioms join_not_mark
#print axioms join_transfer

end IG
