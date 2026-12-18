import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTauHelpers

set_option maxHeartbeats 8000000

open IGF

namespace IG

theorem tau_mem {N i j : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ N) : tau y i j ∈ allInvs N := by
  have hrng : ∀ x, x ∈ [i, j, ev y i, ev y j] → 1 ≤ x ∧ x ≤ N := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact ev_range hy (by omega) (by omega)
    · exact ev_range hy (by omega) (by omega)
  have hclosed : ∀ x, x ∈ [i, j, ev y i, ev y j] → ev y x ∈ [i, j, ev y i, ev y j] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rw [ev_invol hy (by omega) (by omega)]; simp
    · rw [ev_invol hy (by omega) (by omega)]; simp
  have hmem : ∀ x, x ∈ ([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·) ↔
      x ∈ [i, j, ev y i, ev y j] := by
    intro x
    rw [List.mem_insertionSort, List.mem_dedup]
  have hnd : (([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·)).Nodup :=
    (List.perm_insertionSort (· ≤ ·) _).nodup_iff.2 (List.nodup_dedup _)
  unfold tau
  generalize ([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·) = L at hmem hnd ⊢
  have hLr : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N := fun x hx => hrng x ((hmem x).1 hx)
  have hLc : ∀ x ∈ L, ev y x ∈ L := fun x hx => (hmem _).2 (hclosed x ((hmem x).1 hx))
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · exact hy
  · exact hy
  · try dsimp only
    split_ifs
    all_goals first
      | exact hy
      | exact tv_mem2 hy hnd hLr hLc
  · try dsimp only
    split_ifs
    all_goals first
      | exact hy
      | exact tv_mem3 hy hnd hLr hLc
  · have hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simp at hnd; omega
    try dsimp only
    split_ifs
    all_goals first
      | exact hy
      | exact tv_upd_mem hy _ _ hLr hLc (tv_lk4 hd).1 (tv_lk4 hd).2.1 (tv_lk4 hd).2.2
      | exact tv_upd_mem hy _ _ hLr hLc (tv_lk5 hd).1 (tv_lk5 hd).2.1 (tv_lk5 hd).2.2
      | exact tv_upd_mem hy _ _ hLr hLc (tv_lk6 hd).1 (tv_lk6 hd).2.1 (tv_lk6 hd).2.2
  · exact hy

#print axioms tau_mem

end IG
