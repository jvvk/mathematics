import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPair

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem upd_length_eq (z : Inv) (ps : List (ℕ × ℕ)) : (upd z ps).length = z.length := by
  simp [upd]

theorem good_upd {N : ℕ} {y : Inv} {r : ℕ} (hy : y ∈ allInvs N) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (ps : List (ℕ × ℕ)) (h : lk r ps = none) :
    ev (upd y ps) r = ev y r ∧ (upd y ps).length = N := by
  refine ⟨?_, ?_⟩
  · simp only [ev_upd hr1 (by rw [mem_allInvs_length hy]; exact hrN), h]
  · rw [upd_length_eq, mem_allInvs_length hy]

theorem tau_off {N : ℕ} {y : Inv} {i j r : ℕ} (hy : y ∈ allInvs N) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hri : r ≠ i) (hrj : r ≠ j) (hrei : r ≠ ev y i) (hrej : r ≠ ev y j) :
    ev (tau y i j) r = ev y r ∧ (tau y i j).length = N := by
  have hlen := mem_allInvs_length hy
  have hL : ∀ x ∈ ([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·), x ≠ r := by
    intro x hx
    rw [List.mem_insertionSort, List.mem_dedup] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h <;> omega
  unfold tau
  generalize ([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·) = L at hL ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · exact ⟨rfl, hlen⟩
  · exact ⟨rfl, hlen⟩
  · have ha : a ≠ r := hL a (by simp)
    have hb : b ≠ r := hL b (by simp)
    try dsimp only
    split_ifs
    all_goals first
      | exact ⟨rfl, hlen⟩
      | exact good_upd hy hr1 hrN _ (by simp [lk, ha, hb])
  · have ha : a ≠ r := hL a (by simp)
    have hb : b ≠ r := hL b (by simp)
    have hc : c ≠ r := hL c (by simp)
    try dsimp only
    split_ifs
    all_goals first
      | exact ⟨rfl, hlen⟩
      | exact good_upd hy hr1 hrN _ (by simp [lk, ha, hb, hc])
  · have ha : a ≠ r := hL a (by simp)
    have hb : b ≠ r := hL b (by simp)
    have hc : c ≠ r := hL c (by simp)
    have hd : d ≠ r := hL d (by simp)
    try dsimp only
    split_ifs
    all_goals first
      | exact ⟨rfl, hlen⟩
      | exact good_upd hy hr1 hrN _ (by simp [lk, ha, hb, hc, hd])
  · exact ⟨rfl, hlen⟩

theorem tau_ev_off {N : ℕ} {y : Inv} {i j r : ℕ} (hy : y ∈ allInvs N) (hr1 : 1 ≤ r)
    (hrN : r ≤ N) (hri : r ≠ i) (hrj : r ≠ j) (hrei : r ≠ ev y i) (hrej : r ≠ ev y j) :
    ev (tau y i j) r = ev y r :=
  (tau_off hy hr1 hrN hri hrj hrei hrej).1

theorem tau_length {N : ℕ} {y : Inv} {i j : ℕ} (hy : y ∈ allInvs N) :
    (tau y i j).length = N := by
  have hlen := mem_allInvs_length hy
  unfold tau
  generalize ([i, j, ev y i, ev y j].dedup).insertionSort (· ≤ ·) = L
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · exact hlen
  · exact hlen
  · try dsimp only
    split_ifs <;> first | exact hlen | (rw [upd_length_eq]; exact hlen)
  · try dsimp only
    split_ifs <;> first | exact hlen | (rw [upd_length_eq]; exact hlen)
  · try dsimp only
    split_ifs <;> first | exact hlen | (rw [upd_length_eq]; exact hlen)
  · exact hlen

#print axioms tau_ev_off
#print axioms tau_length

end IG
