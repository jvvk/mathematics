import Mathlib
import LeanProofs.InvolutionGrothendieck.IGArcMove

set_option maxHeartbeats 8000000

open IGF

namespace IG

theorem mark_final {N : ℕ} {v : Inv} {k : ℕ} {ps : List (ℕ × ℕ)}
    (hv : v ∈ allInvs N) (hk1 : 1 ≤ k) (hkN : k ≤ N) {i : ℕ}
    (h : lk k ps = some i) : ev (upd v ps) k = i := by
  rw [ev_upd hk1 (by rw [mem_allInvs_length hv]; exact hkN), h]

theorem mark_value {N : ℕ} {v : Inv} {i j k : ℕ} (hv : v ∈ allInvs N)
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkN : k ≤ N)
    (hevj : ev v j = k) (hc : ev v i < k) : ev (tau v i j) k = i := by
  obtain ⟨c, hci⟩ : ∃ c, ev v i = c := ⟨_, rfl⟩
  rw [hci] at hc
  have hcc : ev v c = i := by
    have := ev_invol hv (a := i) hi1 (by omega)
    rw [hci] at this; exact this
  have hcj : c ≠ j := by
    intro h
    have := ev_invol hv (a := i) hi1 (by omega)
    rw [hci, h, hevj] at this
    omega
  rcases lt_trichotomy c i with h1 | h1 | h1
  · -- c < i
    have hd : [i, j, ev v i, ev v j].dedup = [i, j, c, k] := by
      rw [hci, hevj]
      exact List.dedup_eq_self.2 (by simp <;> omega)
    have hs : ([i, j, c, k] : List ℕ).insertionSort (· ≤ ·) = [c, i, j, k] := by
      simp [List.insertionSort, List.orderedInsert, (show c ≤ k by omega),
        (show ¬ j ≤ c by omega), (show j ≤ k by omega), (show ¬ i ≤ c by omega),
        (show i ≤ j by omega)]
    have hsort : ([i, j, ev v i, ev v j].dedup).insertionSort (· ≤ ·) = [c, i, j, k] := by
      rw [hd]; exact hs
    have htau : tau v i j = upd v [(c, j), (j, c), (i, k), (k, i)] := by
      unfold tau
      rw [hsort]
      simp [hcc, hevj]
    rw [htau]
    apply mark_final hv (by omega) hkN
    simp [lk, (show c ≠ k by omega), (show k ≠ c by omega), (show j ≠ k by omega),
      (show i ≠ k by omega)]
  · -- c = i
    subst h1
    have hd : [c, j, ev v c, ev v j].dedup = [j, c, k] := by
      rw [hci, hevj]
      rw [List.dedup_cons_of_mem (by simp),
        List.dedup_cons_of_notMem (by simp <;> omega),
        List.dedup_cons_of_notMem (by simp <;> omega)]
      simp
    have hs : ([j, c, k] : List ℕ).insertionSort (· ≤ ·) = [c, j, k] := by
      simp [List.insertionSort, List.orderedInsert, (show c ≤ k by omega),
        (show ¬ j ≤ c by omega), (show j ≤ k by omega)]
    have hsort : ([c, j, ev v c, ev v j].dedup).insertionSort (· ≤ ·) = [c, j, k] := by
      rw [hd]; exact hs
    have htau : tau v c j = upd v [(c, k), (k, c), (j, j)] := by
      unfold tau
      rw [hsort]
      simp [hci, hevj, (show c ≠ j by omega)]
    rw [htau]
    apply mark_final hv (by omega) hkN
    simp [lk, (show c ≠ k by omega), (show k ≠ c by omega), (show j ≠ k by omega)]
  · rcases lt_trichotomy c j with h2 | h2 | h2
    · -- i < c < j
      have hd : [i, j, ev v i, ev v j].dedup = [i, j, c, k] := by
        rw [hci, hevj]
        exact List.dedup_eq_self.2 (by simp <;> omega)
      have hs : ([i, j, c, k] : List ℕ).insertionSort (· ≤ ·) = [i, c, j, k] := by
        simp [List.insertionSort, List.orderedInsert, (show c ≤ k by omega),
          (show ¬ j ≤ c by omega), (show j ≤ k by omega), (show i ≤ c by omega)]
      have hsort : ([i, j, ev v i, ev v j].dedup).insertionSort (· ≤ ·) = [i, c, j, k] := by
        rw [hd]; exact hs
      have htau : tau v i j = upd v [(i, k), (k, i), (c, c), (j, j)] := by
        unfold tau
        rw [hsort]
        simp [hci, hevj, (show i ≠ c by omega)]
      rw [htau]
      apply mark_final hv (by omega) hkN
      simp [lk, (show i ≠ k by omega)]
    · exact absurd h2 hcj
    · -- j < c < k
      have hd : [i, j, ev v i, ev v j].dedup = [i, j, c, k] := by
        rw [hci, hevj]
        exact List.dedup_eq_self.2 (by simp <;> omega)
      have hs : ([i, j, c, k] : List ℕ).insertionSort (· ≤ ·) = [i, j, c, k] := by
        simp [List.insertionSort, List.orderedInsert, (show c ≤ k by omega),
          (show j ≤ c by omega), (show i ≤ j by omega)]
      have hsort : ([i, j, ev v i, ev v j].dedup).insertionSort (· ≤ ·) = [i, j, c, k] := by
        rw [hd]; exact hs
      have htau : tau v i j = upd v [(i, k), (k, i), (j, c), (c, j)] := by
        unfold tau
        rw [hsort]
        simp [hci, hevj, (show c ≠ j by omega)]
      rw [htau]
      apply mark_final hv (by omega) hkN
      simp [lk, (show i ≠ k by omega)]

#print axioms mark_final
#print axioms mark_value

end IG
