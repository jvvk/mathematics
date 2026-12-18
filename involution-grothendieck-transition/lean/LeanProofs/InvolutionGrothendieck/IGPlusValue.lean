import Mathlib
import LeanProofs.InvolutionGrothendieck.IGArcMove
import LeanProofs.InvolutionGrothendieck.IGMarkValue

set_option maxHeartbeats 8000000

open IGF

namespace IG

theorem plus_value {N : ℕ} {v : Inv} {j k l : ℕ} (hv : v ∈ allInvs N)
    (hj1 : 1 ≤ j) (hjk : j < k) (hkl : k < l) (hlN : l ≤ N)
    (hevj : ev v j = k) (hevk : ev v k = j) (hjc : j < ev v l) :
    ev (tau v k l) j = l := by
  obtain ⟨c, hcl⟩ : ∃ c, ev v l = c := ⟨_, rfl⟩
  rw [hcl] at hjc
  have hcc : ev v c = l := by
    have := ev_invol hv (a := l) (by omega) hlN
    rw [hcl] at this; exact this
  have hck : c ≠ k := by
    intro h
    have h0 : ev v j = ev v l := by rw [hevj, hcl, h]
    have := ev_inj hv hj1 (by omega) (by omega) hlN h0
    omega
  have hjN : j ≤ N := by omega
  rcases lt_trichotomy c l with h1 | h1 | h1
  · rcases lt_or_gt_of_ne hck with h2 | h2
    · -- j < c < k < l
      have hd : [k, l, ev v k, ev v l].dedup = [k, l, j, c] := by
        rw [hevk, hcl]
        exact List.dedup_eq_self.2 (by simp <;> omega)
      have hs : ([k, l, j, c] : List ℕ).insertionSort (· ≤ ·) = [j, c, k, l] := by
        simp [List.insertionSort, List.orderedInsert, (show j ≤ c by omega),
          (show ¬ k ≤ j by omega), (show ¬ l ≤ j by omega), (show ¬ k ≤ c by omega),
          (show ¬ l ≤ c by omega), (show c ≤ k by omega), (show c ≤ l by omega),
          (show k ≤ l by omega), (show j ≤ k by omega), (show j ≤ l by omega),
          (show ¬ c ≤ j by omega)]
      have hsort : ([k, l, ev v k, ev v l].dedup).insertionSort (· ≤ ·) = [j, c, k, l] := by
        rw [hd]; exact hs
      have htau : tau v k l = upd v [(j, l), (l, j), (c, k), (k, c)] := by
        unfold tau
        rw [hsort]
        simp [hevj, hevk, hcl, hcc, (show k ≠ c by omega), (show c ≠ k by omega),
          (show l ≠ k by omega), (show k ≠ l by omega)]
      rw [htau]
      apply mark_final hv hj1 hjN
      simp [lk]
    · -- j < k < c < l
      have hd : [k, l, ev v k, ev v l].dedup = [k, l, j, c] := by
        rw [hevk, hcl]
        exact List.dedup_eq_self.2 (by simp <;> omega)
      have hs : ([k, l, j, c] : List ℕ).insertionSort (· ≤ ·) = [j, k, c, l] := by
        simp [List.insertionSort, List.orderedInsert, (show j ≤ c by omega),
          (show ¬ k ≤ j by omega), (show ¬ l ≤ j by omega), (show ¬ l ≤ c by omega),
          (show k ≤ c by omega), (show c ≤ l by omega),
          (show k ≤ l by omega), (show j ≤ k by omega), (show j ≤ l by omega),
          (show ¬ c ≤ j by omega), (show ¬ c ≤ k by omega)]
      have hsort : ([k, l, ev v k, ev v l].dedup).insertionSort (· ≤ ·) = [j, k, c, l] := by
        rw [hd]; exact hs
      have htau : tau v k l = upd v [(j, l), (l, j), (k, k), (c, c)] := by
        unfold tau
        rw [hsort]
        simp [hevj, hevk, hcl, hcc, (show k ≠ c by omega), (show c ≠ k by omega),
          (show l ≠ k by omega), (show k ≠ l by omega), (show c ≠ l by omega),
          (show l ≠ c by omega)]
      rw [htau]
      apply mark_final hv hj1 hjN
      simp [lk]
  · -- c = l
    subst h1
    rw [arc_tau3 hjk hkl hevj hevk hcl]
    exact (arc_core hv hj1 hjk hkl hlN hevj hevk hcl).2.1
  · -- l < c
    have hd : [k, l, ev v k, ev v l].dedup = [k, l, j, c] := by
      rw [hevk, hcl]
      exact List.dedup_eq_self.2 (by simp <;> omega)
    have hs : ([k, l, j, c] : List ℕ).insertionSort (· ≤ ·) = [j, k, l, c] := by
      simp [List.insertionSort, List.orderedInsert, (show j ≤ c by omega),
        (show ¬ k ≤ j by omega), (show ¬ l ≤ j by omega), (show ¬ c ≤ l by omega),
        (show ¬ c ≤ k by omega), (show ¬ c ≤ j by omega),
        (show k ≤ l by omega), (show j ≤ k by omega), (show j ≤ l by omega),
        (show l ≤ c by omega), (show k ≤ c by omega)]
    have hsort : ([k, l, ev v k, ev v l].dedup).insertionSort (· ≤ ·) = [j, k, l, c] := by
      rw [hd]; exact hs
    have htau : tau v k l = upd v [(j, l), (l, j), (k, c), (c, k)] := by
      unfold tau
      rw [hsort]
      simp [hevj, hevk, hcl, hcc, (show k ≠ c by omega), (show c ≠ k by omega),
        (show l ≠ k by omega), (show k ≠ l by omega), (show c ≠ l by omega),
        (show l ≠ c by omega)]
    rw [htau]
    apply mark_final hv hj1 hjN
    simp [lk]

#print axioms plus_value

end IG
