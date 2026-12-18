import LeanProofs.InvolutionGrothendieck.IGArcSixGeneral
import LeanProofs.InvolutionGrothendieck.IGTauOff
import LeanProofs.InvolutionGrothendieck.IGTauComplete
import LeanProofs.InvolutionGrothendieck.IGSym

set_option maxHeartbeats 6000000

namespace IG
open IGF

theorem tau_low {N i j c k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hi1 : 1 ≤ i) (hij : i < j) (hcj : c < j) (hjk : j < k) (hkN : k ≤ N) (hci : ev v i = c) (hevj : ev v j = k) :
    ev (tau v i j) j = (if c < i then c else j) ∧
    (i < c → ev (tau v i j) c = c) ∧ (c < i → ev (tau v i j) c = j) := by
  have hcc : ev v c = i := by
    have := ev_invol hv hi1 (by omega)
    rw [hci] at this; exact this
  have hc1 := (ev_range hv hi1 (by omega)).1
  rw [hci] at hc1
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
    simp only [if_pos h1, show ¬ i < c by omega]
    refine ⟨?_, ?_, ?_⟩ <;> first | (intro h; first | contradiction | omega) | skip
    all_goals
      try intro _
      apply mark_final hv (by omega) (by omega)
      simp [lk, show c ≠ j by omega, show j ≠ c by omega]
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
    simp only [lt_self_iff_false, if_false]
    refine ⟨?_, ?_, ?_⟩ <;> first | (intro h; first | contradiction | omega) | skip
    all_goals
      try intro _
      apply mark_final hv (by omega) (by omega)
      simp [lk, show c ≠ j by omega, show k ≠ j by omega]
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
    simp only [if_neg (show ¬ c < i by omega), h1]
    refine ⟨?_, ?_, ?_⟩ <;> first | (intro h; first | contradiction | omega) | skip
    all_goals
      try intro _
      apply mark_final hv (by omega) (by omega)
      simp only [lk]
      split_ifs <;> first | rfl | omega

theorem four_aux {N : ℕ} {g v : Inv} {i j c k : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjk : j < k) (hcj : c < j) (hci : c < i) (hc1 : 1 ≤ c)
    (hgi : ev g i = k) (hgj : ev g j = c) (hgc : ev g c = j) (hgk : ev g k = i)
    (hvi : ev v i = c) (hvc : ev v c = i) (hvj : ev v j = k) (hvk : ev v k = j)
    (hoff : ∀ r, 1 ≤ r → r ≤ N → r ≠ i → r ≠ j → r ≠ c → r ≠ k → ev g r = ev v r)
    (q : ℕ) :
    ∀ p, p ≤ N → crk g p q = crk v p q +
      (if i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k then 1 else 0) + (if c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j then 1 else 0) := by
  intro p
  induction p with
  | zero =>
    intro _
    rw [crk_zero_left, crk_zero_left]
    split_ifs with h <;> omega
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    rw [crk_succ, crk_succ]
    by_cases a1 : p + 1 = i
    · rw [show ev g (p+1) = k by rw [a1]; exact hgi,
        show ev v (p+1) = c by rw [a1]; exact hvi]
      split_ifs at ih ⊢ <;> omega
    by_cases a2 : p + 1 = j
    · rw [show ev g (p+1) = c by rw [a2]; exact hgj,
        show ev v (p+1) = k by rw [a2]; exact hvj]
      split_ifs at ih ⊢ <;> omega
    by_cases a3 : p + 1 = c
    · rw [show ev g (p+1) = j by rw [a3]; exact hgc,
        show ev v (p+1) = i by rw [a3]; exact hvc]
      split_ifs at ih ⊢ <;> omega
    by_cases a4 : p + 1 = k
    · rw [show ev g (p+1) = i by rw [a4]; exact hgk,
        show ev v (p+1) = j by rw [a4]; exact hvk]
      split_ifs at ih ⊢ <;> omega
    rw [hoff (p+1) (by omega) hp a1 a2 a3 a4]
    split_ifs at ih ⊢ <;> omega


theorem five_aux {N : ℕ} {g v : Inv} {i j c k : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjk : j < k) (hcj : c < j) (hic : i ≤ c)
    (hgi : ev g i = k) (hgj : ev g j = j) (hgc : i < c → ev g c = c) (hgk : ev g k = i)
    (hvi : ev v i = c) (hvc : ev v c = i) (hvj : ev v j = k) (hvk : ev v k = j)
    (hoff : ∀ r, 1 ≤ r → r ≤ N → r ≠ i → r ≠ j → r ≠ c → r ≠ k → ev g r = ev v r)
    (q : ℕ) :
    ∀ p, p ≤ N → crk g p q = crk v p q +
      (if (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j) then 1 else 0) := by
  intro p
  induction p with
  | zero =>
    intro _
    rw [crk_zero_left, crk_zero_left]
    split_ifs with h <;> omega
  | succ p ih =>
    intro hp
    have ih := ih (by omega)
    rw [crk_succ, crk_succ]
    by_cases a1 : p + 1 = i
    · rw [show ev g (p+1) = k by rw [a1]; exact hgi,
        show ev v (p+1) = c by rw [a1]; exact hvi]
      split_ifs at ih ⊢ <;> omega
    by_cases a2 : p + 1 = j
    · rw [show ev g (p+1) = j by rw [a2]; exact hgj,
        show ev v (p+1) = k by rw [a2]; exact hvj]
      split_ifs at ih ⊢ <;> omega
    by_cases a3 : p + 1 = c
    · rw [show ev g (p+1) = c by rw [a3]; exact hgc (by omega),
        show ev v (p+1) = i by rw [a3]; exact hvc]
      split_ifs at ih ⊢ <;> omega
    by_cases a4 : p + 1 = k
    · rw [show ev g (p+1) = i by rw [a4]; exact hgk,
        show ev v (p+1) = j by rw [a4]; exact hvk]
      split_ifs at ih ⊢ <;> omega
    rw [hoff (p+1) (by omega) hp a1 a2 a3 a4]
    split_ifs at ih ⊢ <;> omega

theorem low_rank {N i j c k : ℕ} {v : Inv} (hv : v ∈ allInvs N) (h1 : 1 ≤ i) (hij : i < j) (hcj : c < j) (hjk : j < k) (hk : k ≤ N) (hvi : ev v i = c) (hvj : ev v j = k) :
    ∀ p q, p ≤ N → (crk (tau v i j) p q ≠ crk v p q ↔ (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)) := by
  intro p q hp
  have hjN : j ≤ N := by omega
  have hg : tau v i j ∈ allInvs N := tau_mem hv h1 hij hjN
  obtain ⟨hgj, hgc, hgc2⟩ := tau_low hv h1 hij hcj hjk hk hvi hvj
  have hgk : ev (tau v i j) k = i := mark_value hv h1 hij (by omega) hk hvj (by rw [hvi]; omega)
  have hgi : ev (tau v i j) i = k := by
    have := ev_invol hg (a := k) (by omega) hk
    rw [hgk] at this
    exact this
  have hvc : ev v c = i := by
    have := ev_invol hv (a := i) h1 (by omega)
    rw [hvi] at this
    exact this
  have hvk : ev v k = j := by
    have := ev_invol hv (a := j) (by omega) hjN
    rw [hvj] at this
    exact this
  have hoff : ∀ r, 1 ≤ r → r ≤ N → r ≠ i → r ≠ j → r ≠ c → r ≠ k →
      ev (tau v i j) r = ev v r := by
    intro r hr1 hrN a b d e
    exact tau_ev_off hv hr1 hrN a b (by rw [hvi]; exact d) (by rw [hvj]; exact e)
  by_cases h : c < i
  · rw [if_pos h] at hgj
    have hc1 := (ev_range hv h1 (by omega)).1
    rw [hvi] at hc1
    have key := four_aux (N := N) h1 hij hjk hcj h hc1 hgi hgj (hgc2 h) hgk hvi hvc hvj hvk hoff q p hp
    split_ifs at key <;> omega
  · rw [if_neg h] at hgj
    have key := five_aux (N := N) h1 hij hjk hcj (by omega) hgi hgj hgc hgk hvi hvc hvj hvk hoff q p hp
    split_ifs at key <;> omega

#print axioms low_rank
#print axioms tau_low
end IG
