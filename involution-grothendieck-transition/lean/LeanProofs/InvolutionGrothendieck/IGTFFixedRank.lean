import LeanProofs.InvolutionGrothendieck.IGArcMove
import LeanProofs.InvolutionGrothendieck.IGRankMoves

set_option maxHeartbeats 4000000

namespace IG
open IGF

theorem tau_left_aux {y : Inv} {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (ea : ev y a = b) (eb : ev y b = a) (ec : ev y c = c) :
    tau y a c = upd y [(a, c), (c, a), (b, b)] := by
  have hd : [a, c, b, c].dedup = [a, b, c] := by
    rw [List.dedup_cons_of_notMem (by simp <;> omega),
      List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_notMem (by simp <;> omega)]
    simp
  have hs : ([a, b, c] : List ℕ).insertionSort (· ≤ ·) = [a, b, c] := by
    simp [List.insertionSort, List.orderedInsert, hbc.le, hab.le,
      (show a ≤ c by omega)]
  have hsort : ([a, c, ev y a, ev y c].dedup).insertionSort (· ≤ ·) = [a, b, c] := by
    rw [ea, ec, hd]; exact hs
  unfold tau
  rw [hsort]
  simp [ea, eb, ec]

theorem fixed_rank {N j i : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ N) (hfix : ev v j = j) (hlt : ev v i < j) :
    ev (tau v i j) j = min i (ev v i) ∧ ∀ p q, p ≤ N →
      (crk (tau v i j) p q ≠ crk v p q ↔
        (i ≤ p ∧ p < j ∧ ev v i ≤ q ∧ q < j) ∨ (ev v i ≤ p ∧ p < j ∧ i ≤ q ∧ q < j)) := by
  have hr := ev_range hv hi (by omega)
  have hinv := ev_invol hv hi (by omega : i ≤ N)
  rcases lt_trichotomy i (ev v i) with h | h | h
  · have ht := tau_left_aux (y := v) (a := i) (b := ev v i) (c := j) h hlt rfl hinv hfix
    obtain ⟨_, ha, hc, hb, ho⟩ := arc_core hv hi h hlt hj rfl hinv hfix
    refine ⟨?_, ?_⟩
    · rw [ht, hc]; omega
    · intro p q hp
      have := bounded_rect_case2 N v (upd v [(i, j), (j, i), (ev v i, ev v i)]) h hlt hi
        rfl hinv hfix ha hb hc (fun s h1 h2 h3 h4 h5 => ho s h1 h2 h3 h4 h5) p q hp
      rw [ht]
      split_ifs at this <;> omega
  · have hi' : ev v i = i := h.symm
    have ht := tau_eq_pairUp hij hi' hfix
    have hgi : ev (tau v i j) i = j := by
      rw [ht, ev_pairUp hv hij.ne hi (by omega)]; simp
    have hgj : ev (tau v i j) j = i := by
      rw [ht, ev_pairUp hv hij.ne (by omega) hj, if_neg (by omega), if_pos rfl]
    have ho : ∀ s, 1 ≤ s → s ≤ N → s ≠ i → s ≠ j → ev (tau v i j) s = ev v s := by
      intro s h1 h2 hs1 hs2
      rw [ht, ev_pairUp hv hij.ne h1 h2]; simp [hs1, hs2]
    refine ⟨?_, ?_⟩
    · rw [hgj]; omega
    · intro p q hp
      have := bounded_rect_case1 N v (tau v i j) hij hi hi' hfix hgi hgj ho p q hp
      split_ifs at this <;> omega
  · have ht := arc_tau3 (y := v) (a := ev v i) (b := i) (c := j) h hij hinv rfl hfix

    obtain ⟨_, ha, hc, hb, ho⟩ := arc_core hv hr.1 h hij hj hinv rfl hfix
    refine ⟨?_, ?_⟩
    · rw [ht, hc]; omega
    · intro p q hp
      have := bounded_rect_case2 N v (upd v [(ev v i, j), (j, ev v i), (i, i)]) h hij hr.1
        hinv rfl hfix ha hb hc ho p q hp
      rw [ht]
      split_ifs at this <;> omega

#print axioms fixed_rank
end IG
