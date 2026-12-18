import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTop
import LeanProofs.InvolutionGrothendieck.IGPair

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem arc_ev_upd (z : Inv) (p : List (ℕ × ℕ)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ z.length) :
    ev (upd z p) i = (match lk i p with | some v => v | none => ev z i) := by
  exact ev_upd h1 h2

theorem arc_upd_length (z : Inv) (p : List (ℕ × ℕ)) : (upd z p).length = z.length := by
  simp [upd]

theorem arc_ev_upd3 (z : Inv) {a b c i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ z.length) :
    ev (upd z [(a, c), (c, a), (b, b)]) i =
      if i = a then c else if i = c then a else if i = b then b else ev z i := by
  rw [arc_ev_upd z _ h1 h2]
  by_cases ha : i = a
  · subst ha; simp [lk]
  have ha' : a ≠ i := fun h => ha h.symm
  by_cases hc : i = c
  · subst hc; simp [lk, ha, ha']
  have hc' : c ≠ i := fun h => hc h.symm
  by_cases hb : i = b
  · subst hb; simp [lk, ha, ha', hc, hc']
  have hb' : b ≠ i := fun h => hb h.symm
  simp [lk, ha, ha', hc, hc', hb, hb']

theorem arc_tau3 {y : Inv} {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (ea : ev y a = b) (eb : ev y b = a) (ec : ev y c = c) :
    tau y b c = upd y [(a, c), (c, a), (b, b)] := by
  have hd : [b, c, a, c].dedup = [b, a, c] := by
    rw [List.dedup_cons_of_notMem (by simp <;> omega),
      List.dedup_cons_of_mem (by simp),
      List.dedup_cons_of_notMem (by simp <;> omega)]
    simp
  have hs : ([b, a, c] : List ℕ).insertionSort (· ≤ ·) = [a, b, c] := by
    simp [List.insertionSort, List.orderedInsert, hbc.le, not_le.2 hab,
      (show a ≤ c by omega)]
  have hsort : ([b, c, ev y b, ev y c].dedup).insertionSort (· ≤ ·) = [a, b, c] := by
    rw [eb, ec, hd]; exact hs
  unfold tau
  rw [hsort]
  simp [ea, eb, ec]

theorem arc_core {N a b c : ℕ} {y : Inv} (hy : y ∈ allInvs N) (ha1 : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcN : c ≤ N) (ea : ev y a = b) (eb : ev y b = a) (ec : ev y c = c) :
    upd y [(a, c), (c, a), (b, b)] ∈ allInvs N ∧
    ev (upd y [(a, c), (c, a), (b, b)]) a = c ∧
    ev (upd y [(a, c), (c, a), (b, b)]) c = a ∧
    ev (upd y [(a, c), (c, a), (b, b)]) b = b ∧
    ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → i ≠ c →
      ev (upd y [(a, c), (c, a), (b, b)]) i = ev y i := by
  have hl : y.length = N := mem_allInvs_length hy
  have key : ∀ i, 1 ≤ i → i ≤ N → ev (upd y [(a, c), (c, a), (b, b)]) i =
      (if i = a then c else if i = c then a else if i = b then b else ev y i) :=
    fun i h1 h2 => arc_ev_upd3 y h1 (by omega)
  have va : ev (upd y [(a, c), (c, a), (b, b)]) a = c := by
    rw [key a (by omega) (by omega)]; simp
  have vc : ev (upd y [(a, c), (c, a), (b, b)]) c = a := by
    rw [key c (by omega) (by omega)]; simp [show c ≠ a by omega]
  have vb : ev (upd y [(a, c), (c, a), (b, b)]) b = b := by
    rw [key b (by omega) (by omega)]; simp [show b ≠ a by omega, show b ≠ c by omega]
  have vo : ∀ i, 1 ≤ i → i ≤ N → i ≠ a → i ≠ b → i ≠ c →
      ev (upd y [(a, c), (c, a), (b, b)]) i = ev y i := by
    intro i h1 h2 h3 h4 h5
    rw [key i h1 h2]; simp [h3, h4, h5]
  refine ⟨?_, va, vc, vb, vo⟩
  refine mem_allInvs_of (by simp [upd, hl]) ?_ ?_
  · intro i h1 h2
    rw [key i h1 h2]
    split_ifs <;> first | omega | exact ev_range hy h1 h2
  · intro i h1 h2
    by_cases hia : i = a
    · rw [hia, va, vc]
    by_cases hib : i = b
    · rw [hib, vb, vb]
    by_cases hic : i = c
    · rw [hic, vc, va]
    have m := ev_invol hy h1 h2
    have rg := ev_range hy h1 h2
    rw [vo i h1 h2 hia hib hic]
    rw [vo (ev y i) rg.1 rg.2 ?_ ?_ ?_]
    · exact m
    · intro h
      have m' := m
      rw [h, ea] at m'
      exact hib m'.symm
    · intro h
      have m' := m
      rw [h, eb] at m'
      exact hia m'.symm
    · intro h
      have m' := m
      rw [h, ec] at m'
      exact hic m'.symm

theorem arc_move {n N c j : ℕ} {y : Inv} (hw : WForm n N c y) (hj1 : 1 ≤ j) (hjc : j ≤ c) :
    tau y (n + 1 - j) (n + 1) ∈ allInvs N ∧
    ev (tau y (n + 1 - j) (n + 1)) j = n + 1 ∧
    ev (tau y (n + 1 - j) (n + 1)) (n + 1) = j ∧
    ev (tau y (n + 1 - j) (n + 1)) (n + 1 - j) = n + 1 - j ∧
    ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ n + 1 - j → i ≠ n + 1 →
      ev (tau y (n + 1 - j) (n + 1)) i = ev y i := by
  have hn := hw.2.1
  have h2c := hw.2.2.1
  have ea : ev y j = n + 1 - j := by
    have := hw.2.2.2 j hj1 (by omega)
    rw [if_pos (by omega), if_pos (by omega)] at this
    exact this
  have eb : ev y (n + 1 - j) = j := by
    have := hw.2.2.2 (n + 1 - j) (by omega) (by omega)
    rw [if_pos (by omega), if_pos (by omega)] at this
    omega
  have ec : ev y (n + 1) = n + 1 := by
    have := hw.2.2.2 (n + 1) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    exact this
  rw [arc_tau3 (by omega) (by omega) ea eb ec]
  exact arc_core hw.1 hj1 (by omega) (by omega) (by omega) ea eb ec

#print axioms arc_ev_upd
#print axioms arc_ev_upd3
#print axioms arc_tau3
#print axioms arc_core
#print axioms arc_move

end IG
