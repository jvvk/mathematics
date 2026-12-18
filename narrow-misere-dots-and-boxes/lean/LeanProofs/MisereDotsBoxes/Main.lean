import LeanProofs.MisereDotsBoxes.Strategy

/-!
# Theorem 1 and its corollary

`theorem1`: on the `1 × n` board, the first player can make sure she completes at most
`⌊(n-1)/4⌋` boxes, whatever the second player does. The strategy is Section 3's: move 1 is `v_2`
(`v_1` when `n = 2, 3`; for `n ≤ 1` play starts in Phase II), then the rules of `Strategy.lean`.

`corollary_three`: for `n = 4, 7, 8` and every `n ≥ 10` she completes fewer than `⌊(n-1)/3⌋`, so
P2 cannot force the `⌊(n-1)/3⌋` of Collette, Demaine, Demaine and Langerman; these are exactly the
`n` with `⌊(n-1)/4⌋ < ⌊(n-1)/3⌋` (`floor_four_lt_floor_three_iff`).
`corollary_margin`: she wins the misère game by at least `n - 2⌊(n-1)/4⌋` boxes.
-/

namespace MisereDotsBoxes

open Edge Finset

theorem Guar.mono {n : ℕ} {g g' : St → Prop} (h : ∀ st, g st → g' st) {st : St}
    (hg : Guar n g st) : Guar n g' st := by
  induction hg with
  | done st hf hgs => exact Guar.done st hf (h st hgs)
  | p1 st e hp he hD _ ih => exact Guar.p1 st e hp he hD ih
  | p2 st hp hf _ ih => exact Guar.p2 st hp hf ih

/-- A goal can be weakened along an invariant of play. -/
theorem Guar.mono_inv {n : ℕ} {g g' : St → Prop} (I : St → Prop)
    (hI : ∀ st e, I st → e ∈ allEdges n → e ∉ st.D → I (play n st e))
    (h : ∀ st, I st → allEdges n ⊆ st.D → g st → g' st) {st : St} (hg : Guar n g st)
    (hst : I st) : Guar n g' st := by
  induction hg with
  | done st hf hgs => exact Guar.done st hf (h st hst hf hgs)
  | p1 st e hp he hD _ ih => exact Guar.p1 st e hp he hD (ih (hI st e hst he hD))
  | p2 st hp hf _ ih => exact Guar.p2 st hp hf (fun e he hD => ih e he hD (hI st e hst he hD))

lemma ulist_empty (n : ℕ) : ulist n ∅ = List.replicate (n - 1) true := by
  apply List.ext_getElem <;> simp [ulist]

lemma cc_empty (n : ℕ) : cc n ∅ = 0 := by
  simp [cc, Complete]

lemma par_start (n : ℕ) : Par n start := by
  simp [Par, start, cc_empty, card_allEdges]; omega

/-- The potential after move 1 is `⌊(n-1)/4⌋` (Section 4, before Lemma 5). -/
lemma phi_after_first_move (n : ℕ) (hn : 2 ≤ n) :
    Phi n (insert (vert (if 4 ≤ n then 2 else 1)) ∅) = (n - 1) / 4 := by
  have hpend : pend n (insert (vert (if 4 ≤ n then 2 else 1)) ∅) = 0 := by
    unfold pend; rw [card_eq_zero, filter_eq_empty_iff]
    intro b _ hp; have := hp.2.2.1; simp [hz] at this
  have hx1 : 1 ≤ (if 4 ≤ n then 2 else 1) := by split_ifs <;> omega
  have hxn : (if 4 ≤ n then 2 else 1) < n := by split_ifs <;> omega
  unfold Phi Q runs
  rw [hpend, ulist_insert_int ∅ hx1 hxn, ulist_empty]
  split_ifs with h4
  · rw [show n - 1 = n - 3 + 2 by omega]
    simp only [List.replicate_succ, show 2 - 1 = 1 by rfl, List.set_cons_succ, List.set_cons_zero,
      runPairs_cons]
    simp [(runPairs_replicate (n - 3)).1]
    omega
  · rw [show n - 1 = n - 2 + 1 by omega]
    simp only [List.replicate_succ, show 1 - 1 = 0 by rfl, List.set_cons_zero, runPairs_cons]
    simp [(runPairs_replicate (n - 2)).1]
    omega

/-- **Theorem 1.** For every `n`, P1 has a strategy for `1 × n` Dots-and-Boxes that completes at
most `⌊(n-1)/4⌋` boxes, whatever P2 does. -/
theorem theorem1 (n : ℕ) : Guar n (fun st : St => st.s1 ≤ (n - 1) / 4) start := by
  by_cases hn : n ≤ 1
  · refine phase2 n _ _ (fun _ h => h) _ start rfl (by simp [start]) (par_start n) ?_
      (by simp [start])
    intro j h1 h2; omega
  · -- move 1
    set x := if 4 ≤ n then 2 else 1 with hxdef
    have hx1 : 1 ≤ x := by simp only [x]; split_ifs <;> omega
    have hxn : x < n := by simp only [x]; split_ifs <;> omega
    have hxe : vert x ∈ allEdges n := by simp; omega
    have hx0 : vert x ∉ start.D := by simp [start]
    have h0 : newBoxes n ∅ (vert x) = 0 := by
      apply newBoxes_eq_zero
      intro b _ h; have := h.1.2.2.1; simp at this
    refine Guar.p1 _ _ rfl hxe hx0 (good_guar n _ _ _ rfl ⟨?_, ?_, ?_, ?_, ?_⟩)
    · simp [play, h0, start]
    · simp only [play, start]; exact insert_subset hxe (empty_subset _)
    · exact par_play (par_start n) hxe hx0 (by simp [start, h0])
    · intro b _
      have : hz (play n start (vert x)).D b = 0 := by simp [play, start, hz]
      refine ⟨fun h => by omega, fun h => by omega⟩
    · have := phi_after_first_move n (by omega)
      simp only [play, h0, start, ↓reduceIte]
      rw [← hxdef] at this
      omega

/-- The corollary needs only `⌊(n-1)/4⌋ < ⌊(n-1)/3⌋`, which holds exactly for these `n`. -/
lemma floor_four_lt_floor_three_iff (n : ℕ) :
    (n - 1) / 4 < (n - 1) / 3 ↔ n = 4 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n := by
  omega

/-- **Corollary 2**, first part: P2 cannot force P1 to complete `⌊(n-1)/3⌋` boxes when `n = 4, 7, 8`
or `n ≥ 10`; P1 can keep below it. -/
theorem corollary_three (n : ℕ) (hn : n = 4 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n) :
    Guar n (fun st : St => st.s1 < (n - 1) / 3) start :=
  Guar.mono (fun _ h => lt_of_le_of_lt h ((floor_four_lt_floor_three_iff n).2 hn)) (theorem1 n)

lemma cc_full {n : ℕ} {D : Finset Edge} (h : allEdges n ⊆ D) : cc n D = n := by
  unfold cc
  rw [filter_true_of_mem, card_range]
  intro b hb
  simp only [mem_range] at hb
  exact ⟨h (by simp; omega), h (by simp; omega), h (by simp; omega), h (by simp; omega)⟩

/-- **Corollary 2**, second part: in misère play P1 wins by at least `n - 2⌊(n-1)/4⌋` boxes. -/
theorem corollary_margin (n : ℕ) :
    Guar n (fun st : St => (n : ℤ) - 2 * ((n - 1) / 4 : ℕ) ≤ (st.s2 : ℤ) - st.s1) start := by
  apply Guar.mono_inv (fun st : St => st.s1 + st.s2 = cc n st.D) _ _ (theorem1 n)
  · simp [start, cc_empty]
  · intro st e hst _ _
    simp only [play, cc_insert]
    cases st.p1 <;> simp <;> omega
  · intro st hst hfull hs1
    rw [cc_full hfull] at hst
    omega

end MisereDotsBoxes
