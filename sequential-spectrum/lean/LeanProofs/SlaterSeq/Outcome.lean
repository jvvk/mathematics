/-
One choice of the random edges with all the properties used in the proof of the theorem.
-/
import LeanProofs.SlaterSeq.Small
import LeanProofs.SlaterSeq.Connect

namespace SlaterSeq

open Finset Classical

/-- For large `q` some choice of the random edges is connected, and every successful labelling is the
identity on `X` and `y ↦ y - u` on `Y`, apart from vertices of `Y` with numbers at most `W`. -/
theorem exists_outcome {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g W : ℤ), Good X Y H U N g q c C →
      0 ≤ W → (W : ℝ) ≤ C → (∀ u ∈ U, ∀ u' ∈ U, u - u' ≤ W) →
      ∃ ω : Outcome X Y H N, Conn ω ∧ ∀ f k, Success X Y H N f k ω →
        ∃ u ∈ U, (∀ x ∈ X, f x = x) ∧ ∀ y ∈ Y, f y = y - u ∨ f y ≤ W := by
  obtain ⟨q₁, h₁⟩ := near_affine hc hc1 hC
  obtain ⟨q₂, h₂⟩ := large_error hc hC
  obtain ⟨q₃, h₃⟩ := shape_random hc hc1 hC
  obtain ⟨q₄, h₄⟩ := small_random hc hc1 hC
  obtain ⟨q₅, h₅⟩ := conn_random hc hc1 hC
  refine ⟨max q₁ (max q₂ (max q₃ (max q₄ q₅))), fun q hq X Y H U N g W h hW0 hWC hWU ↦ ?_⟩
  simp only [max_le_iff] at hq
  obtain ⟨g1, g2, g3, g4, g5⟩ := hq
  have e2 := h₂ q g2 X Y H U N g h
  have e3 := h₃ q g3 X Y H U N g h
  have e4 := h₄ q g4 X Y H U N g W h hW0 hWC hWU
  have e5 := h₅ q g5 X Y H U N g h
  have hne : ∀ d : slots H N, Nonempty (row X Y d) := fun d ↦
    (h.row_pos d (mem_sdiff.1 d.2).1 (mem_sdiff.1 d.2).2).coe_sort
  set B₂ : Finset (Outcome X Y H N) := {ω | ∃ f k, Success X Y H N f k ω ∧
        (q : ℝ) ^ 19 < err X Y (slots H N) f}
  set B₃ : Finset (Outcome X Y H N) := {ω | ∃ f k a b b', Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f a b b') : ℝ) + #(Y ∩ bad X Y f a b b') ≤ C / c * (q : ℝ) ^ 17 ∧
        ¬(a = 1 ∧ b = 0 ∧ -b' ∈ U)}
  set B₄ : Finset (Outcome X Y H N) := {ω | ∃ f k u, u ∈ U ∧ Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f 1 0 (-u)) : ℝ) + #(Y ∩ bad X Y f 1 0 (-u)) ≤ C / c * (q : ℝ) ^ 17 ∧
        (big X W f (bad X Y f 1 0 (-u))).Nonempty}
  set B₅ : Finset (Outcome X Y H N) := {ω | ¬Conn ω}
  have hpos : (0 : ℝ) < Fintype.card (Outcome X Y H N) := by exact_mod_cast Fintype.card_pos
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)) := by
    by_contra! hcon
    have h1 : Fintype.card (Outcome X Y H N) ≤ #B₂ + (#B₃ + (#B₄ + #B₅)) := by
      rw [← card_univ]
      refine (card_le_card fun ω _ ↦ hcon ω).trans ((card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left ((card_union_le _ _).trans ?_) _
      exact Nat.add_le_add_left (card_union_le _ _) _
    have h2 : (Fintype.card (Outcome X Y H N) : ℝ) ≤ #B₂ + (#B₃ + (#B₄ + #B₅)) := by
      exact_mod_cast h1
    linarith
  simp only [mem_union, not_or] at hω
  obtain ⟨n2, n3, n4, n5⟩ := hω
  refine ⟨ω, ?_, fun f k hs ↦ ?_⟩
  · by_contra h6; exact n5 (mem_filter.2 ⟨mem_univ _, h6⟩)
  have herr : err X Y (slots H N) f ≤ (q : ℝ) ^ 19 := by
    by_contra h6; exact n2 (mem_filter.2 ⟨mem_univ _, f, k, hs, not_le.1 h6⟩)
  obtain ⟨a, b, b', M, ha, hA, hM⟩ := h₁ q g1 X Y H U N g f h
    (hs.inj.mono (coe_subset.2 subset_union_left)) (hs.inj.mono (coe_subset.2 subset_union_right)) herr
  have hbM : (#(X ∩ bad X Y f a b b') : ℝ) + #(Y ∩ bad X Y f a b b') ≤ C / c * (q : ℝ) ^ 17 := by
    refine le_trans ?_ hM
    gcongr <;> exact hA.bad_sub
  obtain ⟨rfl, rfl, hu⟩ : a = 1 ∧ b = 0 ∧ -b' ∈ U := by
    by_contra h6; exact n3 (mem_filter.2 ⟨mem_univ _, f, k, a, b, b', hs, hbM, h6⟩)
  have hb : bad X Y f 1 0 b' = bad X Y f 1 0 (- -b') := by rw [neg_neg]
  have hempty : big X W f (bad X Y f 1 0 (- -b')) = ∅ := by
    by_contra h6
    exact n4 (mem_filter.2 ⟨mem_univ _, f, k, -b', hu, hs, by rw [← hb]; exact hbM,
      nonempty_iff_ne_empty.2 h6⟩)
  rw [← hb] at hempty
  have hAff := aff_bad X Y f 1 0 b'
  have hin : ∀ w ∈ bad X Y f 1 0 b', w ∉ X ∧ f w ≤ W := fun w hw ↦ by
    have : w ∉ big X W f (bad X Y f 1 0 b') := by rw [hempty]; exact notMem_empty _
    have h7 : ¬(w ∈ X ∨ W < f w) := fun h8 ↦ this (mem_filter.2 ⟨hw, h8⟩)
    rw [not_or, not_lt] at h7
    exact h7
  refine ⟨-b', hu, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hAff.onX x hx fun hw ↦ (hin x hw).1 hx]; ring
  · by_cases hw : y ∈ bad X Y f 1 0 b'
    · exact .inr (hin y hw).2
    · left; rw [hAff.onY y hy hw]; ring

end SlaterSeq
