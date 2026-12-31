import LeanProofs.ConnectFourTrees.Tree

/-!
# Quick positions

A position with Alice to move is quick if she has already won, can win in one move, or can move
to create two distinct one-move wins (a fork). With targets of four cells, a quick position wins
the strong game when Bob has at most two cells of the board (report, "Quick positions"). If every
target meets Alice's cells, Bob can never win and a Maker-Breaker win is a strong win.
-/

namespace ConnectFourTrees

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Quick, Alice to move. -/
def Quick (H : Finset (Finset V)) (A B : Finset V) : Prop :=
  Complete H A ∨ (∃ x, x ∉ A ∧ x ∉ B ∧ Complete H (insert x A)) ∨
  ∃ x p q, x ∉ A ∧ x ∉ B ∧ p ∉ insert x A ∧ p ∉ B ∧ q ∉ insert x A ∧ q ∉ B ∧ p ≠ q ∧
    Complete H (insert p (insert x A)) ∧ Complete H (insert q (insert x A))

/-- A quick position wins when Bob cannot complete a target with one more cell. -/
theorem Quick.sw {H : Finset (Finset V)} {A B : Finset V} (h : Quick H A B)
    (hbob : ∀ y, ¬ Complete H (insert y B)) : SW H A B := by
  rcases h with hc | ⟨x, hxA, hxB, hc⟩ | ⟨x, p, q, hxA, hxB, hp, hpB, hq, hqB, hpq, hcp, hcq⟩
  · exact .won hc
  · exact .win1 x hxA hxB hc
  · exact SW.fork x p q hxA hxB hp hpB hq hqB hpq hcp hcq (fun y _ _ => hbob y)

/-- On a board `U` whose targets have four cells, Bob with at most two cells of `U` cannot
complete a target with one more. -/
lemma bob_small {H : Finset (Finset V)} {U B : Finset V} (hH : ∀ t ∈ H, t ⊆ U ∧ 4 ≤ t.card)
    (hB : (B ∩ U).card ≤ 2) (y : V) : ¬ Complete H (insert y B) := by
  rintro ⟨t, ht, htB⟩
  obtain ⟨htU, h4⟩ := hH t ht
  have : t ⊆ insert y (B ∩ U) := fun v hv => by
    have := htB hv
    rw [Finset.mem_insert] at this ⊢
    rcases this with h | h
    · exact .inl h
    · exact .inr (Finset.mem_inter.2 ⟨h, htU hv⟩)
  have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  omega

/-- If every target meets Alice's cells, a Maker-Breaker win is a strong win. -/
theorem MB.toSW_of_meet {H : Finset (Finset V)} {A B : Finset V} (h : MB H A B)
    (hd : Disjoint A B) (hmeet : ∀ t ∈ H, ¬ Disjoint t A) : SW H A B := by
  induction h with
  | won hc => exact .won hc
  | win1 x hxA hxB hc => exact .win1 x hxA hxB hc
  | @move A B x hxA hxB hex _ ih =>
      refine .move x hxA hxB hex (fun y hy1 _ => ?_) (fun y hy1 hy2 => ?_)
      · rintro ⟨t, ht, htB⟩
        refine hmeet t ht (Finset.disjoint_left.2 fun v hvt hvA => ?_)
        exact disjoint_left.1 (disj_step hd hxB hy1) (mem_insert_of_mem hvA) (htB hvt)
      · exact ih y hy1 hy2 (disj_step hd hxB hy1) (fun t ht h' =>
          hmeet t ht (disjoint_of_subset_right (subset_insert _ _) h'))

/-! ## Targets of a tree board -/

variable {G : SimpleGraph V}

lemma P4_card {t : Finset V} (ht : t ∈ P4 G) : t.card = 4 := by
  obtain ⟨a, b, c, d, h1, h2, h3, hac, hbd, had, rfl⟩ := mem_P4.1 ht
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h3.ne]
  · simp [hbd, h2.ne]
  · simp [h1.ne, hac, had]

lemma res_P4 {U t : Finset V} (ht : t ∈ res (P4 G) U) : t ⊆ U ∧ 4 ≤ t.card :=
  ⟨(mem_res.1 ht).2, (P4_card (mem_res.1 ht).1).ge⟩

end ConnectFourTrees
