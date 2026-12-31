import Mathlib

/-!
# Connect Four on trees: positional games on a finite board

Abstract facts about two positional games on a finite set of cells `V` with a family `H` of
targets (finite sets of cells).

* `MB H A B`: Maker, owning `A` and to move, wins the Maker-Breaker game against Breaker, who owns
  `B`: Maker wins by owning a whole target; Breaker only blocks.
* `SW H A B`: the player to move, owning `A`, wins the strong game against an opponent owning `B`:
  the first to own a whole target wins, and a full board without a winner is a draw.

A game on a sub-board `U` is the same game with the cells outside `U` already given to the
opponent and the targets restricted to those inside `U` (`res`).

The facts here are the game facts of the proof (Codex round 3 report, section "Game facts"):
monotonicity (extra own stones and opponent passes cannot hurt), the unfolding of a Breaker win,
and the Breaker invariant principle.
-/

namespace ConnectFourTrees

open Finset

variable {V : Type*} [DecidableEq V]

/-- Some target lies inside `A`. -/
def Complete (H : Finset (Finset V)) (A : Finset V) : Prop := ∃ t ∈ H, t ⊆ A

lemma Complete.mono {H : Finset (Finset V)} {A A' : Finset V} (h : Complete H A)
    (hA : A ⊆ A') : Complete H A' := by
  obtain ⟨t, ht, htA⟩ := h
  exact ⟨t, ht, htA.trans hA⟩

/-- The targets inside `U`. -/
def res (H : Finset (Finset V)) (U : Finset V) : Finset (Finset V) := H.filter (· ⊆ U)

lemma mem_res {H : Finset (Finset V)} {U t : Finset V} : t ∈ res H U ↔ t ∈ H ∧ t ⊆ U := by
  simp [res]

/-- Maker-Breaker game, Maker to move. -/
inductive MB (H : Finset (Finset V)) : Finset V → Finset V → Prop
  | won {A B : Finset V} : Complete H A → MB H A B
  | win1 {A B : Finset V} (x : V) : x ∉ A → x ∉ B → Complete H (insert x A) → MB H A B
  | move {A B : Finset V} (x : V) : x ∉ A → x ∉ B → (∃ y, y ∉ insert x A ∧ y ∉ B) →
      (∀ y, y ∉ insert x A → y ∉ B → MB H (insert x A) (insert y B)) → MB H A B

/-- Strong game, the player owning `A` to move. -/
inductive SW (H : Finset (Finset V)) : Finset V → Finset V → Prop
  | won {A B : Finset V} : Complete H A → SW H A B
  | win1 {A B : Finset V} (x : V) : x ∉ A → x ∉ B → Complete H (insert x A) → SW H A B
  | move {A B : Finset V} (x : V) : x ∉ A → x ∉ B → (∃ y, y ∉ insert x A ∧ y ∉ B) →
      (∀ y, y ∉ insert x A → y ∉ B → ¬ Complete H (insert y B)) →
      (∀ y, y ∉ insert x A → y ∉ B → SW H (insert x A) (insert y B)) → SW H A B

lemma disj_step {A B : Finset V} {x y : V} (hd : Disjoint A B) (hxB : x ∉ B)
    (hy : y ∉ insert x A) : Disjoint (insert x A) (insert y B) := by
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
  simp only [Finset.mem_insert, not_or] at hy ⊢
  exact ⟨⟨fun h => hy.1 h.symm, hxB⟩, hy.2, hd⟩

/-- A Maker win leaves some target disjoint from Breaker's cells. -/
theorem MB.live {H : Finset (Finset V)} {A B : Finset V} (h : MB H A B) (hd : Disjoint A B) :
    ∃ t ∈ H, Disjoint t B := by
  induction h with
  | won hc =>
      obtain ⟨t, ht, htA⟩ := hc
      exact ⟨t, ht, disjoint_of_subset_left htA hd⟩
  | win1 x _ hxB hc =>
      obtain ⟨t, ht, htA⟩ := hc
      exact ⟨t, ht, disjoint_of_subset_left htA (Finset.disjoint_insert_left.2 ⟨hxB, hd⟩)⟩
  | @move A B x _ hxB hex _ ih =>
      obtain ⟨y, hy1, hy2⟩ := hex
      obtain ⟨t, ht, htd⟩ := ih y hy1 hy2 (disj_step hd hxB hy1)
      exact ⟨t, ht, disjoint_of_subset_right (subset_insert _ _) htd⟩

theorem SW.live {H : Finset (Finset V)} {A B : Finset V} (h : SW H A B) (hd : Disjoint A B) :
    ∃ t ∈ H, Disjoint t B := by
  induction h with
  | won hc =>
      obtain ⟨t, ht, htA⟩ := hc
      exact ⟨t, ht, disjoint_of_subset_left htA hd⟩
  | win1 x _ hxB hc =>
      obtain ⟨t, ht, htA⟩ := hc
      exact ⟨t, ht, disjoint_of_subset_left htA (Finset.disjoint_insert_left.2 ⟨hxB, hd⟩)⟩
  | @move A B x _ hxB hex _ _ ih =>
      obtain ⟨y, hy1, hy2⟩ := hex
      obtain ⟨t, ht, htd⟩ := ih y hy1 hy2 (disj_step hd hxB hy1)
      exact ⟨t, ht, disjoint_of_subset_right (subset_insert _ _) htd⟩

/-- Monotonicity: more Maker cells and fewer Breaker cells keep a Maker win. This contains
"extra own stones cannot hurt" and "opponent passes are harmless". -/
theorem MB.mono {H : Finset (Finset V)} {A B : Finset V} (h : MB H A B) (hd : Disjoint A B)
    (A' B' : Finset V) (hd' : Disjoint A' B') (hA : A ⊆ A') (hB : B' ⊆ B) : MB H A' B' := by
  induction h generalizing A' B' with
  | won hc => exact .won (hc.mono hA)
  | win1 x _ hxB hc =>
      by_cases hx : x ∈ A'
      · exact .won (hc.mono (insert_subset hx hA))
      · exact .win1 x hx (fun h => hxB (hB h)) (hc.mono (insert_subset_insert x hA))
  | @move A B x _ hxB hex hall ih =>
      obtain ⟨y0, hy01, hy02⟩ := hex
      have hd0 := disj_step hd hxB hy01
      by_cases hx : x ∈ A'
      · exact ih y0 hy01 hy02 hd0 A' B' hd' (insert_subset hx hA)
          (hB.trans (subset_insert _ _))
      · have hxB' : x ∉ B' := fun h => hxB (hB h)
        by_cases hfree : ∃ y, y ∉ insert x A' ∧ y ∉ B'
        · refine .move x hx hxB' hfree (fun y hy1 hy2 => ?_)
          have hdy := disj_step hd' hxB' hy1
          by_cases hyB : y ∈ B
          · exact ih y0 hy01 hy02 hd0 _ _ hdy (insert_subset_insert x hA)
              ((insert_subset hyB hB).trans (subset_insert _ _))
          · have hy1' : y ∉ insert x A := fun h => hy1 (insert_subset_insert x hA h)
            exact ih y hy1' hyB (disj_step hd hxB hy1') _ _ hdy (insert_subset_insert x hA)
              (insert_subset_insert y hB)
        · push Not at hfree
          obtain ⟨t, ht, htd⟩ := (hall y0 hy01 hy02).live hd0
          refine .win1 x hx hxB' ⟨t, ht, fun v hv => ?_⟩
          by_contra hvA
          exact disjoint_left.1 htd hv (mem_insert_of_mem (hB (hfree v hvA)))

/-- Monotonicity for the strong game. -/
theorem SW.mono {H : Finset (Finset V)} {A B : Finset V} (h : SW H A B) (hd : Disjoint A B)
    (A' B' : Finset V) (hd' : Disjoint A' B') (hA : A ⊆ A') (hB : B' ⊆ B) : SW H A' B' := by
  induction h generalizing A' B' with
  | won hc => exact .won (hc.mono hA)
  | win1 x _ hxB hc =>
      by_cases hx : x ∈ A'
      · exact .won (hc.mono (insert_subset hx hA))
      · exact .win1 x hx (fun h => hxB (hB h)) (hc.mono (insert_subset_insert x hA))
  | @move A B x _ hxB hex hnc hall ih =>
      obtain ⟨y0, hy01, hy02⟩ := hex
      have hd0 := disj_step hd hxB hy01
      by_cases hx : x ∈ A'
      · exact ih y0 hy01 hy02 hd0 A' B' hd' (insert_subset hx hA)
          (hB.trans (subset_insert _ _))
      · have hxB' : x ∉ B' := fun h => hxB (hB h)
        by_cases hfree : ∃ y, y ∉ insert x A' ∧ y ∉ B'
        · refine .move x hx hxB' hfree (fun y hy1 hy2 => ?_) (fun y hy1 hy2 => ?_)
          · by_cases hyB : y ∈ B
            · exact fun hc => hnc y0 hy01 hy02
                (hc.mono ((insert_subset hyB hB).trans (subset_insert _ _)))
            · have hy1' : y ∉ insert x A := fun h => hy1 (insert_subset_insert x hA h)
              exact fun hc => hnc y hy1' hyB (hc.mono (insert_subset_insert y hB))
          · have hdy := disj_step hd' hxB' hy1
            by_cases hyB : y ∈ B
            · exact ih y0 hy01 hy02 hd0 _ _ hdy (insert_subset_insert x hA)
                ((insert_subset hyB hB).trans (subset_insert _ _))
            · have hy1' : y ∉ insert x A := fun h => hy1 (insert_subset_insert x hA h)
              exact ih y hy1' hyB (disj_step hd hxB hy1') _ _ hdy (insert_subset_insert x hA)
                (insert_subset_insert y hB)
        · push Not at hfree
          obtain ⟨t, ht, htd⟩ := (hall y0 hy01 hy02).live hd0
          refine .win1 x hx hxB' ⟨t, ht, fun v hv => ?_⟩
          by_contra hvA
          exact disjoint_left.1 htd hv (mem_insert_of_mem (hB (hfree v hvA)))

/-- A strong win is a Maker-Breaker win. -/
theorem SW.toMB {H : Finset (Finset V)} {A B : Finset V} (h : SW H A B) : MB H A B := by
  induction h with
  | won hc => exact .won hc
  | win1 x hxA hxB hc => exact .win1 x hxA hxB hc
  | move x hxA hxB hex _ _ ih => exact .move x hxA hxB hex ih

theorem MB.not_complete {H : Finset (Finset V)} {A B : Finset V} (h : ¬ MB H A B) :
    ¬ Complete H A := fun hc => h (.won hc)

/-- Unfolding a Breaker win (Maker to move): every Maker move fails to complete a target, and
Breaker has a reply keeping the win whenever a cell is free. -/
theorem MB.unfold {H : Finset (Finset V)} {A B : Finset V} (h : ¬ MB H A B) (x : V)
    (hxA : x ∉ A) (hxB : x ∉ B) :
    ¬ Complete H (insert x A) ∧ ((∃ y, y ∉ insert x A ∧ y ∉ B) →
      ∃ y, y ∉ insert x A ∧ y ∉ B ∧ ¬ MB H (insert x A) (insert y B)) := by
  refine ⟨fun hc => h (.win1 x hxA hxB hc), fun hex => ?_⟩
  by_contra hne
  push Not at hne
  exact h (.move x hxA hxB hex hne)

/-- Breaker invariant principle: a property that excludes completed Maker sets and that Breaker
can restore after every Maker move gives a Breaker win. -/
theorem not_MB_of_inv {H : Finset (Finset V)} (P : Finset V → Finset V → Prop)
    (h1 : ∀ A B, P A B → ¬ Complete H A)
    (h2 : ∀ A B, P A B → ∀ x, x ∉ A → x ∉ B → ¬ Complete H (insert x A) ∧
      ((∃ y, y ∉ insert x A ∧ y ∉ B) → ∃ y, y ∉ insert x A ∧ y ∉ B ∧ P (insert x A) (insert y B)))
    {A B : Finset V} (hP : P A B) : ¬ MB H A B := by
  intro h
  induction h with
  | won hc => exact h1 _ _ hP hc
  | win1 x hxA hxB hc => exact (h2 _ _ hP x hxA hxB).1 hc
  | move x hxA hxB hex _ ih =>
      obtain ⟨y, hy1, hy2, hy⟩ := (h2 _ _ hP x hxA hxB).2 hex
      exact ih y hy1 hy2 hy

/-- With no free cell, Maker wins only if already complete. -/
theorem not_MB_of_full {H : Finset (Finset V)} {A B : Finset V} (hfull : ∀ v, v ∈ A ∨ v ∈ B)
    (hc : ¬ Complete H A) : ¬ MB H A B := by
  intro h
  cases h with
  | won h => exact hc h
  | win1 x hxA hxB _ => rcases hfull x with h | h <;> contradiction
  | move x hxA hxB _ _ => rcases hfull x with h | h <;> contradiction


/-- Inversion of a strong win. -/
theorem SW.inv {H : Finset (Finset V)} {A B : Finset V} (h : SW H A B) :
    Complete H A ∨ (∃ x, x ∉ A ∧ x ∉ B ∧ Complete H (insert x A)) ∨
    (∃ x, x ∉ A ∧ x ∉ B ∧ (∃ y, y ∉ insert x A ∧ y ∉ B) ∧
      (∀ y, y ∉ insert x A → y ∉ B → ¬ Complete H (insert y B)) ∧
      (∀ y, y ∉ insert x A → y ∉ B → SW H (insert x A) (insert y B))) := by
  cases h with
  | won hc => exact .inl hc
  | win1 x hxA hxB hc => exact .inr (.inl ⟨x, hxA, hxB, hc⟩)
  | move x hxA hxB hex hnc hall => exact .inr (.inr ⟨x, hxA, hxB, hex, hnc, hall⟩)

lemma Complete.of_res {H : Finset (Finset V)} {U A : Finset V} (h : Complete (res H U) A) :
    Complete H A := by
  obtain ⟨t, ht, htA⟩ := h
  exact ⟨t, (mem_res.1 ht).1, htA⟩

/-- Fork: a move creating two distinct one-move wins wins, if the opponent cannot complete a
target with one more cell. -/
theorem SW.fork {H : Finset (Finset V)} {A B : Finset V} (x p q : V) (hxA : x ∉ A) (hxB : x ∉ B)
    (hp : p ∉ insert x A) (hpB : p ∉ B) (hq : q ∉ insert x A) (hqB : q ∉ B) (hpq : p ≠ q)
    (hcp : Complete H (insert p (insert x A))) (hcq : Complete H (insert q (insert x A)))
    (hbob : ∀ y, y ∉ insert x A → y ∉ B → ¬ Complete H (insert y B)) : SW H A B := by
  refine .move x hxA hxB ⟨p, hp, hpB⟩ hbob (fun y hy1 hy2 => ?_)
  by_cases hyp : y = p
  · subst hyp
    exact .win1 q hq (by simp [Finset.mem_insert, Ne.symm hpq, hqB]) hcq
  · exact .win1 p hp (by simp [Finset.mem_insert, Ne.symm hyp, hpB]) hcp

section Fin
variable [Fintype V]

/-- Number of free cells. -/
def nfree (A B : Finset V) : ℕ := (univ.filter fun v => v ∉ A ∧ v ∉ B).card

lemma nfree_lt {A B : Finset V} {x : V} (y : V) (hxA : x ∉ A) (hxB : x ∉ B) :
    nfree (insert x A) (insert y B) < nfree A B := by
  unfold nfree
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [hxA, hxB], by simp⟩
  · intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    exact fun h => ⟨h.1.2, h.2.2⟩

/-! Set bookkeeping for a main part `P` and an outside part `O`. -/

lemma mem_compl_iff' {P : Finset V} {v : V} : v ∈ univ \ P ↔ v ∉ P := by simp

lemma freeP {A B P : Finset V} {x : V} (h1 : x ∉ A ∩ P) (h2 : x ∉ B ∪ (univ \ P)) :
    x ∈ P ∧ x ∉ A ∧ x ∉ B := by
  simp only [Finset.mem_inter, Finset.mem_union, mem_compl_iff', not_and, not_or,
    not_not] at h1 h2
  exact ⟨h2.2, fun h => h1 h h2.2, h2.1⟩

lemma freeO {A B O : Finset V} {z : V} (h1 : z ∉ B ∩ O) (h2 : z ∉ A ∪ (univ \ O)) :
    z ∈ O ∧ z ∉ A ∧ z ∉ B := by
  simp only [Finset.mem_inter, Finset.mem_union, mem_compl_iff', not_and, not_or,
    not_not] at h1 h2
  exact ⟨h2.2, h2.1, fun h => h1 h h2.2⟩

lemma toP {A B P : Finset V} {x : V} (hP : x ∈ P) (hA : x ∉ A) (hB : x ∉ B) :
    x ∉ A ∩ P ∧ x ∉ B ∪ (univ \ P) := by
  simp [hP, hA, hB]

lemma toO {A B O : Finset V} {z : V} (hO : z ∈ O) (hA : z ∉ A) (hB : z ∉ B) :
    z ∉ B ∩ O ∧ z ∉ A ∪ (univ \ O) := by
  simp [hO, hA, hB]

lemma dP {A B P : Finset V} (h : Disjoint A B) : Disjoint (A ∩ P) (B ∪ (univ \ P)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_union.1 hv2 with h2 | h2
  · exact disjoint_left.1 h (Finset.mem_inter.1 hv1).1 h2
  · exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 hv1).2

lemma dO {A B O : Finset V} (h : Disjoint A B) : Disjoint (B ∩ O) (A ∪ (univ \ O)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_union.1 hv2 with h2 | h2
  · exact disjoint_left.1 h h2 (Finset.mem_inter.1 hv1).1
  · exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 hv1).2

lemma sInsInter {A P : Finset V} {x : V} (hP : x ∈ P) :
    insert x (A ∩ P) ⊆ insert x A ∩ P := by
  intro v; simp only [Finset.mem_insert, Finset.mem_inter]; rintro (rfl | h) <;> tauto

lemma sInter_mono {A P : Finset V} (x : V) : A ∩ P ⊆ insert x A ∩ P := by
  intro v; simp only [Finset.mem_insert, Finset.mem_inter]; tauto

lemma sUnIns {B P : Finset V} (y : V) : insert y B ∪ (univ \ P) ⊆ insert y (B ∪ (univ \ P)) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

lemma sUnOut {B P : Finset V} {y : V} (hy : y ∉ P) : insert y B ∪ (univ \ P) ⊆ B ∪ (univ \ P) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union, mem_compl_iff']
  rintro ((rfl | h) | h) <;> tauto

lemma sInterOut {B O : Finset V} {y : V} (hy : y ∉ O) : insert y B ∩ O ⊆ B ∩ O := by
  intro v; simp only [Finset.mem_insert, Finset.mem_inter]
  rintro ⟨rfl | h, h'⟩ <;> tauto

lemma sInterIns {B O : Finset V} (y : V) : insert y B ∩ O ⊆ insert y (B ∩ O) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_inter]; tauto

lemma sUnMono {A O : Finset V} (x : V) : A ∪ (univ \ O) ⊆ insert x A ∪ (univ \ O) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

lemma sInsUn {A O : Finset V} (z : V) : insert z (A ∪ (univ \ O)) ⊆ insert z A ∪ (univ \ O) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

lemma sInsUnMono {A O : Finset V} (z x : V) :
    insert z (A ∪ (univ \ O)) ⊆ insert z (insert x A ∪ (univ \ O)) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

lemma sInsUnOut {B P : Finset V} {y : V} (y' : V) (hy : y ∉ P) :
    insert y' (insert y B ∪ (univ \ P)) ⊆ insert y' (B ∪ (univ \ P)) :=
  insert_subset_insert y' (sUnOut hy)

/-- Positions of the local-defence game with Alice to move: type 1, after a Bob move in the main
part; type 2, after a Bob move in the outside part. -/
def LD1 (H : Finset (Finset V)) (P O A B : Finset V) : Prop :=
  SW (res H P) (A ∩ P) (B ∪ (univ \ P)) ∧ ¬ MB (res H O) (B ∩ O) (A ∪ (univ \ O))

def LD2 (H : Finset (Finset V)) (P O A B : Finset V) : Prop :=
  ((∃ y, y ∉ A ∩ P ∧ y ∉ B ∪ (univ \ P)) ∧
    ∀ y, y ∉ A ∩ P → y ∉ B ∪ (univ \ P) →
      ¬ Complete (res H P) (insert y (B ∪ (univ \ P))) ∧
      SW (res H P) (A ∩ P) (insert y (B ∪ (univ \ P)))) ∧
  (¬ Complete (res H O) (B ∩ O) ∧ ((∃ z, z ∉ B ∩ O ∧ z ∉ A ∪ (univ \ O)) →
    ∃ z, z ∉ B ∩ O ∧ z ∉ A ∪ (univ \ O) ∧ ¬ MB (res H O) (B ∩ O) (insert z (A ∪ (univ \ O)))))

/-- Hypotheses of the local defence. -/
structure LDHyp (H : Finset (Finset V)) (A0 B0 P O : Finset V) : Prop where
  hPO : Disjoint P O
  hcov : ∀ v, v ∉ A0 → v ∉ B0 → v ∈ P ∨ v ∈ O
  hsep : ∀ t ∈ H, Disjoint t A0 → t ⊆ P ∨ t ⊆ O

lemma LDHyp.bob_safe {H : Finset (Finset V)} {A0 B0 P O : Finset V} (hy : LDHyp H A0 B0 P O)
    (B' : Finset V) (hB' : Disjoint B' A0) (h1 : ¬ Complete (res H P) (B' ∪ (univ \ P)))
    (h2 : ¬ Complete (res H O) (B' ∩ O)) : ¬ Complete H B' := by
  rintro ⟨t, ht, htB⟩
  rcases hy.hsep t ht (disjoint_of_subset_left htB hB') with htP | htO
  · exact h1 ⟨t, mem_res.2 ⟨ht, htP⟩, htB.trans subset_union_left⟩
  · exact h2 ⟨t, mem_res.2 ⟨ht, htO⟩, subset_inter htB htO⟩

lemma LDHyp.notP {H : Finset (Finset V)} {A0 B0 P O : Finset V} (hy : LDHyp H A0 B0 P O) {v : V}
    (h : v ∈ O) : v ∉ P := fun hp => disjoint_left.1 hy.hPO hp h

lemma LDHyp.notO {H : Finset (Finset V)} {A0 B0 P O : Finset V} (hy : LDHyp H A0 B0 P O) {v : V}
    (h : v ∈ P) : v ∉ O := fun ho => disjoint_left.1 hy.hPO h ho

lemma dBA0 {A B A0 : Finset V} {y : V} (hA0 : A0 ⊆ A) (hAB : Disjoint A B) (hy : y ∉ A) :
    Disjoint (insert y B) A0 := by
  rw [Finset.disjoint_insert_left]
  exact ⟨fun h => hy (hA0 h), disjoint_of_subset_right hA0 hAB.symm⟩

/-- Recursion hypothesis: the claim at every position after one more pair of moves. -/
def LDRec (H : Finset (Finset V)) (P O A B : Finset V) : Prop :=
  ∀ x y, x ∉ A → x ∉ B → y ∉ insert x A → y ∉ B →
    (LD1 H P O (insert x A) (insert y B) → SW H (insert x A) (insert y B)) ∧
    (LD2 H P O (insert x A) (insert y B) → SW H (insert x A) (insert y B))

lemma freePins {A B P : Finset V} {x y : V} (h1 : y ∉ insert x (A ∩ P))
    (h2 : y ∉ B ∪ (univ \ P)) : y ∈ P ∧ y ∉ insert x A ∧ y ∉ B := by
  simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_union, mem_compl_iff', not_and,
    not_or, not_not] at h1 h2 ⊢
  exact ⟨h2.2, ⟨h1.1, fun h => h1.2 h h2.2⟩, h2.1⟩

lemma toPins {A B P : Finset V} {x y : V} (hP : y ∈ P) (h1 : y ∉ insert x A) (h2 : y ∉ B) :
    y ∉ insert x (A ∩ P) ∧ y ∉ B ∪ (univ \ P) := by
  simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_union, mem_compl_iff', not_or,
    not_and, not_not] at h1 ⊢
  exact ⟨⟨h1.1, fun h _ => h1.2 h⟩, h2, hP⟩

omit [Fintype V] in
lemma notIns {B : Finset V} {a b : V} (h : a ≠ b) (hB : a ∉ B) : a ∉ insert b B := by
  simp [h, hB]

lemma outO {A O : Finset V} {z : V} (h : z ∉ A ∪ (univ \ O)) : z ∈ O ∧ z ∉ A := by
  simp only [Finset.mem_union, mem_compl_iff', not_or, not_not] at h
  exact ⟨h.2, h.1⟩

lemma sInsUnRev {A O : Finset V} (z : V) :
    insert z A ∪ (univ \ O) ⊆ insert z (A ∪ (univ \ O)) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union]; tauto

variable {H : Finset (Finset V)} {A0 B0 P O : Finset V}

theorem LD.step1 (hy : LDHyp H A0 B0 P O) {A B : Finset V} (hA0 : A0 ⊆ A) (hB0 : B0 ⊆ B) (hAB : Disjoint A B)
    (hrec : LDRec H P O A B) (h : LD1 H P O A B) : SW H A B := by
  obtain ⟨hm, ho⟩ := h
  rcases SW.inv hm with hc | ⟨x, hx1, hx2, hc⟩ | ⟨x, hx1, hx2, hex, hnc, hall⟩
  · exact .won (hc.of_res.mono inter_subset_left)
  · obtain ⟨_, hxA, hxB⟩ := freeP hx1 hx2
    exact .win1 x hxA hxB (hc.of_res.mono (insert_subset_insert x inter_subset_left))
  obtain ⟨hxP, hxA, hxB⟩ := freeP hx1 hx2
  obtain ⟨y0, hy01, hy02⟩ := hex
  obtain ⟨hy0P, hy0A, hy0B⟩ := freePins hy01 hy02
  refine .move x hxA hxB ⟨y0, hy0A, hy0B⟩ (fun y hy1 hy2 => ?_) (fun y hy1 hy2 => ?_)
  · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
    refine hy.bob_safe _ (dBA0 hA0 hAB hyA) ?_ ?_
    · rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
      · obtain ⟨t1, t2⟩ := toPins hyP hy1 hy2
        exact fun hc => hnc y t1 t2 (hc.mono (sUnIns y))
      · exact fun hc => hnc y0 hy01 hy02
          (hc.mono ((sUnOut (hy.notP hyO)).trans (subset_insert _ _)))
    · rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
      · exact fun hc => MB.not_complete ho (hc.mono (sInterOut (hy.notO hyP)))
      · obtain ⟨o1, o2⟩ := toO hyO hyA hy2
        exact fun hc => (MB.unfold ho y o1 o2).1 (hc.mono (sInterIns y))
  · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
    have hd1 := disj_step hAB hxB hy1
    rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
    · obtain ⟨t1, t2⟩ := toPins hyP hy1 hy2
      refine (hrec x y hxA hxB hy1 hy2).1 ⟨?_, fun hc => ho ?_⟩
      · exact (hall y t1 t2).mono (disj_step (dP hAB) hx2 t1) _ _ (dP hd1) (sInsInter hxP)
          (sUnIns y)
      · exact hc.mono (dO hd1) _ _ (dO hAB) (sInterOut (hy.notO hyP)) (sUnMono x)
    · obtain ⟨o1, o2⟩ := toO hyO hyA hy2
      have hU := MB.unfold ho y o1 o2
      refine (hrec x y hxA hxB hy1 hy2).2 ⟨⟨⟨y0, ?_⟩, fun y' h1 h2 => ?_⟩, ?_, ?_⟩
      · exact toP hy0P hy0A (notIns (fun h => hy.notP hyO (h ▸ hy0P)) hy0B)
      · obtain ⟨hy'P, hy'A, hy'B⟩ := freeP h1 h2
        obtain ⟨t1, t2⟩ := toPins hy'P hy'A (fun h => hy'B (mem_insert_of_mem h))
        have s := sInsUnOut (B := B) y' (hy.notP hyO)
        refine ⟨fun hc => hnc y' t1 t2 (hc.mono s), ?_⟩
        exact (hall y' t1 t2).mono (disj_step (dP hAB) hx2 t1) _ _
          (Finset.disjoint_insert_right.2 ⟨h1, dP hd1⟩) (sInsInter hxP) s
      · exact fun hc => hU.1 (hc.mono (sInterIns y))
      · rintro ⟨z, hz1, hz2⟩
        obtain ⟨hzO, hzA, hzB⟩ := freeO hz1 hz2
        have hzA' : z ∉ A := fun h => hzA (mem_insert_of_mem h)
        have hzB' : z ∉ B := fun h => hzB (mem_insert_of_mem h)
        obtain ⟨z', hz'1, hz'2, hz'⟩ := hU.2 ⟨z, fun h => hzB (by
          simp only [Finset.mem_insert, Finset.mem_inter] at h ⊢; tauto), (toO hzO hzA' hzB').2⟩
        obtain ⟨hz'O, hz'A⟩ := outO hz'2
        have q1 : z' ∉ insert y B ∩ O := fun h => hz'1 (sInterIns y h)
        refine ⟨z', q1, ?_, fun hc => hz' ?_⟩
        · simp only [Finset.mem_union, Finset.mem_insert, mem_compl_iff', not_or, not_not]
          exact ⟨⟨fun h => hy.notP hz'O (h ▸ hxP), hz'A⟩, hz'O⟩
        · exact hc.mono (Finset.disjoint_insert_right.2 ⟨q1, dO hd1⟩) _ _
            (disj_step (dO hAB) o2 hz'1) (sInterIns y) (sInsUnMono z' x)

theorem LD.step2 (hy : LDHyp H A0 B0 P O) {A B : Finset V} (hA0 : A0 ⊆ A) (hB0 : B0 ⊆ B) (hAB : Disjoint A B)
    (hrec : LDRec H P O A B) (h : LD2 H P O A B) : SW H A B := by
  obtain ⟨⟨hexP, hallP⟩, hncO, hzO⟩ := h
  by_cases hcA : Complete H A
  · exact .won hcA
  obtain ⟨s, hs1, hs2⟩ := hexP
  obtain ⟨hsP, hsA, hsB⟩ := freeP hs1 hs2
  have Dold : ∀ y, y ∉ A ∩ P → Disjoint (A ∩ P) (insert y (B ∪ (univ \ P))) := fun y h =>
    Finset.disjoint_insert_right.2 ⟨h, dP hAB⟩
  by_cases hz : ∃ z, z ∉ B ∩ O ∧ z ∉ A ∪ (univ \ O)
  · obtain ⟨z, hz1, hz2, hzMB⟩ := hzO hz
    obtain ⟨hzO', hzA, hzB⟩ := freeO hz1 hz2
    have hsz : s ∉ insert z A := notIns (fun h => hy.notP hzO' (h ▸ hsP)) hsA
    have Dz : Disjoint (B ∩ O) (insert z (A ∪ (univ \ O))) :=
      Finset.disjoint_insert_right.2 ⟨hz1, dO hAB⟩
    refine .move z hzA hzB ⟨s, hsz, hsB⟩ (fun y hy1 hy2 => ?_) (fun y hy1 hy2 => ?_)
    · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
      refine hy.bob_safe _ (dBA0 hA0 hAB hyA) ?_ ?_
      · rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
        · obtain ⟨t1, t2⟩ := toP hyP hyA hy2
          exact fun hc => (hallP y t1 t2).1 (hc.mono (sUnIns y))
        · exact fun hc => (hallP s hs1 hs2).1
            (hc.mono ((sUnOut (hy.notP hyO)).trans (subset_insert _ _)))
      · rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
        · exact fun hc => hncO (hc.mono (sInterOut (hy.notO hyP)))
        · obtain ⟨o1, o2⟩ := toO hyO hyA hy2
          have o2' : y ∉ insert z (A ∪ (univ \ O)) := fun h => by
            simp only [Finset.mem_insert, Finset.mem_union, mem_compl_iff'] at h
            rcases h with h | h | h
            · exact hy1 (h ▸ mem_insert_self _ _)
            · exact hyA h
            · exact h hyO
          exact fun hc => (MB.unfold hzMB y o1 o2').1 (hc.mono (sInterIns y))
    · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
      have hd1 := disj_step hAB hzB hy1
      rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
      · obtain ⟨t1, t2⟩ := toP hyP hyA hy2
        refine (hrec z y hzA hzB hy1 hy2).1 ⟨?_, fun hc => hzMB ?_⟩
        · exact (hallP y t1 t2).2.mono (Dold y t1) _ _ (dP hd1) (sInter_mono z) (sUnIns y)
        · exact hc.mono (dO hd1) _ _ Dz (sInterOut (hy.notO hyP)) (sInsUn z)
      · obtain ⟨o1, o2⟩ := toO hyO hyA hy2
        have o2' : y ∉ insert z (A ∪ (univ \ O)) := fun h => by
          simp only [Finset.mem_insert, Finset.mem_union, mem_compl_iff'] at h
          rcases h with h | h | h
          · exact hy1 (h ▸ mem_insert_self _ _)
          · exact hyA h
          · exact h hyO
        have hU := MB.unfold hzMB y o1 o2'
        refine (hrec z y hzA hzB hy1 hy2).2 ⟨⟨⟨s, ?_⟩, fun y' h1 h2 => ?_⟩, ?_, ?_⟩
        · exact toP hsP hsz (notIns (fun h => hy.notP hyO (h ▸ hsP)) hsB)
        · obtain ⟨hy'P, hy'A, hy'B⟩ := freeP h1 h2
          have hy'A' : y' ∉ A := fun h => hy'A (mem_insert_of_mem h)
          obtain ⟨t1, t2⟩ := toP hy'P hy'A' (fun h => hy'B (mem_insert_of_mem h))
          have s' := sInsUnOut (B := B) y' (hy.notP hyO)
          refine ⟨fun hc => (hallP y' t1 t2).1 (hc.mono s'), ?_⟩
          exact (hallP y' t1 t2).2.mono (Dold y' t1) _ _
            (Finset.disjoint_insert_right.2 ⟨h1, dP hd1⟩) (sInter_mono z) s'
        · exact fun hc => hU.1 (hc.mono (sInterIns y))
        · rintro ⟨w, hw1, hw2⟩
          obtain ⟨hwO, hwA, hwB⟩ := freeO hw1 hw2
          have r1 : w ∉ insert y (B ∩ O) := by
            simp only [Finset.mem_insert, Finset.mem_inter, not_or, not_and] at hwB ⊢
            exact ⟨hwB.1, fun h _ => hwB.2 h⟩
          have r2 : w ∉ insert z (A ∪ (univ \ O)) := fun h => hwA (by
            simp only [Finset.mem_insert, Finset.mem_union, mem_compl_iff'] at h ⊢
            rcases h with h | h | h
            · exact .inl h
            · exact .inr h
            · exact absurd hwO h)
          obtain ⟨w', hw'1, hw'2, hw'⟩ := hU.2 ⟨w, r1, r2⟩
          have q1 : w' ∉ insert y B ∩ O := fun h => hw'1 (sInterIns y h)
          have q2 : w' ∉ insert z A ∪ (univ \ O) := fun h => hw'2 (sInsUnRev z h)
          refine ⟨w', q1, q2, fun hc => hw' ?_⟩
          exact hc.mono (Finset.disjoint_insert_right.2 ⟨q1, dO hd1⟩) _ _
            (Finset.disjoint_insert_right.2 ⟨hw'1, disj_step (dO hAB) o2 (notIns
              (fun h => hy1 (h ▸ mem_insert_self z A)) hz1)⟩)
            (sInterIns y) (insert_subset_insert w' (sInsUn z))
  · push Not at hz
    by_cases hfree : ∃ y, y ∉ insert s A ∧ y ∉ B
    · have onP : ∀ y, y ∉ insert s A → y ∉ B → y ∈ P := fun y hy1 hy2 => by
        have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
        rcases hy.hcov y (fun h => hyA (hA0 h)) (fun h => hy2 (hB0 h)) with hyP | hyO
        · exact hyP
        · obtain ⟨o1, o2⟩ := toO hyO hyA hy2
          exact absurd (hz y o1) o2
      refine .move s hsA hsB hfree (fun y hy1 hy2 => ?_) (fun y hy1 hy2 => ?_)
      · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
        have hyP := onP y hy1 hy2
        obtain ⟨t1, t2⟩ := toP hyP hyA hy2
        refine hy.bob_safe _ (dBA0 hA0 hAB hyA) ?_ ?_
        · exact fun hc => (hallP y t1 t2).1 (hc.mono (sUnIns y))
        · exact fun hc => hncO (hc.mono (sInterOut (hy.notO hyP)))
      · have hyA : y ∉ A := fun h => hy1 (mem_insert_of_mem h)
        have hyP := onP y hy1 hy2
        obtain ⟨t1, t2⟩ := toP hyP hyA hy2
        refine (hrec s y hsA hsB hy1 hy2).1 ⟨?_, ?_⟩
        · exact (hallP y t1 t2).2.mono (Dold y t1) _ _ (dP (disj_step hAB hsB hy1))
            (sInter_mono s) (sUnIns y)
        · refine not_MB_of_full (fun v => ?_)
            (fun hc => hncO (hc.mono (sInterOut (hy.notO hyP))))
          by_cases hvO : v ∈ O
          · by_cases hvB : v ∈ B
            · exact .inl (Finset.mem_inter.2 ⟨mem_insert_of_mem hvB, hvO⟩)
            · exact .inr (sUnMono s (hz v (fun h => hvB (Finset.mem_inter.1 h).1)))
          · exact .inr (Finset.mem_union_right _ (by simp [hvO]))
    · push Not at hfree
      obtain ⟨t, ht, htd⟩ := (hallP s hs1 hs2).2.live (Dold s hs1)
      refine .win1 s hsA hsB ⟨t, (mem_res.1 ht).1, fun v hv => ?_⟩
      by_contra hvA
      exact disjoint_left.1 htd hv (mem_insert_of_mem (mem_union_left _ (hfree v hvA)))

/-- Local defence (report, "Local defense in the strong game"). Alice plays a strong win on the
main part `P`, which Bob has not entered; on the outside part `O` she answers each Bob move by a
Maker-Breaker defence. Every cell not in Alice's initial set `A0` lies in `P` or `O`, and every
target avoiding `A0` lies in `P` or in `O`. -/
theorem local_defence (hy : LDHyp H A0 B0 P O) (A B : Finset V) (hA0 : A0 ⊆ A)
    (hB0 : B0 ⊆ B) (hAB : Disjoint A B) (hmain : SW (res H P) (A ∩ P) (B ∪ (univ \ P)))
    (hout : ¬ MB (res H O) (B ∩ O) (A ∪ (univ \ O))) : SW H A B := by
  suffices key : ∀ n, ∀ A B : Finset V, nfree A B = n → A0 ⊆ A → B0 ⊆ B → Disjoint A B →
      (LD1 H P O A B → SW H A B) ∧ (LD2 H P O A B → SW H A B) from
    (key _ A B rfl hA0 hB0 hAB).1 ⟨hmain, hout⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA0 hB0 hAB
  have hrec : LDRec H P O A B := fun x y hxA hxB hy1 _ =>
    ih _ (hn ▸ nfree_lt y hxA hxB) _ _ rfl (hA0.trans (subset_insert _ _))
      (hB0.trans (subset_insert _ _)) (disj_step hAB hxB hy1)
  exact ⟨LD.step1 hy hA0 hB0 hAB hrec, LD.step2 hy hA0 hB0 hAB hrec⟩

end Fin

end ConnectFourTrees
