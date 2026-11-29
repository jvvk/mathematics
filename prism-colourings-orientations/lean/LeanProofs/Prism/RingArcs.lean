import LeanProofs.Prism.Arcs

/-!
# Stanley EC1 supplement 4.7(b): counting one arc of a good ring (Lemma on arcs, counts)

Inside an arc of `m` vertices, vertex `k` carries its right edge and its label, `z k = (f, l)` (`f = U` points out
of the vertex to the right); its left edge is the previous vertex's right edge, or the boundary edge `e` for the
first vertex. `ArcK c first e bout m z` is the local rule of the note at every vertex of the arc, with the last
right edge equal to the boundary value `bout`.

* `arcK_cons`: peeling off the first vertex.
* `card_red_inner`: an inner stretch of `m + 1` red vertices has `3^m` configurations, whatever the edge coming in
  (the note: "the next edge either continues in the same direction, with two labels, or turns, with one").
* `card_red`: a red arc of `m + 2` vertices has `2 · 3^m` configurations, and one of `1` vertex has none.
* the same for blue (`card_blue_inner`, `card_blue`), and `card_grey`: a grey arc of `m + 1` vertices has `2^m`.
-/

namespace Prism

open Finset

/-- The rule at one vertex of an arc of colour `c`: `first`/`last` say whether the vertex begins or ends its arc,
`e` is the left edge (`U` = into the vertex), `f` the right edge (`U` = out of the vertex), `l` the label. -/
def vRule : Col → Bool → Bool → Bool → Bool → Lab → Prop
  | .red, first, last, e, f, l => l ≠ .L ∧
      (¬ ((e = true ∧ first = false) ∨ (f = false ∧ last = false)) → l = .H) ∧ (l = .H → e = false ∨ f = true)
  | .blue, first, last, e, f, l => l ≠ .H ∧
      (¬ ((e = false ∧ first = false) ∨ (f = true ∧ last = false)) → l = .L) ∧ (l = .L → e = true ∨ f = false)
  | .grey, _, _, _, _, l => l = .N

instance (c : Col) (first last e f : Bool) (l : Lab) : Decidable (vRule c first last e f l) := by
  cases c <;> unfold vRule <;> infer_instance

/-- The left edge of vertex `k`. -/
def leftOf {m : ℕ} (e : Bool) (z : Fin m → Bool × Lab) (k : Fin m) : Bool :=
  if h : k.val = 0 then e else (z ⟨k.val - 1, by omega⟩).1

/-- The arc rule, vertex by vertex. -/
def ArcK (c : Col) (first : Bool) (e bout : Bool) (m : ℕ) (z : Fin m → Bool × Lab) : Prop :=
  ∀ k : Fin m, vRule c (first && decide (k.val = 0)) (decide (k.val + 1 = m)) (leftOf e z k) (z k).1 (z k).2 ∧
    (k.val + 1 = m → (z k).1 = bout)

instance (c : Col) (first e bout : Bool) (m : ℕ) : DecidablePred (ArcK c first e bout m) := by
  intro z; unfold ArcK; infer_instance

lemma arcK_cons (c : Col) (first e bout : Bool) (m : ℕ) (y : Bool × Lab) (z : Fin m → Bool × Lab) :
    ArcK c first e bout (m + 1) (Fin.cons y z) ↔
      (vRule c first (decide (m = 0)) e y.1 y.2 ∧ (m = 0 → y.1 = bout)) ∧ ArcK c false y.1 bout m z := by
  unfold ArcK
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp [leftOf]
  · apply forall_congr'
    intro k
    have hl : leftOf e (Fin.cons y z : Fin (m + 1) → Bool × Lab) k.succ = leftOf y.1 z k := by
      unfold leftOf
      rw [dif_neg (show ¬ (k.succ.val = 0) by simp)]
      by_cases h2 : k.val = 0
      · rw [dif_pos h2]
        have : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [h2])
        rw [this, Fin.cons_zero]
      · rw [dif_neg h2]
        have : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨k.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.cons_succ]
    rw [hl, Fin.cons_succ]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.and_false,
      Bool.false_and, add_left_inj]

/-- Counting by the first vertex. -/
lemma card_cons {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ} (Q : (Fin (m + 1) → Y) → Prop) [DecidablePred Q]
    (A : Y → Prop) [DecidablePred A] (B : Y → (Fin m → Y) → Prop) [∀ y, DecidablePred (B y)]
    (h : ∀ y z, Q (Fin.cons y z) ↔ A y ∧ B y z) :
    (univ.filter Q).card = ∑ y ∈ univ.filter A, (univ.filter (B y)).card := by
  have e : (univ.filter Q).card = ((univ : Finset (Y × (Fin m → Y))).filter fun p => A p.1 ∧ B p.1 p.2).card := by
    refine Finset.card_nbij' (fun z => (z 0, Fin.tail z)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
      rw [← h, Fin.cons_self_tail]; exact hz
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
      rw [h]; exact hp
    · intro z _; exact Fin.cons_self_tail z
    · intro p _; simp
  rw [e, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : A y
  · simp only [hy, true_and, if_true]; rw [Finset.card_filter]
  · simp [hy]

lemma card_arcK_zero (c : Col) (first e bout : Bool) :
    (univ.filter (ArcK c first e bout 0)).card = 1 := by
  rw [Finset.filter_true_of_mem (fun z _ => by intro k; exact k.elim0)]; simp

/-- A single-vertex suffix: the count is the number of admissible `(edge, label)` pairs. -/
lemma card_arcK_one (c : Col) (first e bout : Bool) :
    (univ.filter (ArcK c first e bout 1)).card =
      (univ.filter fun y : Bool × Lab => vRule c first true e y.1 y.2 ∧ y.1 = bout).card := by
  rw [card_cons _ (fun y => vRule c first true e y.1 y.2 ∧ y.1 = bout) (fun y => ArcK c false y.1 bout 0)
    (fun y z => by rw [arcK_cons]; simp)]
  simp only [card_arcK_zero, Finset.sum_const, smul_eq_mul, mul_one]

/-- The step: `m + 2` vertices, by the first. -/
lemma card_arcK_succ (c : Col) (first e bout : Bool) (m : ℕ) :
    (univ.filter (ArcK c first e bout (m + 2))).card =
      ∑ y ∈ univ.filter (fun y : Bool × Lab => vRule c first false e y.1 y.2),
        (univ.filter (ArcK c false y.1 bout (m + 1))).card := by
  rw [card_cons _ (fun y => vRule c first false e y.1 y.2) (fun y => ArcK c false y.1 bout (m + 1))
    (fun y z => by rw [arcK_cons]; simp)]

theorem card_red_inner : ∀ (m : ℕ) (e : Bool), (univ.filter (ArcK .red false e false (m + 1))).card = 3 ^ m
  | 0, e => by rw [card_arcK_one]; cases e <;> decide
  | m + 1, e => by
      rw [card_arcK_succ, Finset.sum_congr rfl fun y _ => card_red_inner m y.1, Finset.sum_const, smul_eq_mul]
      have : (univ.filter fun y : Bool × Lab => vRule .red false false e y.1 y.2).card = 3 := by
        cases e <;> decide
      rw [this, pow_succ]; ring

theorem card_red (m : ℕ) : (univ.filter (ArcK .red true true false (m + 2))).card = 2 * 3 ^ m := by
  rw [card_arcK_succ, Finset.sum_congr rfl fun y _ => card_red_inner m y.1, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun y : Bool × Lab => vRule .red true false true y.1 y.2).card = 2 := by decide
  rw [this]

theorem card_red_one : (univ.filter (ArcK .red true true false 1)).card = 0 := by
  rw [card_arcK_one]; decide

theorem card_blue_inner : ∀ (m : ℕ) (e : Bool), (univ.filter (ArcK .blue false e true (m + 1))).card = 3 ^ m
  | 0, e => by rw [card_arcK_one]; cases e <;> decide
  | m + 1, e => by
      rw [card_arcK_succ, Finset.sum_congr rfl fun y _ => card_blue_inner m y.1, Finset.sum_const, smul_eq_mul]
      have : (univ.filter fun y : Bool × Lab => vRule .blue false false e y.1 y.2).card = 3 := by
        cases e <;> decide
      rw [this, pow_succ]; ring

theorem card_blue (m : ℕ) : (univ.filter (ArcK .blue true false true (m + 2))).card = 2 * 3 ^ m := by
  rw [card_arcK_succ, Finset.sum_congr rfl fun y _ => card_blue_inner m y.1, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun y : Bool × Lab => vRule .blue true false false y.1 y.2).card = 2 := by decide
  rw [this]

theorem card_blue_one : (univ.filter (ArcK .blue true false true 1)).card = 0 := by
  rw [card_arcK_one]; decide

theorem card_grey : ∀ (m : ℕ) (first e bout : Bool), (univ.filter (ArcK .grey first e bout (m + 1))).card = 2 ^ m
  | 0, first, e, bout => by rw [card_arcK_one]; cases first <;> cases e <;> cases bout <;> decide
  | m + 1, first, e, bout => by
      rw [card_arcK_succ, Finset.sum_congr rfl fun y _ => card_grey m false y.1 bout, Finset.sum_const,
        smul_eq_mul]
      have : (univ.filter fun y : Bool × Lab => vRule .grey first false e y.1 y.2).card = 2 := by
        cases first <;> cases e <;> decide
      rw [this, pow_succ]; ring

end Prism
