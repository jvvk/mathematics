import LeanProofs.Commutator84.Step4a
import LeanProofs.Commutator84.Step4b

/-!
# Section 4, Step 4 (first half): the colourings left by Step 3, case by case

Fix `A` and `B`. A colouring `κ = (ε, δ)` left by Step 3 has at most one `P`-point and at most one `Q`-point; it is the
same as a triple `(P, Q, Y)` of sets, `P` and `Q` of size at most one, `Y` the `R`-points (`toTriple`, `ofTriple`). Its
weight `|S|! |R|! (-1)^{|P| + |Q|} ∏ pf` then reads off the triple, with point factors `f y = (-1)^{A_y + B_y}` on `Y`,
`(-1)^{B_p}` at `p` and `(-1)^{A_q}` at `q` (the note's table). Summing over `Y` gives the word counts `T` of
`Step4b.lean`, so the four cases of the note's Step 4 (no extra point, `p`, `q`, both) become

`colour_sum_eq`: `T(U) - ∑_p (-1)^{B_p} T(U - p) - ∑_q (-1)^{A_q} T(U - q) + ∑_{p ≠ q} (-1)^{B_p + A_q} T(U - p - q)`.
-/

namespace Commutator84.Step4

open Finset Commutator84

variable {n : ℕ} (A B : Finset (Fin n))

/-- A colouring: `(ε, δ)`. -/
abbrev Col (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def PS (κ : Col n) : Finset (Fin n) := univ.filter fun y => κ.1 y = false ∧ κ.2 y = true
def QS (κ : Col n) : Finset (Fin n) := univ.filter fun y => κ.1 y = true ∧ κ.2 y = false
def RS (κ : Col n) : Finset (Fin n) := univ.filter fun y => κ.1 y = true ∧ κ.2 y = true
def SS (κ : Col n) : Finset (Fin n) := univ.filter fun y => κ.1 y = false ∧ κ.2 y = false

/-- The point factor of an `R`-point, `(-1)^{A_y + B_y}`. -/
def fR (y : Fin n) : ℤ := ms (decide (y ∈ A)) * ms (decide (y ∈ B))

/-- The point factors of the note's table. -/
def pfk (κ : Col n) (y : Fin n) : ℤ := (if y ∈ A then sgn (κ.1 y) else 1) * (if y ∈ B then sgn (κ.2 y) else 1)

/-- The weight of a colouring after Step 3. -/
def Fk (κ : Col n) : ℤ :=
  ((SS κ).card.factorial * (RS κ).card.factorial : ℕ) * (-1) ^ ((PS κ).card + (QS κ).card) * ∏ y, pfk A B κ y

/-- The weight read off a triple. -/
def G (x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : ℤ :=
  ((univ \ (x.1 ∪ x.2.1 ∪ x.2.2)).card.factorial * x.2.2.card.factorial : ℕ) * (-1) ^ (x.1.card + x.2.1.card) *
    ((∏ y ∈ x.2.2, fR A B y) * (∏ y ∈ x.1, ms (decide (y ∈ B))) * ∏ y ∈ x.2.1, ms (decide (y ∈ A)))

def toTriple (κ : Col n) : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) := (PS κ, QS κ, RS κ)

def ofTriple (x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : Col n :=
  (fun y => decide (y ∈ x.2.1 ∪ x.2.2), fun y => decide (y ∈ x.1 ∪ x.2.2))

/-- The triples: `P`, `Q` of size at most one, `P`, `Q`, `Y` pairwise disjoint. -/
def Ok (x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) : Prop :=
  x.1.card ≤ 1 ∧ x.2.1.card ≤ 1 ∧ Disjoint x.1 x.2.1 ∧ Disjoint x.2.2 (x.1 ∪ x.2.1)

instance : DecidablePred (Ok (n := n)) := fun _ => by unfold Ok; infer_instance

lemma ofTriple_toTriple (κ : Col n) : ofTriple (toTriple κ) = κ := by
  obtain ⟨ε, δ⟩ := κ
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
    simp only [ofTriple, toTriple, PS, QS, RS, mem_union, mem_filter, mem_univ, true_and] <;>
    cases ε y <;> cases δ y <;> simp

lemma toTriple_ofTriple {x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)} (hx : Ok x) :
    toTriple (ofTriple x) = x := by
  obtain ⟨P, Q, Y⟩ := x
  obtain ⟨-, -, hPQ, hY⟩ := hx
  rw [disjoint_union_right] at hY
  have h1 : ∀ y, y ∈ P → y ∉ Q := fun y h h' => disjoint_left.1 hPQ h h'
  have h2 : ∀ y, y ∈ Y → y ∉ P := fun y h h' => disjoint_left.1 hY.1 h h'
  have h3 : ∀ y, y ∈ Y → y ∉ Q := fun y h h' => disjoint_left.1 hY.2 h h'
  simp only [toTriple, ofTriple, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext y <;>
    simp only [PS, QS, RS, mem_filter, mem_univ, true_and, mem_union, decide_eq_true_eq, decide_eq_false_iff_not,
      not_or] <;>
    by_cases hp : y ∈ P <;> by_cases hq : y ∈ Q <;> by_cases hy : y ∈ Y <;> simp_all

lemma ok_toTriple {κ : Col n} (hP : (PS κ).card ≤ 1) (hQ : (QS κ).card ≤ 1) : Ok (toTriple κ) := by
  refine ⟨hP, hQ, ?_, ?_⟩
  · rw [disjoint_left]; intro y h h'
    simp only [toTriple, PS, QS, mem_filter, mem_univ, true_and] at h h'
    rw [h.1] at h'; exact absurd h'.1 (by simp)
  · rw [disjoint_left]; intro y h h'
    simp only [toTriple, PS, QS, RS, mem_filter, mem_univ, true_and, mem_union] at h h'
    rcases h' with h' | h'
    · rw [h.1] at h'; simp at h'
    · rw [h.2] at h'; simp at h'

lemma SS_eq (κ : Col n) : SS κ = univ \ (PS κ ∪ QS κ ∪ RS κ) := by
  ext y; simp only [SS, PS, QS, RS, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
  cases κ.1 y <;> cases κ.2 y <;> simp

lemma pfk_eq (κ : Col n) (y : Fin n) : pfk A B κ y =
    (if y ∈ RS κ then fR A B y else 1) * (if y ∈ PS κ then ms (decide (y ∈ B)) else 1) *
      (if y ∈ QS κ then ms (decide (y ∈ A)) else 1) := by
  simp only [pfk, fR, RS, PS, QS, mem_filter, mem_univ, true_and]
  cases h1 : κ.1 y <;> cases h2 : κ.2 y <;> by_cases ha : y ∈ A <;> by_cases hb : y ∈ B <;> simp [ha, hb, sgn, ms]

lemma Fk_eq (κ : Col n) : Fk A B κ = G A B (toTriple κ) := by
  unfold Fk G
  simp only [toTriple]
  rw [SS_eq]
  congr 1
  rw [Finset.prod_congr rfl fun y _ => pfk_eq A B κ y, prod_mul_distrib, prod_mul_distrib, prod_ite_mem,
    prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, univ_inter]

/-- The colourings left by Step 3, as triples. -/
theorem sum_colourings (n : ℕ) (A B : Finset (Fin n)) :
    ∑ κ ∈ univ.filter (fun κ : Col n => (PS κ).card ≤ 1 ∧ (QS κ).card ≤ 1), Fk A B κ =
      ∑ x ∈ univ.filter (fun x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) => Ok x), G A B x := by
  refine Finset.sum_nbij' toTriple ofTriple ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [mem_filter, mem_univ, true_and] at hκ ⊢
    exact ok_toTriple hκ.1 hκ.2
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have := toTriple_ofTriple hx
    exact ⟨by rw [show PS (ofTriple x) = x.1 from congrArg Prod.fst this]; exact hx.1,
      by rw [show QS (ofTriple x) = x.2.1 from congrArg (fun z => z.2.1) this]; exact hx.2.1⟩
  · intro κ _; exact ofTriple_toTriple κ
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact toTriple_ofTriple hx
  · intro κ _; exact Fk_eq A B κ

/-! ## Summing over `Y`, then over `P` and `Q` -/

/-- A sum over the sets of size at most one: the empty set and the singletons. -/
lemma sum_card_le_one {M : Type*} [AddCommMonoid M] (g : Finset (Fin n) → M) :
    ∑ P : Finset (Fin n), (if P.card ≤ 1 then g P else 0) = g ∅ + ∑ p, g {p} := by
  rw [← Finset.sum_filter]
  have h : (univ.filter fun P : Finset (Fin n) => P.card ≤ 1) =
      insert ∅ (univ.map ⟨fun p => ({p} : Finset (Fin n)), singleton_injective⟩) := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    rw [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one]
    constructor
    · rintro (h | ⟨a, rfl⟩); exacts [Or.inl h, Or.inr ⟨a, rfl⟩]
    · rintro (h | ⟨a, rfl⟩); exacts [Or.inl h, Or.inr ⟨a, rfl⟩]
  rw [h, sum_insert (by simp), sum_map]
  rfl

lemma disjoint_iff_mem_powerset (Y S : Finset (Fin n)) : Disjoint Y S ↔ Y ∈ (univ \ S).powerset := by
  rw [mem_powerset, subset_sdiff]; simp

/-- Summing `G` over `Y` gives the word count `T` of the points outside `P ∪ Q`. -/
lemma sum_G_Y (P Q : Finset (Fin n)) :
    ∑ Y ∈ (univ \ (P ∪ Q)).powerset, G A B (P, Q, Y) =
      (-1) ^ (P.card + Q.card) * (∏ y ∈ P, ms (decide (y ∈ B))) * (∏ y ∈ Q, ms (decide (y ∈ A))) *
        T (fR A B) (univ \ (P ∪ Q)) := by
  unfold T G
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have : univ \ (P ∪ Q ∪ Y) = (univ \ (P ∪ Q)) \ Y := by ext y; simp only [mem_sdiff, mem_union]; tauto
  simp only
  rw [this]; ring

/-- **The four cases of Step 4.** -/
theorem colour_sum_eq (n : ℕ) (A B : Finset (Fin n)) :
    ∑ x ∈ univ.filter (fun x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) => Ok x), G A B x =
      T (fR A B) univ - ∑ p, ms (decide (p ∈ B)) * T (fR A B) (univ.erase p)
        - ∑ q, ms (decide (q ∈ A)) * T (fR A B) (univ.erase q)
        + ∑ p, ∑ q ∈ univ.erase p, ms (decide (p ∈ B)) * ms (decide (q ∈ A)) * T (fR A B) ((univ.erase p).erase q) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hY : ∀ P Q : Finset (Fin n), ∑ Y : Finset (Fin n), (if Ok (P, Q, Y) then G A B (P, Q, Y) else 0) =
      if P.card ≤ 1 then (if Q.card ≤ 1 ∧ Disjoint P Q then
        (-1) ^ (P.card + Q.card) * (∏ y ∈ P, ms (decide (y ∈ B))) * (∏ y ∈ Q, ms (decide (y ∈ A))) *
          T (fR A B) (univ \ (P ∪ Q)) else 0) else 0 := by
    intro P Q
    rw [← sum_G_Y, ← Finset.sum_filter]
    by_cases h1 : P.card ≤ 1
    · by_cases h2 : Q.card ≤ 1 ∧ Disjoint P Q
      · rw [if_pos h1, if_pos h2]
        congr 1; ext Y
        simp only [Ok, mem_filter, mem_univ, true_and, h1, h2.1, h2.2, ← disjoint_iff_mem_powerset]
      · rw [if_pos h1, if_neg h2]
        refine Finset.sum_eq_zero fun Y hY => ?_
        obtain ⟨-, a, b, -⟩ := (mem_filter.1 hY).2
        exact absurd ⟨a, b⟩ h2
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun Y hY => ?_
      obtain ⟨a, -⟩ := (mem_filter.1 hY).2
      exact absurd a h1
  simp only [hY]
  simp only [← Finset.ite_sum_zero]
  rw [sum_card_le_one]
  have hQ : ∀ p : Fin n, ∀ (g : Finset (Fin n) → ℤ),
      ∑ Q : Finset (Fin n), (if Q.card ≤ 1 ∧ p ∉ Q then g Q else 0) = g ∅ + ∑ q ∈ univ.erase p, g {q} := by
    intro p g
    have := sum_card_le_one (fun Q => if p ∉ Q then g Q else 0)
    simp only [ite_and] at this ⊢
    rw [this]
    simp only [notMem_empty, not_false_eq_true, ↓reduceIte, mem_singleton]
    congr 1
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [eq_comm]
  have hQ0 : ∀ (g : Finset (Fin n) → ℤ),
      ∑ Q : Finset (Fin n), (if Q.card ≤ 1 ∧ Disjoint (∅ : Finset (Fin n)) Q then g Q else 0) = g ∅ + ∑ q, g {q} := by
    intro g
    simp only [disjoint_empty_left, and_true]
    exact sum_card_le_one g
  rw [hQ0]
  simp only [disjoint_singleton_left]
  simp only [hQ]
  simp only [card_empty, card_singleton, prod_empty, prod_singleton, union_empty, empty_union, sdiff_empty,
    Finset.sum_add_distrib, sdiff_singleton_eq_erase]
  have he : ∀ p q : Fin n, univ \ ({p} ∪ {q}) = (univ.erase p).erase q := by
    intro p q; ext y; simp only [mem_sdiff, mem_union, mem_singleton, mem_erase, mem_univ]; tauto
  simp only [he, zero_add, add_zero, pow_zero, pow_one, one_mul, mul_one, neg_mul, Finset.sum_neg_distrib,
    show ((-1 : ℤ) ^ (1 + 1)) = 1 by norm_num]
  ring

end Commutator84.Step4
