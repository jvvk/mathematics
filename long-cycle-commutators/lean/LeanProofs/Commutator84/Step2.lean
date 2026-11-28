import LeanProofs.Commutator84.Step1

/-!
# Section 4, Step 2: the sign factors over cycles and points

The colour of a cycle is its pair of signs `(ε_C, δ_C)`: `S = (+,+)`, `R = (-,-)`, `P = (+,-)`, `Q = (-,+)`. The
note's identity `ε^{|A ∩ C| + 1} δ^{|B ∩ C| + 1} = εδ ∏_{x ∈ C} ε^{A_x} δ^{B_x}` splits the sign of a tuple into a
cycle part, `∏_C ε_C δ_C`, which is `-1` to the number of `P`- and `Q`-cycles, and a point part, the product of the
factors in the note's colour table (`pf`).

* `card_reps`: one least point per cycle, so there are `ncyc π` of them.
* `prod_eq_prod_reps`: a product over all points is a product over the cycles of products over their points.
* `sgnE_eq`: `sgnE t = cycPart t * ∏_x pf t x` for every consistent tuple.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {n : ℕ}

lemma rep_of (π : Perm (Fin n)) (y : Fin n) : ∃ x, IsRep π x ∧ y ∈ cyc π x := by
  set m := (cyc π y).min' ⟨y, mem_cyc_self π y⟩
  have hm : m ∈ cyc π y := min'_mem _ _
  have hcm : cyc π m = cyc π y := cyc_eq_of_mem hm
  refine ⟨m, fun z hz => ?_, ?_⟩
  · rw [hcm] at hz; exact min'_le _ _ hz
  · rw [hcm]; exact mem_cyc_self _ _

/-- The least points of the cycles: one per cycle. -/
def reps (π : Perm (Fin n)) : Finset (Fin n) := univ.filter (IsRep π)

lemma card_reps (π : Perm (Fin n)) : (reps π).card = ncyc π := by
  rw [ncyc, cycles, ← card_image_of_injOn (f := cyc π) (s := reps π)]
  · congr 1
    ext C
    simp only [reps, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx, hy⟩ := rep_of π y
      exact ⟨x, hx, (cyc_eq_of_mem hy).symm⟩
  · intro x hx x' hx' h
    simp only [reps, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    exact isRep_unique hx hx' (h ▸ mem_cyc_self π x')

/-- A product over the points is a product over the cycles. -/
lemma prod_eq_prod_reps (π : Perm (Fin n)) (g : Fin n → ℤ) :
    ∏ y, g y = ∏ x ∈ reps π, ∏ y ∈ cyc π x, g y := by
  rw [← Finset.prod_biUnion]
  · congr 1
    ext y
    simp only [mem_univ, mem_biUnion, reps, mem_filter, true_and, true_iff]
    exact rep_of π y
  · intro x hx x' hx' hne
    simp only [reps, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    exact hne (isRep_unique hx hx' (by rw [← cyc_eq_of_mem hz, cyc_eq_of_mem hz']; exact mem_cyc_self _ _))

/-- A function constant along `π` is constant on its cycles. -/
lemma const_of_sameCycle {π : Perm (Fin n)} {b : Fin n → Bool} (hb : ∀ x, b (π x) = b x) {x y : Fin n}
    (h : y ∈ cyc π x) : b y = b x := by
  obtain ⟨k, -, rfl⟩ := (mem_cyc.1 h).exists_pow_eq'
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hb, ih (mem_cyc.2 (SameCycle.refl _ _ |>.trans
      (by exact ⟨k, rfl⟩)))]

/-- The point factor of the note's colour table: `ε^{A_x} δ^{B_x}`. -/
def pf (t : Tup n) (y : Fin n) : ℤ := (if y ∈ t.A then sgn (t.ε y) else 1) * (if y ∈ t.B then sgn (t.δ y) else 1)

/-- The cycle part `∏_C ε_C δ_C`, `-1` for each `P`- or `Q`-cycle. -/
def cycPart (t : Tup n) : ℤ := ∏ x ∈ reps t.π, sgn (t.ε x) * sgn (t.δ x)

lemma prod_ite_const {C D : Finset (Fin n)} {b : Fin n → Bool} {x : Fin n} (hC : ∀ y ∈ C, b y = b x) :
    ∏ y ∈ C, (if y ∈ D then sgn (b y) else 1) = sgn (b x) ^ (D ∩ C).card := by
  rw [prod_ite_mem, Finset.prod_congr rfl fun y hy => by rw [hC y (mem_inter.1 hy).1], prod_const, inter_comm]

/-- **Step 2.** The sign of a consistent tuple is its cycle part times its point factors. -/
theorem sgnE_eq (t : Tup n) (hc : Consistent t) : sgnE t = cycPart t * ∏ y, pf t y := by
  obtain ⟨h1, h2, -⟩ := hc
  rw [prod_eq_prod_reps t.π, cycPart, ← Finset.prod_mul_distrib, sgnE,
    ← Finset.prod_filter_mul_prod_filter_not univ (IsRep t.π)]
  rw [Finset.prod_eq_one (s := univ.filter fun x => ¬ IsRep t.π x) (fun x hx => by
    simp only [sgnAt, (mem_filter.1 hx).2, ↓reduceIte]), mul_one]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hr : IsRep t.π x := (mem_filter.1 hx).2
  simp only [sgnAt, hr, ↓reduceIte, pf, Finset.prod_mul_distrib]
  rw [prod_ite_const fun y hy => const_of_sameCycle h1 hy, prod_ite_const fun y hy => const_of_sameCycle h2 hy]
  ring

end Commutator84
