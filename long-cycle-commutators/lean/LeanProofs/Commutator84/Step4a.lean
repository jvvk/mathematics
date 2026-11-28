import LeanProofs.Commutator84.Step3

/-!
# Section 4, after Step 3: from permutations to colourings

After Step 3 a tuple has at most one `P`-point `p` and at most one `Q`-point `q`, and each is a fixed point of `π`
(its cycle has one colour). So the cycle part of the sign is `(-1)^{|P| + |Q|}`, the sign depends on `π` only through
the colouring, and the permutations with a given colouring number `|S|! |R|!` (Mathlib's
`DomMulAct.stabilizer_card`: a permutation preserving the colouring is one permutation of each colour class). These
`|S|! |R|!` permutations are what the note turns into the two words `U` and `V`.

`step3_sum_eq`: the signed size left by Step 3 is the sum over the data `c = (A, B, ε, δ)` with `|A| + |B| = n + 1`
and at most one `P`- and one `Q`-point of `|S|! |R|! (-1)^{|P| + |Q|} ∏_x pf · wtE`.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {n : ℕ}

/-- The data of a tuple other than `π`. -/
abbrev Dat (n : ℕ) := Finset (Fin n) × Finset (Fin n) × (Fin n → Bool) × (Fin n → Bool)

/-- The colour of a point. -/
def col (c : Dat n) (y : Fin n) : Bool × Bool := (c.2.2.1 y, c.2.2.2 y)

/-- The tuple with permutation `π` and data `c`. -/
abbrev tup (π : Perm (Fin n)) (c : Dat n) : Tup n := (π, c)

@[simp] lemma mem_colP (π : Perm (Fin n)) (c : Dat n) (x : Fin n) :
    x ∈ colP (tup π c) ↔ c.2.2.1 x = false ∧ c.2.2.2 x = true := by
  simp only [colP, mem_filter, mem_univ, true_and]; rfl

@[simp] lemma mem_colQ (π : Perm (Fin n)) (c : Dat n) (x : Fin n) :
    x ∈ colQ (tup π c) ↔ c.2.2.1 x = true ∧ c.2.2.2 x = false := by
  simp only [colQ, mem_filter, mem_univ, true_and]; rfl

def colS (c : Dat n) : Finset (Fin n) := univ.filter fun y => col c y = (false, false)
def colR (c : Dat n) : Finset (Fin n) := univ.filter fun y => col c y = (true, true)

/-- The data left after Step 3. -/
def Small (c : Dat n) : Prop :=
  c.1.card + c.2.1.card = n + 1 ∧ (colP (tup 1 c)).card ≤ 1 ∧ (colQ (tup 1 c)).card ≤ 1

instance : DecidablePred (Small (n := n)) := fun _ => by unfold Small; infer_instance

lemma colP_tup (π π' : Perm (Fin n)) (c : Dat n) : colP (tup π c) = colP (tup π' c) := rfl
lemma colQ_tup (π π' : Perm (Fin n)) (c : Dat n) : colQ (tup π c) = colQ (tup π' c) := rfl

lemma consistent_iff (π : Perm (Fin n)) (c : Dat n) :
    Consistent (tup π c) ↔ col c ∘ π = col c ∧ c.1.card + c.2.1.card = n + 1 := by
  unfold Consistent
  simp only [funext_iff, Function.comp, col, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun x => ⟨h1 x, h2 x⟩, h3⟩
  · rintro ⟨h, h3⟩; exact ⟨fun x => (h x).1, fun x => (h x).2, h3⟩

/-- The permutations preserving a colouring with at most one `P`- and one `Q`-point number `|S|! |R|!`. -/
lemma card_colour_perms (c : Dat n) (hP : (colP (tup 1 c)).card ≤ 1) (hQ : (colQ (tup 1 c)).card ≤ 1) :
    (univ.filter fun π : Perm (Fin n) => col c ∘ π = col c).card = (colS c).card.factorial * (colR c).card.factorial := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card, Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool,
    Fintype.prod_bool]
  have e : ∀ v : Bool × Bool, Fintype.card {a // col c a = v} = (univ.filter fun y => col c y = v).card :=
    fun v => Fintype.card_subtype _
  have hP' : (univ.filter fun y => col c y = (false, true)).card ≤ 1 := by
    convert hP using 2; ext y; simp [col]
  have hQ' : (univ.filter fun y => col c y = (true, false)).card ≤ 1 := by
    convert hQ using 2; ext y; simp [col]
  have f1 : ∀ k, k ≤ 1 → k.factorial = 1 := fun k hk => by interval_cases k <;> rfl
  rw [e, e, e, e, f1 _ hP', f1 _ hQ', colS, colR]
  ring

/-- After Step 3 the points with `ε ≠ δ` are fixed, so they are the least points of their cycles. -/
lemma reps_filter_eq (π : Perm (Fin n)) (c : Dat n) (hc : Consistent (tup π c))
    (hP : (colP (tup 1 c)).card ≤ 1) (hQ : (colQ (tup 1 c)).card ≤ 1) :
    (reps π).filter (fun x => c.2.2.1 x ≠ c.2.2.2 x) = colP (tup 1 c) ∪ colQ (tup 1 c) := by
  obtain ⟨h1, h2, -⟩ := hc
  have fixP : ∀ x ∈ colP (tup 1 c), π x = x := by
    intro x hx
    have hx' : π x ∈ colP (tup 1 c) := by
      rw [mem_colP] at hx ⊢
      exact ⟨(h1 x).trans hx.1, (h2 x).trans hx.2⟩
    exact card_le_one.1 hP _ hx' _ hx
  have fixQ : ∀ x ∈ colQ (tup 1 c), π x = x := by
    intro x hx
    have hx' : π x ∈ colQ (tup 1 c) := by
      rw [mem_colQ] at hx ⊢
      exact ⟨(h1 x).trans hx.1, (h2 x).trans hx.2⟩
    exact card_le_one.1 hQ _ hx' _ hx
  ext x
  simp only [reps, mem_filter, mem_univ, true_and, mem_union, mem_colP, mem_colQ]
  constructor
  · rintro ⟨-, hne⟩
    cases h : c.2.2.1 x <;> cases h' : c.2.2.2 x <;> simp_all
  · intro hx
    have hfix : π x = x := by
      rcases hx with hx | hx
      · exact fixP x ((mem_colP _ _ _).2 hx)
      · exact fixQ x ((mem_colQ _ _ _).2 hx)
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [cyc_of_fixed hfix, mem_singleton] at hy; rw [hy]
    · rcases hx with hx | hx <;> simp [hx.1, hx.2]

lemma disjoint_colP_colQ (c : Dat n) : Disjoint (colP (tup 1 c)) (colQ (tup 1 c)) := by
  rw [disjoint_left]; intro x hx hx'
  rw [mem_colP] at hx; rw [mem_colQ] at hx'
  rw [hx.1] at hx'; exact absurd hx'.1 (by simp)

/-- The sign after Step 3: `(-1)^{|P| + |Q|}` times the point factors. -/
lemma sgnE_small (π : Perm (Fin n)) (c : Dat n) (hc : Consistent (tup π c))
    (hP : (colP (tup 1 c)).card ≤ 1) (hQ : (colQ (tup 1 c)).card ≤ 1) :
    sgnE (tup π c) = (-1) ^ ((colP (tup 1 c)).card + (colQ (tup 1 c)).card) * ∏ y, pf (tup 1 c) y := by
  rw [sgnE_eq _ hc, cycPart_eq]
  have : (reps (tup π c).π).filter (fun x => (tup π c).ε x ≠ (tup π c).δ x) = colP (tup 1 c) ∪ colQ (tup 1 c) :=
    reps_filter_eq π c hc hP hQ
  rw [this, card_union_of_disjoint (disjoint_colP_colQ c)]
  rfl

/-- **After Step 3.** The surviving signed size as a sum over colourings, weighted `|S|! |R|!`. -/
theorem step3_sum_eq (n : ℕ) :
    ∑ t ∈ univ.filter (fun t : Tup n => Consistent t ∧ ¬ Big t), sgnE t * wtE t =
      ∑ c ∈ univ.filter (fun c : Dat n => Small c),
        ((colS c).card.factorial * (colR c).card.factorial : ℕ) *
          ((-1) ^ ((colP (tup 1 c)).card + (colQ (tup 1 c)).card) * (∏ y, pf (tup 1 c) y) * wtE (tup 1 c)) := by
  rw [show (univ.filter fun t : Tup n => Consistent t ∧ ¬ Big t) =
      (univ ×ˢ univ).filter (fun t : Perm (Fin n) × Dat n => Consistent (tup t.1 t.2) ∧ ¬ Big (tup t.1 t.2)) from rfl,
    Finset.sum_filter, Finset.sum_product_right]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun c : Dat n => Small c)]
  dsimp only
  have hzero : ∑ c ∈ univ.filter (fun c : Dat n => ¬ Small c), ∑ π : Perm (Fin n),
      (if Consistent (tup π c) ∧ ¬ Big (tup π c) then sgnE (tup π c) * wtE (tup π c) else 0) = 0 := by
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun π _ => ?_
    refine ite_eq_right_iff.2 fun h => absurd h ?_
    rintro ⟨hcons, hb⟩
    refine (mem_filter.1 hc).2 ⟨hcons.2.2, ?_, ?_⟩
    · by_contra h; exact hb (Or.inl (by rw [colP_tup π 1]; omega))
    · by_contra h; exact hb (Or.inr (by rw [colQ_tup π 1]; omega))
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hAB, hP, hQ⟩ := (mem_filter.1 hc).2
  have hnb : ∀ π, ¬ Big (tup π c) := fun π hb => by
    rcases hb with hb | hb
    · rw [colP_tup π 1] at hb; omega
    · rw [colQ_tup π 1] at hb; omega
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl fun π hπ => by
    rw [sgnE_small π c (mem_filter.1 hπ).2.1 hP hQ, show wtE (tup π c) = wtE (tup 1 c) from rfl]]
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (univ.filter fun π : Perm (Fin n) => Consistent (tup π c) ∧ ¬ Big (tup π c)) =
      univ.filter fun π : Perm (Fin n) => col c ∘ π = col c := by
    ext π; simp only [mem_filter, mem_univ, true_and, consistent_iff, hnb, not_false_eq_true, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, hAB⟩⟩
  rw [this, card_colour_perms c hP hQ]

end Commutator84
