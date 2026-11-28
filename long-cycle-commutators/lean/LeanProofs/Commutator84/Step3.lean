import LeanProofs.Commutator84.Step2

/-!
# Section 4, Step 3: at most one `P`-point and one `Q`-point

A point has colour `P` when `(ε, δ) = (+, -)` and `Q` when `(ε, δ) = (-, +)` (`colP`, `colQ`). If there are at least
two `P`-points, let `x < y` be the two smallest and replace `π` by `π ∘ (x y)`; if there are fewer than two `P`-points
but at least two `Q`-points, do the same with the `Q`-points (`step3`). The colours, `A`, `B` and the point factors
do not change, and which rule applies depends only on the sizes of the colour classes, so this is an involution.

The sign changes: the cycles through points with `ε = δ` (colours `S`, `R`) are the same for `π` and `π ∘ (x y)`
(`cyc_mul_swap`), and the total number of cycles changes parity (`neg_one_pow_ncyc_mul_swap`), so the number of
cycles with `ε ≠ δ`, whose parity is the cycle part of the sign, changes parity too.

`E_eq_step3`: the signed size of `𝓔_n` is the signed size of its consistent tuples with at most one `P`-point and
at most one `Q`-point.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {n : ℕ}

/-- The points of colour `P = (+, -)`. -/
def colP (t : Tup n) : Finset (Fin n) := univ.filter fun y => t.ε y = false ∧ t.δ y = true
/-- The points of colour `Q = (-, +)`. -/
def colQ (t : Tup n) : Finset (Fin n) := univ.filter fun y => t.ε y = true ∧ t.δ y = false

/-- Step 3 applies. -/
def Big (t : Tup n) : Prop := 2 ≤ (colP t).card ∨ 2 ≤ (colQ t).card

instance : DecidablePred (Big (n := n)) := fun _ => by unfold Big; infer_instance

/-- The colour class Step 3 acts on. -/
def cls (t : Tup n) : Finset (Fin n) := if 2 ≤ (colP t).card then colP t else colQ t

lemma two_le_cls {t : Tup n} (h : Big t) : 2 ≤ (cls t).card := by
  unfold cls; split_ifs with hP
  · exact hP
  · exact h.resolve_left hP

lemma cls_nonempty {t : Tup n} (h : Big t) : (cls t).Nonempty := card_pos.1 (by have := two_le_cls h; omega)

/-- The two smallest points of the class. -/
def px (t : Tup n) (h : Big t) : Fin n := (cls t).min' (cls_nonempty h)

lemma px_mem {t : Tup n} (h : Big t) : px t h ∈ cls t := min'_mem _ _

lemma erase_nonempty {t : Tup n} (h : Big t) : ((cls t).erase (px t h)).Nonempty :=
  card_pos.1 (by rw [card_erase_of_mem (px_mem h)]; have := two_le_cls h; omega)

def py (t : Tup n) (h : Big t) : Fin n := ((cls t).erase (px t h)).min' (erase_nonempty h)

lemma px_ne_py {t : Tup n} (h : Big t) : px t h ≠ py t h := fun he => by
  have hm : py t h ∈ (cls t).erase (px t h) := min'_mem _ (erase_nonempty h)
  rw [← he] at hm
  exact notMem_erase _ _ hm

lemma py_mem {t : Tup n} (h : Big t) : py t h ∈ cls t := mem_of_mem_erase (min'_mem _ _)

/-- Two points of the same class have the same signs. -/
lemma same_colour {t : Tup n} {x y : Fin n} (hx : x ∈ cls t) (hy : y ∈ cls t) : t.ε x = t.ε y ∧ t.δ x = t.δ y := by
  unfold cls at hx hy
  split_ifs at hx hy <;> simp only [colP, colQ, mem_filter, mem_univ, true_and] at hx hy <;>
    exact ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

/-- The involution of Step 3. -/
def step3 (t : Tup n) (h : Big t) : Tup n := (t.π * swap (px t h) (py t h), t.A, t.B, t.ε, t.δ)

lemma step3_colP (t : Tup n) (h : Big t) : colP (step3 t h) = colP t := rfl
lemma step3_colQ (t : Tup n) (h : Big t) : colQ (step3 t h) = colQ t := rfl
lemma step3_cls (t : Tup n) (h : Big t) : cls (step3 t h) = cls t := rfl
lemma big_step3 (t : Tup n) (h : Big t) : Big (step3 t h) := h
lemma step3_px (t : Tup n) (h : Big t) : px (step3 t h) (big_step3 t h) = px t h := rfl
lemma step3_py (t : Tup n) (h : Big t) : py (step3 t h) (big_step3 t h) = py t h := rfl

lemma step3_step3 (t : Tup n) (h : Big t) : step3 (step3 t h) (big_step3 t h) = t := by
  refine Prod.ext ?_ rfl
  show t.π * swap (px t h) (py t h) * swap (px (step3 t h) (big_step3 t h)) (py (step3 t h) (big_step3 t h)) = t.π
  rw [step3_px, step3_py, mul_assoc, swap_mul_self, mul_one]

lemma swap_const {b : Fin n → Bool} {x y : Fin n} (hxy : b x = b y) (z : Fin n) : b (swap x y z) = b z := by
  rw [swap_apply_def]; split_ifs with h1 h2 <;> simp [*]

lemma consistent_step3 (t : Tup n) (h : Big t) (hc : Consistent t) : Consistent (step3 t h) := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨he, hd⟩ := same_colour (px_mem h) (py_mem h)
  refine ⟨fun z => ?_, fun z => ?_, h3⟩
  · show t.ε (t.π (swap _ _ z)) = t.ε z; rw [h1, swap_const he]
  · show t.δ (t.π (swap _ _ z)) = t.δ z; rw [h2, swap_const hd]

/-! ## The cycles through points with `ε = δ` do not change -/

lemma iterate_agree {π π' : Perm (Fin n)} {z : Fin n} (h : ∀ w ∈ cyc π z, π' w = π w) :
    ∀ k : ℕ, (π' ^ k) z = (π ^ k) z ∧ (π ^ k) z ∈ cyc π z
  | 0 => ⟨rfl, mem_cyc_self _ _⟩
  | k + 1 => by
      obtain ⟨ih, hm⟩ := iterate_agree h k
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, h _ hm]
      exact ⟨rfl, apply_mem_cyc_iff.2 hm⟩

lemma cyc_agree {π π' : Perm (Fin n)} {z : Fin n} (h : ∀ w ∈ cyc π z, π' w = π w) : cyc π' z = cyc π z := by
  ext w
  rw [mem_cyc, mem_cyc]
  constructor
  · intro hw
    obtain ⟨k, -, rfl⟩ := hw.exists_pow_eq'
    rw [(iterate_agree h k).1]; exact mem_cyc.1 (iterate_agree h k).2
  · intro hw
    obtain ⟨k, -, rfl⟩ := hw.exists_pow_eq'
    rw [← (iterate_agree h k).1]; exact ⟨k, by simp⟩

/-- The `±1` of a point: `-1` exactly when `ε ≠ δ`. -/
lemma sgn_mul_sgn (a b : Bool) : sgn a * sgn b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [sgn]

lemma cycPart_eq (t : Tup n) : cycPart t = (-1) ^ ((reps t.π).filter fun x => t.ε x ≠ t.δ x).card := by
  rw [cycPart, ← prod_filter_mul_prod_filter_not (reps t.π) fun x => t.ε x ≠ t.δ x]
  have h1 : ∏ x ∈ (reps t.π).filter (fun x => t.ε x ≠ t.δ x), sgn (t.ε x) * sgn (t.δ x)
      = ∏ x ∈ (reps t.π).filter (fun x => t.ε x ≠ t.δ x), (-1 : ℤ) :=
    prod_congr rfl fun x hx => by simp [sgn_mul_sgn, (mem_filter.1 hx).2]
  have h2 : ∏ x ∈ (reps t.π).filter (fun x => ¬ (t.ε x ≠ t.δ x)), sgn (t.ε x) * sgn (t.δ x)
      = ∏ x ∈ (reps t.π).filter (fun x => ¬ (t.ε x ≠ t.δ x)), (1 : ℤ) :=
    prod_congr rfl fun x hx => by simp [sgn_mul_sgn, not_not.1 (mem_filter.1 hx).2]
  rw [h1, h2]; simp

lemma reps_eq_step3 (t : Tup n) (h : Big t) (hc : Consistent t) :
    (reps (step3 t h).π).filter (fun x => ¬ (t.ε x ≠ t.δ x)) = (reps t.π).filter (fun x => ¬ (t.ε x ≠ t.δ x)) := by
  obtain ⟨h1, h2, -⟩ := hc
  have hcls : ∀ w, t.ε w = t.δ w → w ≠ px t h ∧ w ≠ py t h := by
    intro w hw
    have key : ∀ v ∈ cls t, t.ε v ≠ t.δ v := by
      intro v hv; unfold cls at hv
      split_ifs at hv <;> simp only [colP, colQ, mem_filter, mem_univ, true_and] at hv <;> simp [hv.1, hv.2]
    exact ⟨fun e => key _ (px_mem h) (e ▸ hw), fun e => key _ (py_mem h) (e ▸ hw)⟩
  have hagree : ∀ z, t.ε z = t.δ z → cyc (step3 t h).π z = cyc t.π z := by
    intro z hz
    refine cyc_agree fun w hw => ?_
    have hw' : t.ε w = t.δ w := by
      rw [const_of_sameCycle h1 hw, const_of_sameCycle h2 hw]; exact hz
    show t.π (swap _ _ w) = t.π w
    rw [swap_apply_of_ne_of_ne (hcls w hw').1 (hcls w hw').2]
  ext z
  simp only [reps, mem_filter, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨hr, hz⟩; exact ⟨fun y hy => hr y (by rw [hagree z hz]; exact hy), hz⟩
  · rintro ⟨hr, hz⟩; exact ⟨fun y hy => hr y (by rw [← hagree z hz]; exact hy), hz⟩

lemma cycPart_step3 (t : Tup n) (h : Big t) (hc : Consistent t) : cycPart (step3 t h) = -cycPart t := by
  have hflip := neg_one_pow_ncyc_mul_swap t.π (px_ne_py h)
  rw [← card_reps, ← card_reps] at hflip
  have hs : (step3 t h).π = t.π * swap (px t h) (py t h) := rfl
  rw [← hs] at hflip
  rw [← card_filter_add_card_filter_not (fun x => t.ε x ≠ t.δ x),
    ← card_filter_add_card_filter_not (s := reps t.π) (fun x => t.ε x ≠ t.δ x),
    reps_eq_step3 t h hc, pow_add, pow_add] at hflip
  rw [cycPart_eq, cycPart_eq]
  set b := (-1 : ℤ) ^ ((reps t.π).filter fun x => ¬ (t.ε x ≠ t.δ x)).card
  have hsq : b * b = 1 := by
    simp only [b, ← pow_add, ← two_mul, pow_mul]; simp
  show (-1 : ℤ) ^ ((reps (step3 t h).π).filter fun x => t.ε x ≠ t.δ x).card = _
  set a := (-1 : ℤ) ^ ((reps (step3 t h).π).filter fun x => t.ε x ≠ t.δ x).card
  set c := (-1 : ℤ) ^ ((reps t.π).filter fun x => t.ε x ≠ t.δ x).card
  calc a = a * (b * b) := by rw [hsq, mul_one]
    _ = (a * b) * b := by ring
    _ = -(c * b) * b := by rw [hflip]
    _ = -c * (b * b) := by ring
    _ = -c := by rw [hsq, mul_one]

lemma sgnE_step3 (t : Tup n) (h : Big t) (hc : Consistent t) : sgnE (step3 t h) = -sgnE t := by
  rw [sgnE_eq _ (consistent_step3 t h hc), sgnE_eq _ hc, cycPart_step3 t h hc]
  have : ∏ y, pf (step3 t h) y = ∏ y, pf t y := rfl
  rw [this]; ring

/-- **Step 3.** Only the tuples with at most one `P`-point and at most one `Q`-point survive. -/
theorem E_eq_step3 (n : ℕ) :
    E n = ∑ t ∈ univ.filter (fun t : Tup n => Consistent t ∧ ¬ Big t), sgnE t * wtE t := by
  unfold E
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Tup n => Big t)]
  have hbig : ∑ t ∈ (univ.filter fun t : Tup n => Consistent t).filter (fun t => Big t), sgnE t * wtE t = 0 := by
    refine Finset.sum_involution (fun t ht => step3 t (mem_filter.1 ht).2) ?_ ?_ ?_ ?_
    · intro t ht
      have hc := (mem_filter.1 (mem_filter.1 ht).1).2
      rw [sgnE_step3 t _ hc, show wtE (step3 t (mem_filter.1 ht).2) = wtE t from rfl]; ring
    · intro t ht _ heq
      have h := (mem_filter.1 ht).2
      have := congrArg (fun s : Tup n => s.π (px t h)) heq
      simp only [step3, Tup.π, Perm.mul_apply, swap_apply_left] at this
      exact px_ne_py h (t.π.injective this).symm
    · intro t ht
      obtain ⟨hc, hb⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, consistent_step3 t hb (mem_filter.1 hc).2⟩, big_step3 t hb⟩
    · intro t ht
      exact step3_step3 t _
  rw [hbig, zero_add, Finset.filter_filter]

end Commutator84
