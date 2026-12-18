import Mathlib

/-!
# Lidbetter's two-target box search: an optimal Searcher of support 6 m (m - 1)

Boxes `F ⊕ F` for a finite field `F` with `m` elements: `inl i` (a P-box) takes time `a`, `inr j` (a
Q-box) takes time `b`. The Hider hides two objects in two distinct boxes; the Searcher opens the boxes in
some order and pays the total time spent until both are found.

Section `Game` states the game for any finite set of boxes and proves the criterion (Lidbetter 2013):
for every order, the `t x t y`-weighted total cost over ordered pairs is `pairSum * T - tripleSum / 3`,
so no mixed Searcher strategy does better than `value t` against every pair.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

namespace Lidbetter.AGL

open Finset

section Game

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Time spent until both `x` and `y` are found when the boxes are opened in increasing `pos`. -/
noncomputable def cost (t : X → ℝ) (pos : X → ℕ) (x y : X) : ℝ :=
  ∑ z ∈ univ.filter (fun z => pos z ≤ max (pos x) (pos y)), t z

/-- `∑` over ordered pairs of distinct boxes of `t x t y` (twice `e₂`). -/
noncomputable def pairSum (t : X → ℝ) : ℝ := ∑ x, ∑ y, if x ≠ y then t x * t y else 0

/-- `∑` over ordered triples of distinct boxes of `t x t y t z` (six times `e₃`). -/
noncomputable def tripleSum (t : X → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, if x ≠ y ∧ y ≠ z ∧ x ≠ z then t x * t y * t z else 0

/-- The value `T - e₃ / e₂`. -/
noncomputable def value (t : X → ℝ) : ℝ := (∑ z, t z) - tripleSum t / (3 * pairSum t)

omit [DecidableEq X] in
/-- Time of the boxes opened after both `x` and `y`. -/
lemma cost_eq_sub (t : X → ℝ) (pos : X → ℕ) (x y : X) :
    cost t pos x y = (∑ z, t z) - ∑ z, if max (pos x) (pos y) < pos z then t z else 0 := by
  rw [cost, sum_filter, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : pos z ≤ max (pos x) (pos y)
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Among three distinct boxes exactly one is opened last. -/
lemma last_indicator (pos : X → ℕ) (hpos : Function.Injective pos) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (if max (pos x) (pos y) < pos z then (1 : ℝ) else 0) +
      (if max (pos y) (pos z) < pos x then 1 else 0) +
      (if max (pos x) (pos z) < pos y then 1 else 0) = 1 := by
  have h1 : pos x ≠ pos y := fun h => hxy (hpos h)
  have h2 : pos y ≠ pos z := fun h => hyz (hpos h)
  have h3 : pos x ≠ pos z := fun h => hxz (hpos h)
  simp only [max_lt_iff]
  split_ifs <;> norm_num <;> omega

omit [DecidableEq X] in
lemma sum3_cyc (G : X → X → X → ℝ) : ∑ x, ∑ y, ∑ z, G y z x = ∑ x, ∑ y, ∑ z, G x y z := by
  rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm

omit [DecidableEq X] in
lemma sum3_swap (G : X → X → X → ℝ) : ∑ x, ∑ y, ∑ z, G x z y = ∑ x, ∑ y, ∑ z, G x y z :=
  sum_congr rfl fun _ _ => sum_comm

/-- The triple count behind the criterion: summing `t x t y` times the time after both, over ordered
pairs, counts every ordered triple of distinct boxes once for each of its two orders of the first two,
i.e. one third of `tripleSum`. -/
lemma pair_after_sum (t : X → ℝ) (pos : X → ℕ) (hpos : Function.Injective pos) :
    3 * (∑ x, ∑ y, if x ≠ y then t x * t y *
        (∑ z, if max (pos x) (pos y) < pos z then t z else 0) else 0) = tripleSum t := by
  set L : X → X → X → ℝ := fun x y z => if max (pos x) (pos y) < pos z then 1 else 0 with hL
  set D : X → X → X → ℝ := fun x y z =>
    if x ≠ y ∧ y ≠ z ∧ x ≠ z then t x * t y * t z else 0 with hD
  have Dcyc : ∀ x y z, D x y z = D y z x := by
    intro x y z
    by_cases h : x ≠ y ∧ y ≠ z ∧ x ≠ z
    · rw [hD]; dsimp only
      rw [ite_eq_left h, ite_eq_left ⟨h.2.1, Ne.symm h.2.2, Ne.symm h.1⟩]; ring
    · rw [hD]; dsimp only
      rw [ite_eq_right h, ite_eq_right]
      exact fun h' => h ⟨Ne.symm h'.2.2, h'.1, Ne.symm h'.2.1⟩
  have Dswap : ∀ x y z, D x y z = D x z y := by
    intro x y z
    by_cases h : x ≠ y ∧ y ≠ z ∧ x ≠ z
    · rw [hD]; dsimp only
      rw [ite_eq_left h, ite_eq_left ⟨h.2.2, Ne.symm h.2.1, h.1⟩]; ring
    · rw [hD]; dsimp only
      rw [ite_eq_right h, ite_eq_right]
      exact fun h' => h ⟨h'.2.2, Ne.symm h'.2.1, h'.1⟩
  have key : ∀ x y, (if x ≠ y then t x * t y *
      (∑ z, if max (pos x) (pos y) < pos z then t z else 0) else 0) = ∑ z, D x y z * L x y z := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hD]
    · rw [ite_eq_left hxy, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hD, hL]; dsimp only
      by_cases hz : max (pos x) (pos y) < pos z
      · have hyz : y ≠ z := fun h => by subst h; exact absurd hz (by simp)
        have hxz : x ≠ z := fun h => by subst h; exact absurd hz (by simp)
        rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left ⟨hxy, hyz, hxz⟩]; ring
      · rw [ite_eq_right hz, ite_eq_right hz]; ring
  simp_rw [key]
  have perm1 : ∑ x, ∑ y, ∑ z, D x y z * L y z x = ∑ x, ∑ y, ∑ z, D x y z * L x y z := by
    refine (sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      by rw [Dcyc x y z]).trans ?_
    exact sum3_cyc (fun x y z => D x y z * L x y z)
  have perm2 : ∑ x, ∑ y, ∑ z, D x y z * L x z y = ∑ x, ∑ y, ∑ z, D x y z * L x y z := by
    refine (sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      by rw [Dswap x y z]).trans ?_
    exact sum3_swap (fun x y z => D x y z * L x y z)
  have total : tripleSum t = ∑ x, ∑ y, ∑ z, D x y z * (L x y z + L y z x + L x z y) := by
    rw [tripleSum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases h : x ≠ y ∧ y ≠ z ∧ x ≠ z
    · have hl := last_indicator pos hpos h.1 h.2.1 h.2.2
      simp only [hD, hL, ite_eq_left h]
      rw [hl, mul_one]
    · simp only [hD, ite_eq_right h, zero_mul]
  rw [total]
  simp only [mul_add, sum_add_distrib, perm1, perm2]
  ring

/-- Lidbetter's criterion, weighted form: for every order, `∑_{x ≠ y} t x t y cost = pairSum * value`. -/
theorem hider_identity (t : X → ℝ) (pos : X → ℕ) (hpos : Function.Injective pos)
    (hP : pairSum t ≠ 0) :
    (∑ x, ∑ y, if x ≠ y then t x * t y * cost t pos x y else 0) = pairSum t * value t := by
  have h3 := pair_after_sum t pos hpos
  have split : ∀ x y, (if x ≠ y then t x * t y * cost t pos x y else 0) =
      (if x ≠ y then t x * t y else 0) * (∑ z, t z) -
      (if x ≠ y then t x * t y * (∑ z, if max (pos x) (pos y) < pos z then t z else 0) else 0) := by
    intro x y; rw [cost_eq_sub]; split_ifs <;> ring
  simp_rw [split, sum_sub_distrib, ← sum_mul]
  rw [value, ← pairSum]
  field_simp
  linarith

/-- The criterion for a mixed strategy: the same weighted total, `pairSum * value`. -/
theorem mixture_identity {ι : Type*} [Fintype ι] (t : X → ℝ) (hP : pairSum t ≠ 0)
    (w : ι → ℝ) (o : ι → X → ℕ) (ho : ∀ i, Function.Injective (o i)) (hw1 : ∑ i, w i = 1) :
    (∑ x, ∑ y, if x ≠ y then t x * t y * (∑ i, w i * cost t (o i) x y) else 0) =
      pairSum t * value t := by
  have : ∀ x y, (if x ≠ y then t x * t y * (∑ i, w i * cost t (o i) x y) else 0) =
      ∑ i, w i * (if x ≠ y then t x * t y * cost t (o i) x y else 0) := by
    intro x y; split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    · simp
  simp_rw [this]
  calc _ = ∑ x, ∑ i, ∑ y, w i * (if x ≠ y then t x * t y * cost t (o i) x y else 0) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ i, ∑ x, ∑ y, w i * (if x ≠ y then t x * t y * cost t (o i) x y else 0) := sum_comm
    _ = ∑ i, w i * (pairSum t * value t) := sum_congr rfl fun i _ => by
        rw [← hider_identity t _ (ho i) hP, mul_sum]
        exact sum_congr rfl fun x _ => by rw [mul_sum]
    _ = pairSum t * value t := by rw [← sum_mul, hw1, one_mul]

/-- No mixed Searcher strategy (finitely many orders with probabilities) beats `value t` against
every pair: some pair costs it at least `value t` in expectation. -/
theorem no_better {ι : Type*} [Fintype ι] (t : X → ℝ) (ht : ∀ x, 0 < t x) (hP : 0 < pairSum t)
    (w : ι → ℝ) (o : ι → X → ℕ) (ho : ∀ i, Function.Injective (o i)) (_hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    ∃ x y, x ≠ y ∧ value t ≤ ∑ i, w i * cost t (o i) x y := by
  by_contra hcon
  push Not at hcon
  have hsum := mixture_identity t hP.ne' w o ho hw1
  have hlt : (∑ x, ∑ y, if x ≠ y then t x * t y * (∑ i, w i * cost t (o i) x y) else 0) <
      ∑ x, ∑ y, if x ≠ y then t x * t y * value t else 0 := by
    obtain ⟨x0, y0, hne⟩ : ∃ x y : X, x ≠ y := by
      by_contra h; push Not at h
      have h0 : pairSum t = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by simp [h x y]
      linarith
    apply sum_lt_sum
    · intro x _; apply sum_le_sum; intro y _
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hcon x y h).le (mul_pos (ht x) (ht y)).le
      · exact le_rfl
    · refine ⟨x0, mem_univ _, sum_lt_sum (fun y _ => ?_) ⟨y0, mem_univ _, ?_⟩⟩
      · split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hcon x0 y h).le (mul_pos (ht x0) (ht y)).le
        · exact le_rfl
      · simp only [ne_eq, hne, not_false_eq_true, ite_true]
        exact mul_lt_mul_of_pos_left (hcon x0 y0 hne) (mul_pos (ht x0) (ht y0))
  have : (∑ x, ∑ y, if x ≠ y then t x * t y * value t else 0) = pairSum t * value t := by
    rw [pairSum, sum_mul]; refine sum_congr rfl fun x _ => ?_; rw [sum_mul]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  linarith

end Game

/-! ## Labels from the affine group of a finite field -/

section Labels

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- A fixed bijection of `F` with `{0, …, m-1}`. -/
noncomputable def rk : F ≃ Fin (Fintype.card F) := Fintype.equivFin F

/-- The affine map `x ↦ u x + c` as a bijection. -/
def aff (u : Fˣ) (c : F) : F ≃ F where
  toFun x := u * x + c
  invFun y := (u⁻¹ : Fˣ) * (y - c)
  left_inv x := by simp
  right_inv y := by simp

/-- The label (rank) of box `x` under the affine map `x ↦ u x + c`. -/
noncomputable def lab (u : Fˣ) (c : F) (x : F) : ℕ := (rk F (u * x + c) : ℕ)

variable {F}

lemma lab_lt (u : Fˣ) (c : F) (x : F) : lab F u c x < Fintype.card F := (rk F _).isLt

lemma lab_injective (u : Fˣ) (c : F) : Function.Injective (lab F u c) := by
  intro x y h
  have h1 : rk F (u * x + c) = rk F (u * y + c) := Fin.ext h
  have h2 := (rk F).injective h1
  simpa using h2

/-- Sum over `Fin m` as a sum over `range m`. -/
lemma sum_rk (g : ℕ → ℝ) : ∑ x : F, g (rk F x) = ∑ p ∈ range (Fintype.card F), g p := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (rk F) (fun r => g r)

/-- Each affine labelling is a bijection onto `{0, …, m-1}`. -/
lemma sum_lab (u : Fˣ) (c : F) (g : ℕ → ℝ) :
    ∑ x : F, g (lab F u c x) = ∑ p ∈ range (Fintype.card F), g p := by
  rw [← sum_rk g]
  exact Equiv.sum_comp (aff F u c) (fun y => g (rk F y))

/-- One box: over the `m (m-1)` affine maps its label is uniform, each value `m - 1` times. -/
lemma single_transfer (i : F) (G : ℕ → ℝ) :
    ∑ u : Fˣ, ∑ c : F, G (lab F u c i) =
      (Fintype.card F - 1 : ℝ) * ∑ p ∈ range (Fintype.card F), G p := by
  have h : ∀ u : Fˣ, ∑ c : F, G (lab F u c i) = ∑ p ∈ range (Fintype.card F), G p := by
    intro u
    rw [← sum_rk G]
    exact Equiv.sum_comp (Equiv.addLeft ((u : F) * i)) (fun y => G (rk F y))
  simp_rw [h, sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Two distinct boxes: over the `m (m-1)` affine maps their labels are a uniform ordered pair of
distinct values (sharp 2-transitivity of the affine group). -/
lemma pair_transfer {i i' : F} (hii : i ≠ i') (G : ℕ → ℕ → ℝ) :
    ∑ u : Fˣ, ∑ c : F, G (lab F u c i) (lab F u c i') =
      ∑ p ∈ range (Fintype.card F), ∑ q ∈ range (Fintype.card F), if p ≠ q then G p q else 0 := by
  have hd : (i - i' : F) ≠ 0 := sub_ne_zero.mpr hii
  have step1 : ∑ u : Fˣ, ∑ c : F, G (lab F u c i) (lab F u c i') =
      ∑ x : F, ∑ y : F, if x ≠ y then G (rk F x) (rk F y) else 0 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← sum_filter]
    refine Finset.sum_bij' (fun uc _ => ((uc.1 : F) * i + uc.2, (uc.1 : F) * i' + uc.2))
      (fun xy hxy => (Units.mk0 ((xy.1 - xy.2) / (i - i')) (by
          simp only [mem_filter, mem_univ, true_and] at hxy
          exact div_ne_zero (sub_ne_zero.mpr hxy) hd),
        xy.1 - (xy.1 - xy.2) / (i - i') * i)) ?_ ?_ ?_ ?_ ?_
    · intro uc _
      simp only [mem_filter, mem_univ, true_and, ne_eq, add_left_inj]
      intro h
      exact hii (mul_left_cancel₀ uc.1.ne_zero h)
    · intro xy _; simp
    · intro uc _
      ext
      · simp only [Units.val_mk0]; field_simp; ring
      · simp only; field_simp; ring
    · intro xy hxy
      ext
      · simp only [Units.val_mk0]; field_simp; ring
      · simp only [Units.val_mk0]; field_simp; ring
    · intro uc _; rfl
  rw [step1]
  have step2 : ∑ x : F, ∑ y : F, (if x ≠ y then G (rk F x) (rk F y) else 0) =
      ∑ x : F, ∑ q ∈ range (Fintype.card F), if (rk F x : ℕ) ≠ q then G (rk F x) q else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_rk (fun q => if (rk F x : ℕ) ≠ q then G (rk F x) q else 0)]
    refine sum_congr rfl fun y _ => ?_
    have : (x ≠ y) ↔ ((rk F x : ℕ) ≠ rk F y) := by
      rw [Ne, Ne, Fin.val_inj, (rk F).injective.eq_iff]
    simp only [this]
  rw [step2, sum_rk (fun p => ∑ q ∈ range (Fintype.card F), if p ≠ q then G p q else 0)]

end Labels

/-! ## Words, columns and their orders -/

section Orders

/-- The four words `P^m Q^m`, `Q^m P^m`, `(PQ)^m`, `(QP)^m`. -/
inductive Word | A | B | C | D
  deriving DecidableEq

/-- Position of the P-box of rank `r` in a word of `n` P's and `n` Q's. -/
def fP (n : ℕ) : Word → ℕ → ℕ
  | .A, r => r
  | .B, r => n + r
  | .C, r => 2 * r
  | .D, r => 2 * r + 1

/-- Position of the Q-box of rank `r`. -/
def fQ (n : ℕ) : Word → ℕ → ℕ
  | .A, r => n + r
  | .B, r => r
  | .C, r => 2 * r + 1
  | .D, r => 2 * r

/-- The six columns: a word, and whether the Q-ranks are reversed. -/
inductive Col | A | B | C | Cr | D | Dr
  deriving DecidableEq

instance : Fintype Col :=
  ⟨{.A, .B, .C, .Cr, .D, .Dr}, by intro k; cases k <;> simp⟩

def Col.word : Col → Word
  | .A => .A | .B => .B | .C => .C | .Cr => .C | .D => .D | .Dr => .D

def Col.flip : Col → Bool
  | .Cr => true | .Dr => true | _ => false

/-- The coupling `π`: identity, or the reversal `r ↦ n - 1 - r`. -/
def perm (n : ℕ) (k : Col) (r : ℕ) : ℕ := if k.flip then n - 1 - r else r

lemma perm_lt {n : ℕ} (k : Col) {r : ℕ} (hr : r < n) : perm n k r < n := by
  unfold perm; split_ifs <;> omega

lemma perm_inj {n : ℕ} (k : Col) {r r' : ℕ} (hr : r < n) (hr' : r' < n)
    (h : perm n k r = perm n k r') : r = r' := by
  unfold perm at h; split_ifs at h <;> omega

lemma sum_perm (n : ℕ) (k : Col) (g : ℕ → ℝ) :
    ∑ p ∈ range n, g (perm n k p) = ∑ p ∈ range n, g p := by
  unfold perm
  cases k.flip
  · rfl
  · exact sum_range_reflect g n

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Boxes: `inl i` is a P-box, `inr j` a Q-box. -/
abbrev Box := F ⊕ F

/-- P-boxes take time `a`, Q-boxes time `b`. -/
def times (a b : ℝ) : Box F → ℝ := Sum.elim (fun _ => a) (fun _ => b)

/-- The order of column `k` under the affine map `x ↦ u x + c`: P-box `i` gets P-rank `lab i`,
Q-box `j` gets Q-rank `π (lab j)`, and the word places the ranked boxes. -/
noncomputable def pos (k : Col) (u : Fˣ) (c : F) : Box F → ℕ :=
  Sum.elim (fun i => fP (Fintype.card F) k.word (lab F u c i))
    (fun j => fQ (Fintype.card F) k.word (perm (Fintype.card F) k (lab F u c j)))

variable {F}

@[simp] lemma pos_inl (k : Col) (u : Fˣ) (c : F) (i : F) :
    pos F k u c (Sum.inl i) = fP (Fintype.card F) k.word (lab F u c i) := rfl

@[simp] lemma pos_inr (k : Col) (u : Fˣ) (c : F) (j : F) :
    pos F k u c (Sum.inr j) = fQ (Fintype.card F) k.word (perm (Fintype.card F) k (lab F u c j)) := rfl

/-- Every column and every affine map gives a genuine order of the `2m` boxes. -/
lemma pos_injective (k : Col) (u : Fˣ) (c : F) : Function.Injective (pos F k u c) := by
  have hl := lab_lt (F := F) u c
  have hi := lab_injective (F := F) u c
  rintro (i | j) (i' | j') h <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1; apply hi
    cases hk : k.word <;> simp only [hk, fP] at h <;> omega
  · exfalso
    have := hl i; have := perm_lt (n := Fintype.card F) k (hl j')
    cases hk : k.word <;> simp only [hk, fP, fQ] at h <;> omega
  · exfalso
    have := hl i'; have := perm_lt (n := Fintype.card F) k (hl j)
    cases hk : k.word <;> simp only [hk, fP, fQ] at h <;> omega
  · congr 1; apply hi
    apply perm_inj k (hl j) (hl j')
    cases hk : k.word <;> simp only [hk, fQ] at h <;> omega

/-- `N n f M`: how many of the ranks `0, …, n-1` sit at a position `f r ≤ M`. -/
noncomputable def N (n : ℕ) (f : ℕ → ℕ) (M : ℕ) : ℝ := ∑ r ∈ range n, if f r ≤ M then 1 else 0

lemma N_eq {n : ℕ} {f : ℕ → ℕ} {M : ℕ} (j : ℕ) (hj : j ≤ n) (h : ∀ r < n, f r ≤ M ↔ r < j) :
    N n f M = j := by
  unfold N
  rw [← sum_range_add_sum_Ico _ hj]
  have h1 : ∑ r ∈ range j, (if f r ≤ M then (1 : ℝ) else 0) = j := by
    rw [sum_congr rfl fun r hr => ite_eq_left ((h r (by simp at hr; omega)).mpr (by simpa using hr))]
    simp
  have h2 : ∑ r ∈ Ico j n, (if f r ≤ M then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun r hr => ite_eq_right ?_
    simp only [mem_Ico] at hr
    rw [h r hr.2]; omega
  rw [h1, h2, add_zero]

/-- The cost of a pair under one order: `a` times the P-boxes opened so far plus `b` times the
Q-boxes opened so far. -/
lemma cost_pos (a b : ℝ) (k : Col) (u : Fˣ) (c : F) (x y : Box F) :
    cost (times F a b) (pos F k u c) x y =
      a * N (Fintype.card F) (fP (Fintype.card F) k.word) (max (pos F k u c x) (pos F k u c y)) +
      b * N (Fintype.card F) (fQ (Fintype.card F) k.word) (max (pos F k u c x) (pos F k u c y)) := by
  rw [cost, sum_filter, Fintype.sum_sum_type]
  generalize max (pos F k u c x) (pos F k u c y) = M
  have hP : ∀ i, pos F k u c (Sum.inl i) = fP (Fintype.card F) k.word (lab F u c i) := fun _ => rfl
  have hQ : ∀ j, pos F k u c (Sum.inr j) =
      fQ (Fintype.card F) k.word (perm (Fintype.card F) k (lab F u c j)) := fun _ => rfl
  simp only [hP, hQ, times, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [N, mul_sum, ← sum_lab u c (fun r => a * if fP (Fintype.card F) k.word r ≤ M then 1 else 0)]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  · rw [N, mul_sum, ← sum_perm (Fintype.card F) k
      (fun r => b * if fQ (Fintype.card F) k.word r ≤ M then 1 else 0),
      ← sum_lab u c (fun r => b * if fQ (Fintype.card F) k.word (perm (Fintype.card F) k r) ≤ M
        then 1 else 0)]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

end Orders

/-! ## Cost of a pair as a function of the ranks -/

section Pointwise

/-- The shape of every rank-cost below: `α max(p,q) + β + γ [q<p] + δ [p<q] + ε p + ζ q`. -/
noncomputable def pq (α β γ δ ε ζ : ℝ) (p q : ℕ) : ℝ :=
  α * (max p q : ℕ) + β + γ * (if q < p then 1 else 0) + δ * (if p < q then 1 else 0) + ε * p + ζ * q

/-- Cost of two P-boxes of ranks `p, q`. -/
noncomputable def ppF (n : ℕ) (a b : ℝ) : Word → ℕ → ℕ → ℝ
  | .A => pq a a 0 0 0 0
  | .B => pq a (a + b * n) 0 0 0 0
  | .C => pq (a + b) a 0 0 0 0
  | .D => pq (a + b) (a + b) 0 0 0 0

/-- Cost of two Q-boxes of ranks `p, q`. -/
noncomputable def qqF (n : ℕ) (a b : ℝ) : Word → ℕ → ℕ → ℝ
  | .A => pq b (b + a * n) 0 0 0 0
  | .B => pq b b 0 0 0 0
  | .C => pq (a + b) (a + b) 0 0 0 0
  | .D => pq (a + b) b 0 0 0 0

/-- Cost of a P-box of rank `p` and a Q-box of rank `q`. -/
noncomputable def pqF (n : ℕ) (a b : ℝ) : Word → ℕ → ℕ → ℝ
  | .A => pq 0 (a * n + b) 0 0 0 b
  | .B => pq 0 (b * n + a) 0 0 a 0
  | .C => pq (a + b) (a + b) (-b) 0 0 0
  | .D => pq (a + b) (a + b) 0 (-a) 0 0

variable {n : ℕ} (a b : ℝ)

lemma pp_point (w : Word) {p q : ℕ} (hp : p < n) (hq : q < n) :
    a * N n (fP n w) (max (fP n w p) (fP n w q)) + b * N n (fQ n w) (max (fP n w p) (fP n w q)) =
      ppF n a b w p q := by
  cases w
  · rw [N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP]; omega),
      N_eq 0 (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [ppF, pq]; push_cast; ring
  · rw [N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP]; omega),
      N_eq n le_rfl (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [ppF, pq]; push_cast; ring
  · rw [N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP]; omega),
      N_eq (max p q) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [ppF, pq]; push_cast; ring
  · rw [N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP]; omega),
      N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [ppF, pq]; push_cast; ring

lemma qq_point (w : Word) {p q : ℕ} (hp : p < n) (hq : q < n) :
    a * N n (fP n w) (max (fQ n w p) (fQ n w q)) + b * N n (fQ n w) (max (fQ n w p) (fQ n w q)) =
      qqF n a b w p q := by
  cases w
  · rw [N_eq n le_rfl (fun r _ => by simp only [fP, fQ]; omega),
      N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fQ]; omega)]
    simp only [qqF, pq]; push_cast; ring
  · rw [N_eq 0 (by omega) (fun r _ => by simp only [fP, fQ]; omega),
      N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fQ]; omega)]
    simp only [qqF, pq]; push_cast; ring
  · rw [N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
      N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fQ]; omega)]
    simp only [qqF, pq]; push_cast; ring
  · rw [N_eq (max p q) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
      N_eq (max p q + 1) (by omega) (fun r _ => by simp only [fQ]; omega)]
    simp only [qqF, pq]; push_cast; ring

lemma pq_point (w : Word) {p q : ℕ} (hp : p < n) (hq : q < n) :
    a * N n (fP n w) (max (fP n w p) (fQ n w q)) + b * N n (fQ n w) (max (fP n w p) (fQ n w q)) =
      pqF n a b w p q := by
  cases w
  · rw [N_eq n le_rfl (fun r _ => by simp only [fP, fQ]; omega),
      N_eq (q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [pqF, pq]; push_cast; ring
  · rw [N_eq (p + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
      N_eq n le_rfl (fun r _ => by simp only [fP, fQ]; omega)]
    simp only [pqF, pq]; push_cast; ring
  · rcases lt_or_ge q p with h | h
    · rw [N_eq (p + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
        N_eq p (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
      simp only [pqF, pq, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), max_eq_left h.le]; push_cast; ring
    · rw [N_eq (q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
        N_eq (q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
      simp only [pqF, pq, ite_eq_right (not_lt.mpr h), max_eq_right h]; push_cast; ring
  · rcases lt_or_ge p q with h | h
    · rw [N_eq q (by omega) (fun r _ => by simp only [fP, fQ]; omega),
        N_eq (q + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
      simp only [pqF, pq, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), max_eq_right h.le]; push_cast; ring
    · rw [N_eq (p + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega),
        N_eq (p + 1) (by omega) (fun r _ => by simp only [fP, fQ]; omega)]
      simp only [pqF, pq, ite_eq_right (not_lt.mpr h), max_eq_left h]; push_cast; ring

end Pointwise

/-! ## Sums of rank-costs -/

section Sums

lemma sum_sq_succ (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), f p q =
      ∑ p ∈ range n, ∑ q ∈ range n, f p q + ∑ p ∈ range n, f p n + ∑ q ∈ range n, f n q + f n n := by
  simp only [sum_range_succ, sum_add_distrib]; ring

lemma sum_id (n : ℕ) : ∑ p ∈ range n, (p : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma full_max (n : ℕ) :
    ∑ p ∈ range n, ∑ q ∈ range n, ((max p q : ℕ) : ℝ) = n * (n - 1) * (4 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_sq_succ, ih]
    have h1 : ∑ p ∈ range n, ((max p n : ℕ) : ℝ) = n * n := by
      rw [sum_congr rfl fun p hp => by rw [max_eq_right (mem_range.mp hp).le]]; simp
    have h2 : ∑ q ∈ range n, ((max n q : ℕ) : ℝ) = n * n := by
      rw [sum_congr rfl fun q hq => by rw [max_eq_left (mem_range.mp hq).le]]; simp
    rw [h1, h2, max_self]; push_cast; ring

lemma full_gt (n : ℕ) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if q < p then (1 : ℝ) else 0) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_sq_succ, ih]
    have h1 : ∑ p ∈ range n, (if n < p then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun p hp => ite_eq_right (by simp at hp; omega)
    have h2 : ∑ q ∈ range n, (if q < n then (1 : ℝ) else 0) = n := by
      rw [sum_congr rfl fun q hq => ite_eq_left (mem_range.mp hq)]; simp
    rw [h1, h2, ite_eq_right (lt_irrefl n)]; push_cast; ring

lemma full_lt (n : ℕ) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if p < q then (1 : ℝ) else 0) = n * (n - 1) / 2 := by
  rw [sum_comm]; exact full_gt n

lemma full_p (n : ℕ) : ∑ p ∈ range n, ∑ _q ∈ range n, (p : ℝ) = n * (n * (n - 1) / 2) := by
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_id]

lemma full_q (n : ℕ) : ∑ _p ∈ range n, ∑ q ∈ range n, (q : ℝ) = n * (n * (n - 1) / 2) := by
  rw [sum_comm]; exact full_p n

/-- Sum of a rank-cost over all `n²` pairs of ranks. -/
lemma sum_full (α β γ δ ε ζ : ℝ) (n : ℕ) :
    ∑ p ∈ range n, ∑ q ∈ range n, pq α β γ δ ε ζ p q =
      α * (n * (n - 1) * (4 * n + 1) / 6) + β * n ^ 2 + (γ + δ) * (n * (n - 1) / 2) +
        (ε + ζ) * (n * (n * (n - 1) / 2)) := by
  simp only [pq, sum_add_distrib, ← mul_sum, full_max, full_gt, full_lt, full_p, full_q]
  simp; ring

/-- Sum of a rank-cost over equal ranks. -/
lemma sum_diag (α β γ δ ε ζ : ℝ) (n : ℕ) :
    ∑ p ∈ range n, pq α β γ δ ε ζ p p = α * (n * (n - 1) / 2) + β * n + (ε + ζ) * (n * (n - 1) / 2) := by
  simp only [pq, max_self, lt_irrefl, ite_false, mul_zero, add_zero, sum_add_distrib, ← mul_sum, sum_id]
  simp; ring

/-- Sum over ordered pairs of distinct ranks. -/
lemma sum_off (α β γ δ ε ζ : ℝ) (n : ℕ) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then pq α β γ δ ε ζ p q else 0) =
      ∑ p ∈ range n, ∑ q ∈ range n, pq α β γ δ ε ζ p q - ∑ p ∈ range n, pq α β γ δ ε ζ p p := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hsplit : ∑ q ∈ range n, pq α β γ δ ε ζ p q = ∑ q ∈ range n,
      ((if p ≠ q then pq α β γ δ ε ζ p q else 0) + (if p = q then pq α β γ δ ε ζ p q else 0)) :=
    sum_congr rfl fun q _ => by by_cases h : p = q <;> simp [h]
  rw [hsplit, sum_add_distrib, sum_ite_eq, ite_eq_left hp]

/-- `X n = ∑ max(p, n-1-p)`, the anti-diagonal sum of ranks. -/
noncomputable def X (n : ℕ) : ℝ := ∑ p ∈ range n, ((max p (n - 1 - p) : ℕ) : ℝ)

/-- `K n = #{p < n : n-1-p < p}`. -/
noncomputable def K (n : ℕ) : ℝ := ∑ p ∈ range n, if n - 1 - p < p then 1 else 0

lemma X_add_two (n : ℕ) : X (n + 2) = X n + 3 * n + 2 := by
  unfold X
  rw [sum_range_succ', sum_range_succ]
  have : ∀ p ∈ range n, ((max (p + 1) (n + 2 - 1 - (p + 1)) : ℕ) : ℝ) =
      ((max p (n - 1 - p) : ℕ) : ℝ) + 1 := by
    intro p hp
    have hp := mem_range.mp hp
    have : max (p + 1) (n + 2 - 1 - (p + 1)) = max p (n - 1 - p) + 1 := by omega
    rw [this]; push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib]
  have e1 : max (n + 1) (n + 2 - 1 - (n + 1)) = n + 1 := by omega
  have e2 : max 0 (n + 2 - 1 - 0) = n + 1 := by omega
  rw [e1, e2]; simp; ring

lemma K_add_two (n : ℕ) : K (n + 2) = K n + 1 := by
  unfold K
  rw [sum_range_succ', sum_range_succ]
  have : ∀ p ∈ range n, (if n + 2 - 1 - (p + 1) < p + 1 then (1 : ℝ) else 0) =
      if n - 1 - p < p then 1 else 0 := by
    intro p hp
    have hp := mem_range.mp hp
    have : (n + 2 - 1 - (p + 1) < p + 1) ↔ (n - 1 - p < p) := by omega
    simp only [this]
  rw [sum_congr rfl this]
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring

lemma X_even (h : ℕ) : X (2 * h) = h * (3 * h - 1) := by
  induction h with
  | zero => simp [X]
  | succ h ih => rw [show 2 * (h + 1) = 2 * h + 2 by ring, X_add_two, ih]; push_cast; ring

lemma X_odd (h : ℕ) : X (2 * h + 1) = 3 * h ^ 2 + 2 * h := by
  induction h with
  | zero => simp [X]
  | succ h ih => rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 2 by ring, X_add_two, ih]; push_cast; ring

lemma K_even (h : ℕ) : K (2 * h) = h := by
  induction h with
  | zero => simp [K]
  | succ h ih => rw [show 2 * (h + 1) = 2 * h + 2 by ring, K_add_two, ih]; push_cast; ring

lemma K_odd (h : ℕ) : K (2 * h + 1) = h := by
  induction h with
  | zero => simp [K]
  | succ h ih => rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 2 by ring, K_add_two, ih]; push_cast; ring

/-- Sum of a rank-cost over reversed ranks `q = n-1-p`. -/
lemma sum_anti (α β γ δ ε ζ : ℝ) (n : ℕ) :
    ∑ p ∈ range n, pq α β γ δ ε ζ p (n - 1 - p) =
      α * X n + β * n + (γ + δ) * K n + (ε + ζ) * (n * (n - 1) / 2) := by
  have hK : ∑ p ∈ range n, (if p < n - 1 - p then (1 : ℝ) else 0) = K n := by
    unfold K
    rw [← sum_range_reflect]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_range.mp hp
    have : (n - 1 - p < n - 1 - (n - 1 - p)) ↔ (n - 1 - p < p) := by omega
    simp only [this]
  have hq : ∑ p ∈ range n, ((n - 1 - p : ℕ) : ℝ) = n * (n - 1) / 2 := by
    rw [sum_range_reflect (fun p => (p : ℝ)) n, sum_id]
  simp only [pq, sum_add_distrib, ← mul_sum, hK, hq, sum_id]
  simp only [X, K, sum_const, card_range, nsmul_eq_mul]; ring

end Sums

/-! ## Totals over the affine group, per column and pair type -/

section Totals

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : ℝ)

local notation "n" => Fintype.card F

lemma cost_comm (t : Box F → ℝ) (pos : Box F → ℕ) (x y : Box F) :
    cost t pos x y = cost t pos y x := by
  rw [cost, cost, max_comm]

/-- Relabelling both ranks by the coupling keeps the set of distinct pairs. -/
lemma sum_off_perm (k : Col) (H : ℕ → ℕ → ℝ) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then H (perm n k p) (perm n k q) else 0) =
      ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then H p q else 0) := by
  set G : ℕ → ℕ → ℝ := fun x y => if x ≠ y then H x y else 0
  have h1 : ∀ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then H (perm n k p) (perm n k q) else 0) =
      ∑ q ∈ range n, G (perm n k p) (perm n k q) := by
    intro p hp
    refine sum_congr rfl fun q hq => ?_
    have hpq : (p ≠ q) ↔ (perm n k p ≠ perm n k q) :=
      ⟨fun h h' => h (perm_inj k (mem_range.mp hp) (mem_range.mp hq) h'), fun h h' => h (h' ▸ rfl)⟩
    simp only [G, hpq]
  rw [sum_congr rfl h1]
  calc ∑ p ∈ range n, ∑ q ∈ range n, G (perm n k p) (perm n k q)
      = ∑ p ∈ range n, ∑ q ∈ range n, G (perm n k p) q :=
        sum_congr rfl fun p _ => sum_perm n k (fun q => G (perm n k p) q)
    _ = ∑ p ∈ range n, ∑ q ∈ range n, G p q := sum_perm n k (fun p => ∑ q ∈ range n, G p q)

lemma tot_PP (k : Col) {i i' : F} (h : i ≠ i') :
    ∑ u : Fˣ, ∑ c : F, cost (times F a b) (pos F k u c) (Sum.inl i) (Sum.inl i') =
      ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then ppF n a b k.word p q else 0) := by
  simp only [cost_pos, pos_inl]
  rw [pair_transfer h (fun p q => a * N n (fP n k.word) (max (fP n k.word p) (fP n k.word q)) +
    b * N n (fQ n k.word) (max (fP n k.word p) (fP n k.word q)))]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  split_ifs
  · exact pp_point a b k.word (mem_range.mp hp) (mem_range.mp hq)
  · rfl

lemma tot_QQ (k : Col) {j j' : F} (h : j ≠ j') :
    ∑ u : Fˣ, ∑ c : F, cost (times F a b) (pos F k u c) (Sum.inr j) (Sum.inr j') =
      ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then qqF n a b k.word p q else 0) := by
  simp only [cost_pos, pos_inr]
  rw [pair_transfer h (fun p q => a * N n (fP n k.word)
      (max (fQ n k.word (perm n k p)) (fQ n k.word (perm n k q))) +
    b * N n (fQ n k.word) (max (fQ n k.word (perm n k p)) (fQ n k.word (perm n k q))))]
  rw [← sum_off_perm k (qqF n a b k.word)]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  split_ifs
  · exact qq_point a b k.word (perm_lt k (mem_range.mp hp)) (perm_lt k (mem_range.mp hq))
  · rfl

lemma tot_M (k : Col) (i : F) :
    ∑ u : Fˣ, ∑ c : F, cost (times F a b) (pos F k u c) (Sum.inl i) (Sum.inr i) =
      (n - 1 : ℝ) * ∑ p ∈ range n, pqF n a b k.word p (perm n k p) := by
  simp only [cost_pos, pos_inl, pos_inr]
  rw [single_transfer i (fun p => a * N n (fP n k.word) (max (fP n k.word p) (fQ n k.word (perm n k p))) +
    b * N n (fQ n k.word) (max (fP n k.word p) (fQ n k.word (perm n k p))))]
  congr 1
  exact sum_congr rfl fun p hp => pq_point a b k.word (mem_range.mp hp) (perm_lt k (mem_range.mp hp))

lemma tot_U (k : Col) {i j : F} (h : i ≠ j) :
    ∑ u : Fˣ, ∑ c : F, cost (times F a b) (pos F k u c) (Sum.inl i) (Sum.inr j) =
      ∑ p ∈ range n, ∑ q ∈ range n, pqF n a b k.word p q -
        ∑ p ∈ range n, pqF n a b k.word p (perm n k p) := by
  simp only [cost_pos, pos_inl, pos_inr]
  rw [pair_transfer h (fun p q => a * N n (fP n k.word) (max (fP n k.word p) (fQ n k.word (perm n k q))) +
    b * N n (fQ n k.word) (max (fP n k.word p) (fQ n k.word (perm n k q))))]
  have : ∀ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then a * N n (fP n k.word)
      (max (fP n k.word p) (fQ n k.word (perm n k q))) + b * N n (fQ n k.word)
      (max (fP n k.word p) (fQ n k.word (perm n k q))) else 0) =
      ∑ q ∈ range n, pqF n a b k.word p q - pqF n a b k.word p (perm n k p) := by
    intro p hp
    have hsplit : ∑ q ∈ range n, pqF n a b k.word p (perm n k q) = ∑ q ∈ range n,
        ((if p ≠ q then pqF n a b k.word p (perm n k q) else 0) +
          (if p = q then pqF n a b k.word p (perm n k q) else 0)) :=
      sum_congr rfl fun q _ => by by_cases h : p = q <;> simp [h]
    rw [← sum_perm n k (pqF n a b k.word p), hsplit, sum_add_distrib, sum_ite_eq, ite_eq_left hp,
      add_sub_cancel_right]
    refine sum_congr rfl fun q hq => ?_
    split_ifs
    · exact pq_point a b k.word (mem_range.mp hp) (perm_lt k (mem_range.mp hq))
    · rfl
  rw [sum_congr rfl this, sum_sub_distrib]

end Totals

/-! ## The value for `m` boxes of time `a` and `m` of time `b` -/

section Value

variable {F : Type*} [Fintype F] [DecidableEq F]

local notation "n" => Fintype.card F

lemma cnt2 (c : ℝ) : ∑ x : F, ∑ y : F, (if x ≠ y then c else 0) = n * (n - 1) * c := by
  have : ∀ x : F, ∑ y : F, (if x ≠ y then c else 0) = (n - 1) * c := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun y : F => x ≠ y) = univ.erase x := by ext y; simp [eq_comm]
    rw [this, card_erase_of_mem (mem_univ x), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩)]; simp
  simp_rw [this, sum_const, card_univ, nsmul_eq_mul]; ring

lemma cnt3 (c : ℝ) : ∑ x : F, ∑ y : F, ∑ z : F, (if x ≠ y ∧ y ≠ z ∧ x ≠ z then c else 0) =
    n * (n - 1) * (n - 2) * c := by
  have : ∀ x y : F, ∑ z : F, (if x ≠ y ∧ y ≠ z ∧ x ≠ z then c else 0) =
      if x ≠ y then (n - 2) * c else 0 := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [ite_eq_left hxy, ← sum_filter, sum_const, nsmul_eq_mul]
      have : (univ.filter fun z : F => x ≠ y ∧ y ≠ z ∧ x ≠ z) = (univ.erase x).erase y := by
        ext z; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
      rw [this, card_erase_of_mem (by simpa using Ne.symm hxy), card_erase_of_mem (mem_univ x),
        card_univ]
      have h2 : 2 ≤ n := by
        have := Fintype.card_le_of_injective (fun b : Bool => if b then x else y)
          (by intro b b'; cases b <;> cases b' <;> simp [hxy, Ne.symm hxy])
        simpa using this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  simp_rw [this]
  rw [cnt2]; ring

/-- Blocks of an ordered-pair sum over `F ⊕ F`. -/
lemma pair_blocks (a b : ℝ) (G : Box F → Box F → ℝ) :
    (∑ x, ∑ y, if x ≠ y then times F a b x * times F a b y * G x y else 0) =
      a ^ 2 * ∑ i : F, ∑ i' : F, (if i ≠ i' then G (Sum.inl i) (Sum.inl i') else 0) +
      a * b * ∑ i : F, ∑ j : F, G (Sum.inl i) (Sum.inr j) +
      a * b * ∑ j : F, ∑ i : F, G (Sum.inr j) (Sum.inl i) +
      b ^ 2 * ∑ j : F, ∑ j' : F, (if j ≠ j' then G (Sum.inr j) (Sum.inr j') else 0) := by
  simp only [Fintype.sum_sum_type, times, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true, ite_true, mul_sum]
  have e : ∀ (u v : F) (c d : ℝ), (if ¬u = v then c * d else 0) = c * if ¬u = v then d else 0 := by
    intro u v c d; split_ifs <;> simp
  simp only [e, ← mul_sum, sum_add_distrib]
  ring

lemma pairSum_times (a b : ℝ) :
    pairSum (times F a b) = n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b := by
  have := pair_blocks (F := F) a b (fun _ _ => 1)
  simp only [mul_one] at this
  rw [pairSum, this]
  simp only [cnt2, sum_const, card_univ, nsmul_eq_mul]; ring

lemma tripleSum_times (a b : ℝ) :
    tripleSum (times F a b) = n * (n - 1) * (n - 2) * (a ^ 3 + b ^ 3) +
      3 * n ^ 2 * (n - 1) * (a ^ 2 * b + a * b ^ 2) := by
  rw [tripleSum]
  simp only [Fintype.sum_sum_type, times, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and, and_true]
  have c1 : ∀ (x : F) (c : ℝ), ∑ y : F, (if ¬x = y then c else 0) = (n - 1) * c := by
    intro x c
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun y : F => ¬x = y) = univ.erase x := by ext y; simp [eq_comm]
    rw [this, card_erase_of_mem (mem_univ x), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩)]; simp
  have c3 : ∀ c : ℝ, ∑ x : F, ∑ y : F, ∑ z : F, (if ¬x = y ∧ ¬y = z ∧ ¬x = z then c else 0) =
      n * (n - 1) * (n - 2) * c := fun c => by simpa only [ne_eq] using cnt3 (F := F) c
  simp only [sum_add_distrib, c3, c1, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

end Value

/-! ## Per-word averages -/

section Averages

/-- Average cost of two P-boxes, by word: `α (2n-1)/3 + β`. -/
noncomputable def ppAvg (n a b : ℝ) : Word → ℝ
  | .A => a * (2 * n - 1) / 3 + a
  | .B => a * (2 * n - 1) / 3 + (a + b * n)
  | .C => (a + b) * (2 * n - 1) / 3 + a
  | .D => (a + b) * (2 * n - 1) / 3 + (a + b)

noncomputable def qqAvg (n a b : ℝ) : Word → ℝ
  | .A => b * (2 * n - 1) / 3 + (b + a * n)
  | .B => b * (2 * n - 1) / 3 + b
  | .C => (a + b) * (2 * n - 1) / 3 + (a + b)
  | .D => (a + b) * (2 * n - 1) / 3 + b

lemma tot_pp_closed (n : ℕ) (a b : ℝ) (w : Word) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then ppF n a b w p q else 0) =
      n * (n - 1) * ppAvg n a b w := by
  cases w <;> simp only [ppF] <;> rw [sum_off, sum_full, sum_diag] <;> simp only [ppAvg] <;> ring

lemma tot_qq_closed (n : ℕ) (a b : ℝ) (w : Word) :
    ∑ p ∈ range n, ∑ q ∈ range n, (if p ≠ q then qqF n a b w p q else 0) =
      n * (n - 1) * qqAvg n a b w := by
  cases w <;> simp only [qqF] <;> rw [sum_off, sum_full, sum_diag] <;> simp only [qqAvg] <;> ring

/-- Sum of the mixed cost over all `n²` rank pairs. -/
noncomputable def mFull (n a b : ℝ) : Word → ℝ
  | .A => (a * n + b) * n ^ 2 + b * (n * (n * (n - 1) / 2))
  | .B => (b * n + a) * n ^ 2 + a * (n * (n * (n - 1) / 2))
  | .C => (a + b) * (n * (n - 1) * (4 * n + 1) / 6) + (a + b) * n ^ 2 - b * (n * (n - 1) / 2)
  | .D => (a + b) * (n * (n - 1) * (4 * n + 1) / 6) + (a + b) * n ^ 2 - a * (n * (n - 1) / 2)

/-- Sum of the mixed cost over matched ranks, identity coupling. -/
noncomputable def mId (n a b : ℝ) : Word → ℝ
  | .A => (a * n + b) * n + b * (n * (n - 1) / 2)
  | .B => (b * n + a) * n + a * (n * (n - 1) / 2)
  | .C => (a + b) * (n * (n - 1) / 2) + (a + b) * n
  | .D => (a + b) * (n * (n - 1) / 2) + (a + b) * n

/-- Sum of the mixed cost over matched ranks, reversed coupling (`x = X n`, `k = K n`). -/
noncomputable def mRev (n a b x k : ℝ) : Word → ℝ
  | .A => (a * n + b) * n + b * (n * (n - 1) / 2)
  | .B => (b * n + a) * n + a * (n * (n - 1) / 2)
  | .C => (a + b) * x + (a + b) * n - b * k
  | .D => (a + b) * x + (a + b) * n - a * k

lemma full_closed (n : ℕ) (a b : ℝ) (w : Word) :
    ∑ p ∈ range n, ∑ q ∈ range n, pqF n a b w p q = mFull n a b w := by
  cases w <;> simp only [pqF] <;> rw [sum_full] <;> simp only [mFull] <;> ring

lemma id_closed (n : ℕ) (a b : ℝ) (w : Word) :
    ∑ p ∈ range n, pqF n a b w p p = mId n a b w := by
  cases w <;> simp only [pqF] <;> rw [sum_diag] <;> simp only [mId] <;> ring

lemma rev_closed (n : ℕ) (a b : ℝ) (w : Word) :
    ∑ p ∈ range n, pqF n a b w p (n - 1 - p) = mRev n a b (X n) (K n) w := by
  cases w <;> simp only [pqF] <;> rw [sum_anti] <;> simp only [mRev] <;> ring

/-- The matched sum of column `k`. -/
lemma matched_closed (n : ℕ) (a b : ℝ) (k : Col) :
    ∑ p ∈ range n, pqF n a b k.word p (perm n k p) =
      if k.flip then mRev n a b (X n) (K n) k.word else mId n a b k.word := by
  unfold perm
  cases k.flip
  · simp [id_closed]
  · simp [rev_closed]

end Averages

/-! ## The weights -/

section Weights

noncomputable def Dd (n a b : ℝ) : ℝ := (n - 1) * (a ^ 2 + b ^ 2) + 2 * n * a * b
noncomputable def Ee (n a b : ℝ) : ℝ := (n ^ 2 - 1) * (a ^ 2 + b ^ 2) + 2 * (n ^ 2 - n + 1) * a * b

/-- `λ`: total weight of the words `P^m Q^m` and `Q^m P^m`. -/
noncomputable def lam (n a b : ℝ) : ℝ :=
  ((n + 1) * (a ^ 2 + b ^ 2) + 2 * (n - 2) * a * b) / ((n + 1) * Dd n a b)

/-- `μ`: within each pair of words, the share of the second. -/
noncomputable def mu (n a b : ℝ) : ℝ :=
  ((n - 2) * (n + 1) * a ^ 2 + 6 * (n ^ 2 - n + 1) * a * b + (5 * n - 4) * (n + 1) * b ^ 2) /
    (6 * Ee n a b)

/-- `θ`: the share of the identity coupling in `(PQ)^m` (`w = C`) or `(QP)^m` (`w = D`), chosen so
that matched and unmatched mixed pairs cost the same on average. -/
noncomputable def theta (n a b x k : ℝ) (w : Word) : ℝ :=
  (mRev n a b x k w - mFull n a b w / n) / (mRev n a b x k w - mId n a b w)

/-- The weight of each column. -/
noncomputable def W (n a b x k : ℝ) : Col → ℝ
  | .A => lam n a b * (1 - mu n a b)
  | .B => lam n a b * mu n a b
  | .C => (1 - lam n a b) * (1 - mu n a b) * theta n a b x k .C
  | .Cr => (1 - lam n a b) * (1 - mu n a b) * (1 - theta n a b x k .C)
  | .D => (1 - lam n a b) * mu n a b * theta n a b x k .D
  | .Dr => (1 - lam n a b) * mu n a b * (1 - theta n a b x k .D)

lemma sum_col (f : Col → ℝ) : ∑ k, f k = f .A + f .B + f .C + f .Cr + f .D + f .Dr := by
  rw [show (univ : Finset Col) = {.A, .B, .C, .Cr, .D, .Dr} from rfl]
  simp [sum_insert]; ring

variable {n a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
include hn ha hb

lemma Dd_pos : 0 < Dd n a b := by
  unfold Dd; have := mul_pos ha hb; nlinarith [sq_nonneg a, sq_nonneg b]

lemma Ee_pos : 0 < Ee n a b := by
  unfold Ee
  have hab := mul_pos ha hb
  have h2 : 0 < n ^ 2 - 1 := by nlinarith
  have h3 : 0 < n ^ 2 - n + 1 := by nlinarith
  have := mul_pos h2 (by positivity : (0:ℝ) < a ^ 2 + b ^ 2)
  have := mul_pos h3 hab
  nlinarith

lemma lam_pos : 0 < lam n a b := by
  unfold lam
  have := Dd_pos hn ha hb; have := mul_pos ha hb
  apply div_pos _ (by positivity)
  have : 0 ≤ (n - 2) * a * b := by have := sub_nonneg.mpr hn; positivity
  nlinarith [sq_nonneg a, sq_nonneg b]

lemma lam_lt_one : lam n a b < 1 := by
  unfold lam
  have hD := Dd_pos hn ha hb; have hab := mul_pos ha hb
  rw [div_lt_one (by positivity)]
  unfold Dd
  have : 0 ≤ (n - 2) * (n + 1) * (a ^ 2 + b ^ 2) := by have := sub_nonneg.mpr hn; positivity
  have : 0 < (n ^ 2 + 2) * (a * b) := by positivity
  nlinarith

lemma mu_pos : 0 < mu n a b := by
  unfold mu
  have := Ee_pos hn ha hb; have hab := mul_pos ha hb
  apply div_pos _ (by positivity)
  have h1 : 0 ≤ (n - 2) * (n + 1) * a ^ 2 := by have := sub_nonneg.mpr hn; positivity
  have h2' : 0 < n ^ 2 - n + 1 := by nlinarith
  have h2 : 0 < (n ^ 2 - n + 1) * a * b := by positivity
  have h3' : 0 < 5 * n - 4 := by linarith
  have h3 : 0 < (5 * n - 4) * (n + 1) * b ^ 2 := by positivity
  linarith

lemma mu_lt_one : mu n a b < 1 := by
  unfold mu
  have hE := Ee_pos hn ha hb; have hab := mul_pos ha hb
  rw [div_lt_one (by positivity)]
  unfold Ee
  have h1 : 0 ≤ (n - 2) * (n + 1) * b ^ 2 := by have := sub_nonneg.mpr hn; positivity
  have h3' : 0 < 5 * n - 4 := by linarith
  have h3 : 0 < (5 * n - 4) * (n + 1) * a ^ 2 := by positivity
  have h4 : 0 < (n ^ 2 + n + 2) * (a * b) := by positivity
  nlinarith

/-- The same-class identity behind `λ, μ` (two P-boxes). -/
lemma pp_identity :
    lam n a b * (1 - mu n a b) * ppAvg n a b .A + lam n a b * mu n a b * ppAvg n a b .B +
    (1 - lam n a b) * (1 - mu n a b) * ppAvg n a b .C + (1 - lam n a b) * mu n a b * ppAvg n a b .D =
    n * (a + b) - (n * (n - 1) * (n - 2) * (a ^ 3 + b ^ 3) +
      3 * n ^ 2 * (n - 1) * (a ^ 2 * b + a * b ^ 2)) /
      (3 * (n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b)) := by
  have hab := mul_pos ha hb
  have h1 : 0 < n - 1 := by linarith
  have hD := Dd_pos hn ha hb; have hE := Ee_pos hn ha hb
  have hP : 0 < n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b := by positivity
  unfold lam mu ppAvg
  field_simp
  unfold Dd Ee
  ring

/-- The same for two Q-boxes. -/
lemma qq_identity :
    lam n a b * (1 - mu n a b) * qqAvg n a b .A + lam n a b * mu n a b * qqAvg n a b .B +
    (1 - lam n a b) * (1 - mu n a b) * qqAvg n a b .C + (1 - lam n a b) * mu n a b * qqAvg n a b .D =
    n * (a + b) - (n * (n - 1) * (n - 2) * (a ^ 3 + b ^ 3) +
      3 * n ^ 2 * (n - 1) * (a ^ 2 * b + a * b ^ 2)) /
      (3 * (n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b)) := by
  have hab := mul_pos ha hb
  have h1 : 0 < n - 1 := by linarith
  have hD := Dd_pos hn ha hb; have hE := Ee_pos hn ha hb
  have hP : 0 < n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b := by positivity
  unfold lam mu qqAvg
  field_simp
  unfold Dd Ee
  ring

omit hn ha hb in
/-- `θ` balances matched against unmatched mixed pairs. -/
lemma theta_balance (n a b x k : ℝ) (w : Word) (hn0 : n ≠ 0) (hne : mRev n a b x k w ≠ mId n a b w) :
    theta n a b x k w * (n * mId n a b w - mFull n a b w) +
      (1 - theta n a b x k w) * (n * mRev n a b x k w - mFull n a b w) = 0 := by
  unfold theta
  have : mRev n a b x k w - mId n a b w ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

end Weights

/-! ## Signs of the matched sums -/

section Signs

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma id_gap_C (N : ℕ) (hN : 2 ≤ N) : mId N a b .C < mFull N a b .C / N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  rw [lt_div_iff₀ hpos]
  unfold mId mFull
  have : 0 ≤ ((N : ℝ) - 2) * b := mul_nonneg (by linarith) hb.le
  have : 0 < ((N : ℝ) + 1) * a := by positivity
  have : 0 < ((N : ℝ) - 1) := by linarith
  nlinarith [mul_pos (mul_pos hpos this) ha]

lemma id_gap_D (N : ℕ) (hN : 2 ≤ N) : mId N a b .D < mFull N a b .D / N := by
  have := id_gap_C hb ha N hN
  simp only [mId, mFull] at *
  rw [add_comm b a] at this
  linarith

lemma rev_gap_C (N : ℕ) (hN : 2 ≤ N) : mFull N a b .C / N < mRev N a b (X N) (K N) .C := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  rw [div_lt_iff₀ hpos]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [X_even, K_even]
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    unfold mFull mRev
    push_cast
    have : 0 ≤ b * ((h : ℝ) ^ 2 - 1) := mul_nonneg hb.le (by nlinarith)
    nlinarith [mul_pos ha (by positivity : (0:ℝ) < 2 * (h : ℝ) ^ 2 + 1)]
  · rw [X_odd, K_odd]
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    unfold mFull mRev
    push_cast
    nlinarith [mul_pos (add_pos ha hb) (by positivity : (0:ℝ) < (h : ℝ) ^ 2 + h),
      mul_pos (mul_pos (add_pos ha hb) (by positivity : (0:ℝ) < (h : ℝ) ^ 2 + h))
        (by positivity : (0:ℝ) < 2 * (h : ℝ) + 1)]

lemma rev_gap_D (N : ℕ) (hN : 2 ≤ N) : mFull N a b .D / N < mRev N a b (X N) (K N) .D := by
  have := rev_gap_C hb ha N hN
  simp only [mRev, mFull] at *
  rw [add_comm b a] at this
  linarith

end Signs

/-! ## The strategy and the theorem -/

section Main

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a b : ℝ)

/-- Column weights for `m = |F|`. -/
noncomputable def colWeight (k : Col) : ℝ :=
  W (Fintype.card F) a b (X (Fintype.card F)) (K (Fintype.card F)) k

/-- Probability of the order given by column `k` and the affine map `x ↦ u x + c`. -/
noncomputable def prob (i : Col × Fˣ × F) : ℝ :=
  colWeight F a b i.1 / (((Fintype.card F : ℝ) - 1) * Fintype.card F)

/-- The order given by column `k` and the affine map `x ↦ u x + c`. -/
noncomputable def order (i : Col × Fˣ × F) : Box F → ℕ := pos F i.1 i.2.1 i.2.2

/-- Expected cost of the strategy when the objects are in `x` and `y`. -/
noncomputable def expected (x y : Box F) : ℝ :=
  ∑ i, prob F a b i * cost (times F a b) (order F i) x y

variable {F a b}

local notation "n" => Fintype.card F

lemma two_le_card : 2 ≤ n := Fintype.one_lt_card

lemma expected_iter (x y : Box F) : expected F a b x y =
    ∑ k, colWeight F a b k / (((n : ℝ) - 1) * n) * ∑ u : Fˣ, ∑ c : F, cost (times F a b) (pos F k u c) x y := by
  unfold expected prob order
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun u _ => by rw [mul_sum]

lemma expected_comm (x y : Box F) : expected F a b x y = expected F a b y x := by
  unfold expected; simp_rw [cost_comm _ _ x y]

lemma card_units_real : (Fintype.card Fˣ : ℝ) = n - 1 := by
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

lemma value_times : value (times F a b) = n * (a + b) - (n * (n - 1) * (n - 2) * (a ^ 3 + b ^ 3) +
      3 * n ^ 2 * (n - 1) * (a ^ 2 * b + a * b ^ 2)) /
      (3 * (n * (n - 1) * (a ^ 2 + b ^ 2) + 2 * n ^ 2 * a * b)) := by
  rw [value, pairSum_times, tripleSum_times]
  simp [Fintype.sum_sum_type, times]; ring

variable (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma theta_bounds (w : Word) (hw : w = .C ∨ w = .D) :
    0 < theta n a b (X n) (K n) w ∧ theta n a b (X n) (K n) w < 1 := by
  have h2 := (two_le_card (F := F))
  have g1 : mId n a b w < mFull n a b w / n := by
    rcases hw with rfl | rfl
    · exact id_gap_C ha hb _ h2
    · exact id_gap_D ha hb _ h2
  have g2 : mFull n a b w / n < mRev n a b (X n) (K n) w := by
    rcases hw with rfl | rfl
    · exact rev_gap_C ha hb _ h2
    · exact rev_gap_D ha hb _ h2
  unfold theta
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma colWeight_pos (k : Col) : 0 < colWeight F a b k := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  have l0 := lam_pos h2 ha hb; have l1 := lam_lt_one h2 ha hb
  have m0 := mu_pos h2 ha hb; have m1 := mu_lt_one h2 ha hb
  have tC := theta_bounds (F := F) ha hb .C (Or.inl rfl)
  have tD := theta_bounds (F := F) ha hb .D (Or.inr rfl)
  cases k <;> simp only [colWeight, W] <;>
    first
    | positivity
    | exact mul_pos (mul_pos (by linarith) (by linarith)) tC.1
    | exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith [tC.2])

omit ha hb in
lemma colWeight_sum : ∑ k, colWeight F a b k = 1 := by
  rw [sum_col]; simp only [colWeight, W]; ring

omit ha hb in
lemma prob_sum : ∑ i, prob F a b i = 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  unfold prob
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, card_units_real]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  have : (n : ℝ) ≠ 0 := by linarith
  calc _ = ∑ k, colWeight F a b k := sum_congr rfl fun k _ => by field_simp
    _ = 1 := colWeight_sum

/-- Two P-boxes: expected cost equals the value. -/
lemma expected_PP {i i' : F} (h : i ≠ i') :
    expected F a b (Sum.inl i) (Sum.inl i') = value (times F a b) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [expected_iter]
  simp_rw [tot_PP a b _ h, tot_pp_closed]
  have : ∀ k, colWeight F a b k / (((n : ℝ) - 1) * n) * (n * (n - 1) * ppAvg n a b k.word) =
      colWeight F a b k * ppAvg n a b k.word := fun k => by field_simp
  simp_rw [this]
  rw [sum_col, value_times]
  simp only [colWeight, W, Col.word]
  linear_combination pp_identity h2 ha hb

/-- Two Q-boxes. -/
lemma expected_QQ {j j' : F} (h : j ≠ j') :
    expected F a b (Sum.inr j) (Sum.inr j') = value (times F a b) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [expected_iter]
  simp_rw [tot_QQ a b _ h, tot_qq_closed]
  have : ∀ k, colWeight F a b k / (((n : ℝ) - 1) * n) * (n * (n - 1) * qqAvg n a b k.word) =
      colWeight F a b k * qqAvg n a b k.word := fun k => by field_simp
  simp_rw [this]
  rw [sum_col, value_times]
  simp only [colWeight, W, Col.word]
  linear_combination qq_identity h2 ha hb

omit ha hb in
/-- The matched sum of column `k`, closed. -/
noncomputable def matched (k : Col) : ℝ :=
  if k.flip then mRev n a b (X n) (K n) k.word else mId n a b k.word

/-- Expected cost of the matched mixed pair, closed. -/
noncomputable def eM : ℝ := ∑ k, colWeight F a b k / (((n : ℝ) - 1) * n) * ((n - 1) * matched (F := F) (a := a) (b := b) k)

/-- Expected cost of an unmatched mixed pair, closed. -/
noncomputable def eU : ℝ := ∑ k, colWeight F a b k / (((n : ℝ) - 1) * n) *
  (mFull n a b k.word - matched (F := F) (a := a) (b := b) k)

omit ha hb in
lemma expected_M (i : F) : expected F a b (Sum.inl i) (Sum.inr i) = eM (F := F) (a := a) (b := b) := by
  rw [expected_iter, eM]
  refine sum_congr rfl fun k _ => ?_
  rw [tot_M, matched_closed, matched]

omit ha hb in
lemma expected_U {i j : F} (h : i ≠ j) :
    expected F a b (Sum.inl i) (Sum.inr j) = eU (F := F) (a := a) (b := b) := by
  rw [expected_iter, eU]
  refine sum_congr rfl fun k _ => ?_
  rw [tot_U a b k h, full_closed, matched_closed, matched]

/-- Matched and unmatched mixed pairs cost the same: the role of `θ`. -/
lemma eM_eq_eU : eM (F := F) (a := a) (b := b) = eU (F := F) (a := a) (b := b) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have key : ∑ k, colWeight F a b k * (n * matched (F := F) (a := a) (b := b) k - mFull n a b k.word) = 0 := by
    have tC := theta_bounds (F := F) ha hb .C (Or.inl rfl)
    have tD := theta_bounds (F := F) ha hb .D (Or.inr rfl)
    have neC : mRev n a b (X n) (K n) .C ≠ mId n a b .C := by
      have := id_gap_C ha hb _ (two_le_card (F := F)); have := rev_gap_C ha hb _ (two_le_card (F := F))
      intro h; linarith
    have neD : mRev n a b (X n) (K n) .D ≠ mId n a b .D := by
      have := id_gap_D ha hb _ (two_le_card (F := F)); have := rev_gap_D ha hb _ (two_le_card (F := F))
      intro h; linarith
    have hA : (n : ℝ) * mId n a b .A - mFull n a b .A = 0 := by simp only [mId, mFull]; ring
    have hB : (n : ℝ) * mId n a b .B - mFull n a b .B = 0 := by simp only [mId, mFull]; ring
    rw [sum_col]
    simp only [colWeight, W, matched, Col.word, Col.flip, ite_true, ite_false, Bool.false_eq_true]
    linear_combination (1 - lam n a b) * (1 - mu n a b) * theta_balance n a b (X n) (K n) .C h0 neC +
      (1 - lam n a b) * mu n a b * theta_balance n a b (X n) (K n) .D h0 neD +
      lam n a b * (1 - mu n a b) * hA + lam n a b * mu n a b * hB
  rw [eM, eU, ← sub_eq_zero, ← sum_sub_distrib]
  have : ∀ k, colWeight F a b k / (((n : ℝ) - 1) * n) * ((n - 1) * matched (F := F) (a := a) (b := b) k) -
      colWeight F a b k / (((n : ℝ) - 1) * n) * (mFull n a b k.word - matched (F := F) (a := a) (b := b) k) =
      colWeight F a b k * (n * matched (F := F) (a := a) (b := b) k - mFull n a b k.word) /
        (((n : ℝ) - 1) * n) := fun k => by field_simp; ring
  simp_rw [this, ← sum_div, key, zero_div]

/-- The mixed pairs cost the value: forced by the criterion identity. -/
lemma eM_eq_value : eM (F := F) (a := a) (b := b) = value (times F a b) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  have hab := mul_pos ha hb
  have hP : 0 < pairSum (times F a b) := by
    rw [pairSum_times]; have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  have hmix := mixture_identity (times F a b) hP.ne' (prob F a b) (order F)
    (fun i => pos_injective i.1 i.2.1 i.2.2) prob_sum
  have hE : ∀ x y, (∑ i, prob F a b i * cost (times F a b) (order F i) x y) = expected F a b x y :=
    fun _ _ => rfl
  simp_rw [hE] at hmix
  rw [pair_blocks] at hmix
  have b1 : ∑ i : F, ∑ i' : F, (if i ≠ i' then expected F a b (Sum.inl i) (Sum.inl i') else 0) =
      n * (n - 1) * value (times F a b) := by
    rw [← cnt2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by
      split_ifs with h
      · exact expected_PP ha hb h
      · rfl
  have b4 : ∑ j : F, ∑ j' : F, (if j ≠ j' then expected F a b (Sum.inr j) (Sum.inr j') else 0) =
      n * (n - 1) * value (times F a b) := by
    rw [← cnt2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by
      split_ifs with h
      · exact expected_QQ ha hb h
      · rfl
  have row : ∀ i : F, ∑ j : F, expected F a b (Sum.inl i) (Sum.inr j) =
      eM (F := F) (a := a) (b := b) + (n - 1) * eU (F := F) (a := a) (b := b) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i), expected_M]
    rw [sum_congr rfl fun j hj => expected_U (Ne.symm (ne_of_mem_erase hj)), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  have b2 : ∑ i : F, ∑ j : F, expected F a b (Sum.inl i) (Sum.inr j) =
      n * (eM (F := F) (a := a) (b := b) + (n - 1) * eU (F := F) (a := a) (b := b)) := by
    simp_rw [row, sum_const, card_univ, nsmul_eq_mul]
  have b3 : ∑ j : F, ∑ i : F, expected F a b (Sum.inr j) (Sum.inl i) =
      n * (eM (F := F) (a := a) (b := b) + (n - 1) * eU (F := F) (a := a) (b := b)) := by
    simp_rw [expected_comm (Sum.inr _) (Sum.inl _)]; rw [sum_comm]; exact b2
  rw [b1, b2, b3, b4, ← eM_eq_eU ha hb, pairSum_times] at hmix
  have hn : (0 : ℝ) < n := by linarith
  have : 2 * a * b * n ^ 2 * (eM (F := F) (a := a) (b := b) - value (times F a b)) = 0 := by
    linear_combination hmix
  have hne : 2 * a * b * (n : ℝ) ^ 2 ≠ 0 := by positivity
  have := (mul_eq_zero.mp this).resolve_left hne
  linarith

/-- **Main theorem.** For a finite field `F` with `m` elements and times `a, b > 0`, the strategy
`prob` over the `6 m (m - 1)` orders `order i` (column `k`, affine map `x ↦ u x + c`) costs exactly
`value (times F a b) = T - e₃/e₂` in expectation against every pair of distinct boxes. -/
theorem expected_eq_value (x y : Box F) (hxy : x ≠ y) :
    expected F a b x y = value (times F a b) := by
  rcases x with i | j <;> rcases y with i' | j'
  · exact expected_PP ha hb (fun h => hxy (h ▸ rfl))
  · by_cases h : i = j'
    · subst h; rw [expected_M, eM_eq_value ha hb]
    · rw [expected_U h, ← eM_eq_eU ha hb, eM_eq_value ha hb]
  · rw [expected_comm]
    by_cases h : i' = j
    · subst h; rw [expected_M, eM_eq_value ha hb]
    · rw [expected_U h, ← eM_eq_eU ha hb, eM_eq_value ha hb]
  · exact expected_QQ ha hb (fun h => hxy (h ▸ rfl))

/-- **Optimality.** The strategy is a probability distribution on `6 m (m - 1)` genuine orders, it
costs `value` against every pair, and no mixed Searcher strategy costs less than `value` against every
pair. So it is an optimal Searcher strategy, and `value` is the value of the game. -/
theorem optimal :
    (∀ i, 0 ≤ prob F a b i) ∧ (∑ i, prob F a b i = 1) ∧ (∀ i, Function.Injective (order F i)) ∧
    Fintype.card (Col × Fˣ × F) = 6 * ((n - 1) * n) ∧
    (∀ x y : Box F, x ≠ y → expected F a b x y = value (times F a b)) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (o : ι → Box F → ℕ), (∀ i, Function.Injective (o i)) →
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x y, x ≠ y ∧ value (times F a b) ≤ ∑ i, w i * cost (times F a b) (o i) x y) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_card (F := F)
  refine ⟨fun i => ?_, prob_sum, fun i => pos_injective _ _ _, ?_, expected_eq_value ha hb, ?_⟩
  · unfold prob
    have : 0 < ((n : ℝ) - 1) * n := by have : (0:ℝ) < n - 1 := by linarith
                                       positivity
    exact (div_pos (colWeight_pos ha hb _) this).le
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_units]
    rw [show Fintype.card Col = 6 from rfl]
  · intro ι _ w o ho hw hw1
    have hP : 0 < pairSum (times F a b) := by
      rw [pairSum_times]; have : 0 < (n : ℝ) - 1 := by linarith
      have := mul_pos ha hb
      positivity
    exact no_better (times F a b) (fun x => by cases x <;> simp [times, ha, hb]) hP w o ho hw hw1

end Main

end Lidbetter.AGL
