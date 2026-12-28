import LeanProofs.UnevenGraph.Matrix

/-! # From a graph to a threshold word

`F d = ∑ |d_u - d_w|^3` is convex. With `c` half of its gradient divided by three, the threshold graph in which the
pair `u, w` is joined when the endpoint later in the order of `|c|` has `c > 0` maximises `∑ c_u d_u`. So its score is at
least that of the graph we started from. Only its degree vector `W` is needed. -/

namespace UnevenGraph
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The score of a degree vector. -/
def F (d : V → ℝ) : ℝ := ∑ u, ∑ w, |d u - d w|^3

lemma tangent (p q : ℝ) : |p|^3 + 3*(p*|p|)*(q-p) ≤ |q|^3 ∧ (|p|^3 + 3*(p*|p|)*(q-p) = |q|^3 → q = p) := by
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hp, hq]
  · have e : q^3 - (p^3+3*(p*p)*(q-p)) = (q-p)^2*(q+2*p) := by ring
    have : 0 ≤ (q-p)^2*(q+2*p) := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have h0 : (q-p)^2*(q+2*p) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]
    · linarith
  · have e : (-q)^3 - (p^3+3*(p*p)*(q-p)) = (-q)^3+2*p^3+3*p^2*(-q) := by ring
    have a1 : 0 ≤ (-q)^3 := by have := neg_nonneg.2 hq; positivity
    have a2 : 0 ≤ p^3 := by positivity
    have a3 : 0 ≤ 3*p^2*(-q) := by have := neg_nonneg.2 hq; positivity
    refine ⟨by linarith, fun h => ?_⟩
    have b1 : (-q)^3 = 0 := by linarith
    have b2 : p^3 = 0 := by linarith
    have := pow_eq_zero_iff (three_ne_zero) |>.1 b1
    have := pow_eq_zero_iff (three_ne_zero) |>.1 b2
    linarith
  · have e : q^3 - ((-p)^3+3*(p*(-p))*(q-p)) = q^3+2*(-p)^3+3*(-p)^2*q := by ring
    have hp' := neg_nonneg.2 hp
    have a1 : 0 ≤ q^3 := by positivity
    have a2 : 0 ≤ (-p)^3 := by positivity
    have a3 : 0 ≤ 3*(-p)^2*q := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have b1 : q^3 = 0 := by linarith
    have b2 : (-p)^3 = 0 := by linarith
    have := pow_eq_zero_iff (three_ne_zero) |>.1 b1
    have := pow_eq_zero_iff (three_ne_zero) |>.1 b2
    linarith
  · have e : (-q)^3 - ((-p)^3+3*(p*(-p))*(q-p)) = (q-p)^2*((-q)+2*(-p)) := by ring
    have hp' := neg_nonneg.2 hp
    have hq' := neg_nonneg.2 hq
    have : 0 ≤ (q-p)^2*((-q)+2*(-p)) := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have h0 : (q-p)^2*((-q)+2*(-p)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]
    · linarith

/-- One sixth of the gradient of `F`. -/
def grad (d : V → ℝ) (u : V) : ℝ := ∑ w, (d u - d w)*|d u - d w|

lemma lin_eq (d d' : V → ℝ) :
    ∑ u, ∑ w, 3*((d u - d w)*|d u - d w|)*((d' u - d' w)-(d u - d w)) = 6*∑ u, grad d u*(d' u - d u) := by
  have h1 : ∑ u, ∑ w, ((d u - d w)*|d u - d w|)*(d' u - d u) = ∑ u, grad d u*(d' u - d u) :=
    sum_congr rfl fun u _ => by rw [grad, sum_mul]
  have h2 : ∑ u, ∑ w, ((d u - d w)*|d u - d w|)*(d' w - d w) = -∑ u, grad d u*(d' u - d u) := by
    rw [← h1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [abs_sub_comm (d w) (d u)]; ring
  have : ∀ u w, 3*((d u - d w)*|d u - d w|)*((d' u - d' w)-(d u - d w))
      = 3*(((d u - d w)*|d u - d w|)*(d' u - d u)) - 3*(((d u - d w)*|d u - d w|)*(d' w - d w)) :=
    fun u w => by ring
  simp only [this, sum_sub_distrib, ← mul_sum]
  rw [h1, h2]; ring

lemma F_tangent (d d' : V → ℝ) (h : 0 ≤ ∑ u, grad d u*(d' u - d u)) :
    F d ≤ F d' ∧ (F d = F d' → ∀ u w, d' u - d' w = d u - d w) := by
  have l := lin_eq d d'
  have t : ∀ u ∈ (univ : Finset V), ∑ w, (|d u - d w|^3 + 3*((d u - d w)*|d u - d w|)*((d' u - d' w)-(d u - d w)))
      ≤ ∑ w, |d' u - d' w|^3 := fun u _ => sum_le_sum fun w _ => (tangent _ _).1
  have s := sum_le_sum t
  have e : ∑ u, ∑ w, (|d u - d w|^3 + 3*((d u - d w)*|d u - d w|)*((d' u - d' w)-(d u - d w)))
      = F d + 6*∑ u, grad d u*(d' u - d u) := by
    simp only [sum_add_distrib]; rw [l]; rfl
  rw [e] at s
  change _ ≤ F d' at s
  refine ⟨by linarith, fun hE u w => ?_⟩
  have s' : ∑ u, ∑ w, (|d u - d w|^3 + 3*((d u - d w)*|d u - d w|)*((d' u - d' w)-(d u - d w)))
      = ∑ u, ∑ w, |d' u - d' w|^3 := by rw [e]; change _ = F d'; linarith
  have a := (sum_eq_sum_iff_of_le t).1 s' u (mem_univ u)
  have b := (sum_eq_sum_iff_of_le fun w _ => (tangent (d u - d w) (d' u - d' w)).1).1 a w (mem_univ w)
  exact (tangent _ _).2 b

/-- An order of the vertices along which `|c|` does not decrease. -/
lemma exists_rank (c : V → ℝ) :
    ∃ r : V → ℕ, Function.Injective r ∧ (∀ u w, r u < r w → |c u| ≤ |c w|) ∧
      (0 < Fintype.card V → ∃ v, r v = 0) := by
  let e := Fintype.equivFin V
  let f : Fin (Fintype.card V) → ℝ := fun i => |c (e.symm i)|
  let σ := Tuple.sort f
  have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
  refine ⟨fun v => (σ.symm (e v)).val, ?_, ?_, ?_⟩
  · intro u w h
    exact e.injective (σ.symm.injective (Fin.val_injective h))
  · intro u w h
    have := hm (show σ.symm (e u) ≤ σ.symm (e w) from le_of_lt h)
    simpa [f] using this
  · intro h
    exact ⟨e.symm (σ ⟨0, h⟩), by simp⟩

/-- Adjacency of the threshold graph with order `r` and signs of `c`. -/
noncomputable def adjW (c : V → ℝ) (r : V → ℕ) (u w : V) : ℝ :=
  if u = w then 0 else if r u < r w then (if 0 < c w then 1 else 0) else (if 0 < c u then 1 else 0)

/-- Its degree vector. -/
noncomputable def degW (c : V → ℝ) (r : V → ℕ) (u : V) : ℝ := ∑ w, adjW c r u w

lemma sum_symm {A : V → V → ℝ} (hA : ∀ u w, A u w = A w u) (c : V → ℝ) :
    2*∑ u, c u*∑ w, A u w = ∑ u, ∑ w, (c u + c w)*A u w := by
  have h1 : ∑ u, c u*∑ w, A u w = ∑ u, ∑ w, c u*A u w := sum_congr rfl fun u _ => mul_sum _ _ _
  have h2 : ∑ u, ∑ w, c w*A u w = ∑ u, ∑ w, c u*A u w := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by rw [hA]
  simp only [add_mul, sum_add_distrib]
  rw [h1, h2]; ring

lemma adjW_symm {c : V → ℝ} {r : V → ℕ} (hr : Function.Injective r) (u w : V) :
    adjW c r u w = adjW c r w u := by
  unfold adjW
  by_cases h : u = w
  · simp [h]
  have h' : ¬ w = u := fun e => h e.symm
  have : r u ≠ r w := fun e => h (hr e)
  rcases lt_or_gt_of_ne this with l | l
  · simp [h, h', l, l.not_gt]
  · simp [h, h', l, l.not_gt]

/-- The threshold graph maximises `∑ c_u d_u`. -/
lemma lin_le {c : V → ℝ} {r : V → ℕ} (hr : Function.Injective r) (hm : ∀ u w, r u < r w → |c u| ≤ |c w|)
    {A : V → V → ℝ} (hA : ∀ u w, A u w = A w u) (h0 : ∀ u, A u u = 0) (h1 : ∀ u w, 0 ≤ A u w ∧ A u w ≤ 1) :
    ∑ u, c u*∑ w, A u w ≤ ∑ u, c u*degW c r u := by
  have key : ∀ u w, r u < r w → (c u + c w)*A u w ≤ (c u + c w)*adjW c r u w := by
    intro u w h
    have hne : u ≠ w := fun e => by rw [e] at h; exact lt_irrefl _ h
    have a := abs_le.1 (hm u w h)
    obtain ⟨a0, a1⟩ := h1 u w
    simp only [adjW, hne, h, if_true, if_false]
    split_ifs with hw
    · rw [abs_of_pos hw] at a
      nlinarith
    · rw [abs_of_nonpos (not_lt.1 hw)] at a
      nlinarith
  have s1 := sum_symm hA c
  have s2 := sum_symm (adjW_symm (c := c) hr) c
  have : ∑ u, ∑ w, (c u + c w)*A u w ≤ ∑ u, ∑ w, (c u + c w)*adjW c r u w := by
    refine sum_le_sum fun u _ => sum_le_sum fun w _ => ?_
    rcases lt_trichotomy (r u) (r w) with h | h | h
    · exact key u w h
    · rw [hr h, h0]; simp [adjW]
    · rw [hA, adjW_symm hr, add_comm]; exact key w u h
  unfold degW
  linarith

section word
variable (c : V → ℝ) (r : V → ℕ) (v0 : V)

/-- The ones of the word, apart from the first letter. -/
noncomputable def ones : Finset V := (univ.erase v0).filter (fun u => 0 < c u)
/-- The zeros of the word, apart from the first letter. -/
noncomputable def zeros : Finset V := (univ.erase v0).filter (fun u => ¬ 0 < c u)
/-- The matrix of the word. -/
noncomputable def mat (i j : V) : ℝ := if r j < r i then 1 else 0

lemma mat01 (i j : V) : mat r i j = 0 ∨ mat r i j = 1 := by unfold mat; split_ifs <;> simp

lemma split_sum (f : V → ℝ) : ∑ u, f u = f v0 + (∑ u ∈ ones c v0, f u + ∑ u ∈ zeros c v0, f u) := by
  unfold ones zeros
  rw [sum_filter_add_sum_filter_not, add_sum_erase _ _ (mem_univ v0)]

lemma card_split : Fintype.card V = #(zeros c v0) + #(ones c v0) + 1 := by
  have := split_sum c v0 (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at this
  have h : ((Fintype.card V : ℕ):ℝ) = ((#(zeros c v0) + #(ones c v0) + 1 : ℕ):ℝ) := by push_cast; linarith
  exact_mod_cast h

variable {c r v0}

lemma mem_ones {u : V} : u ∈ ones c v0 ↔ u ≠ v0 ∧ 0 < c u := by simp [ones]
lemma mem_zeros {u : V} : u ∈ zeros c v0 ↔ u ≠ v0 ∧ ¬ 0 < c u := by simp [zeros]

lemma first_lt (hr : Function.Injective r) (h0 : r v0 = 0) {u : V} (hu : u ≠ v0) : r v0 < r u := by
  rw [h0]; exact Nat.pos_of_ne_zero fun h => hu (hr (h.trans h0.symm))

lemma degW_first (hr : Function.Injective r) (h0 : r v0 = 0) : degW c r v0 = #(ones c v0) := by
  unfold degW
  rw [split_sum c v0]
  have h1 : ∑ u ∈ ones c v0, adjW c r v0 u = #(ones c v0) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro u hu
      obtain ⟨a, b⟩ := mem_ones.1 hu
      simp [adjW, a.symm, first_lt hr h0 a, b]
  have h2 : ∑ u ∈ zeros c v0, adjW c r v0 u = 0 := by
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨a, b⟩ := mem_zeros.1 hu
    simp [adjW, a.symm, first_lt hr h0 a, b]
  rw [h1, h2]; simp [adjW]

lemma degW_one (hr : Function.Injective r) (h0 : r v0 = 0) {i : V} (hi : i ∈ ones c v0) :
    degW c r i = #(ones c v0) + rowS (zeros c v0) (mat r) i := by
  obtain ⟨a, b⟩ := mem_ones.1 hi
  unfold degW
  rw [split_sum c v0]
  have h1 : ∑ u ∈ ones c v0, adjW c r i u = #(ones c v0) - 1 := by
    rw [sum_congr rfl (g := fun u => (1:ℝ) - if i = u then 1 else 0)]
    · rw [sum_sub_distrib, sum_ite_eq]; simp [hi]
    · intro u hu
      obtain ⟨a', b'⟩ := mem_ones.1 hu
      by_cases e : i = u
      · simp [adjW, e]
      · simp [adjW, e, b, b']
  have h2 : ∑ u ∈ zeros c v0, adjW c r i u = rowS (zeros c v0) (mat r) i := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨a', b'⟩ := mem_zeros.1 hu
    have e : i ≠ u := fun e => b' (e ▸ b)
    have e' : r i ≠ r u := fun h => e (hr h)
    rcases lt_or_gt_of_ne e' with l | l
    · simp [adjW, mat, e, l, l.not_gt, b']
    · simp [adjW, mat, e, l, l.not_gt, b]
  have h3 : adjW c r i v0 = 1 := by simp [adjW, a, (first_lt hr h0 a).not_gt, b]
  rw [h1, h2, h3]; ring

lemma degW_zero (hr : Function.Injective r) (h0 : r v0 = 0) {j : V} (hj : j ∈ zeros c v0) :
    degW c r j = #(ones c v0) - colZ (ones c v0) (mat r) j := by
  obtain ⟨a, b⟩ := mem_zeros.1 hj
  unfold degW
  rw [split_sum c v0]
  have h1 : ∑ u ∈ ones c v0, adjW c r j u = #(ones c v0) - colZ (ones c v0) (mat r) j := by
    have : ∑ u ∈ ones c v0, adjW c r j u = ∑ u ∈ ones c v0, mat r u j := by
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨a', b'⟩ := mem_ones.1 hu
      have e : j ≠ u := fun e => b (e ▸ b')
      by_cases l : r j < r u
      · simp [adjW, mat, e, l, b']
      · simp [adjW, mat, e, l, b]
    rw [this]; simp [colZ]
  have h2 : ∑ u ∈ zeros c v0, adjW c r j u = 0 := by
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨a', b'⟩ := mem_zeros.1 hu
    simp [adjW, b, b']
  have h3 : adjW c r j v0 = 0 := by simp [adjW, a, (first_lt hr h0 a).not_gt, b]
  rw [h1, h2, h3]; ring

lemma F_degW (hr : Function.Injective r) (h0 : r v0 = 0) :
    F (degW c r) = score (ones c v0) (zeros c v0) (rowS (zeros c v0) (mat r)) (colZ (ones c v0) (mat r)) := by
  set I := ones c v0 with hI
  set Z := zeros c v0 with hZ
  set x := rowS Z (mat r)
  set y := colZ I (mat r)
  have x0 : ∀ i, 0 ≤ x i := fun i => rowS_nonneg (mat01 r) i
  have y0 : ∀ j, 0 ≤ y j := fun j => colZ_nonneg (mat01 r) j
  have d0 : degW c r v0 = #I := degW_first hr h0
  have dI : ∀ i ∈ I, degW c r i = #I + x i := fun i hi => degW_one hr h0 hi
  have dZ : ∀ j ∈ Z, degW c r j = #I - y j := fun j hj => degW_zero hr h0 hj
  have r0 : ∑ w, |degW c r v0 - degW c r w|^3 = ∑ i ∈ I, x i^3 + ∑ j ∈ Z, y j^3 := by
    rw [split_sum c v0, sub_self, abs_zero]
    rw [sum_congr rfl (g := fun i => x i^3) (fun i hi => by
        rw [d0, dI i hi, show (#I:ℝ)-(#I+x i) = -x i by ring, abs_neg, abs_of_nonneg (x0 i)]),
      sum_congr (s₁ := Z) rfl (g := fun i => y i^3) (fun i hi => by
        rw [d0, dZ i hi, show (#I:ℝ)-(#I-y i) = y i by ring, abs_of_nonneg (y0 i)])]
    ring
  have rI : ∀ i ∈ I, ∑ w, |degW c r i - degW c r w|^3
      = x i^3 + (∑ i' ∈ I, |x i - x i'|^3 + ∑ j ∈ Z, (x i + y j)^3) := by
    intro i hi
    rw [split_sum c v0, dI i hi, d0, show (#I:ℝ)+x i-#I = x i by ring, abs_of_nonneg (x0 i)]
    rw [sum_congr rfl (g := fun i' => |x i - x i'|^3) (fun i' hi' => by
        rw [dI i' hi', show (#I:ℝ)+x i-(#I+x i') = x i - x i' by ring]),
      sum_congr (s₁ := Z) rfl (g := fun j => (x i + y j)^3) (fun j hj => by
        rw [dZ j hj, show (#I:ℝ)+x i-(#I-y j) = x i + y j by ring,
          abs_of_nonneg (add_nonneg (x0 i) (y0 j))])]
  have rZ : ∀ j ∈ Z, ∑ w, |degW c r j - degW c r w|^3
      = y j^3 + (∑ i ∈ I, (x i + y j)^3 + ∑ j' ∈ Z, |y j - y j'|^3) := by
    intro j hj
    rw [split_sum c v0, dZ j hj, d0, show (#I:ℝ)-y j-#I = -y j by ring, abs_neg, abs_of_nonneg (y0 j)]
    rw [sum_congr rfl (g := fun i => (x i + y j)^3) (fun i hi => by
        rw [dI i hi, show (#I:ℝ)-y j-(#I+x i) = -(x i + y j) by ring, abs_neg,
          abs_of_nonneg (add_nonneg (x0 i) (y0 j))]),
      sum_congr (s₁ := Z) rfl (g := fun j' => |y j - y j'|^3) (fun j' hj' => by
        rw [dZ j' hj', show (#I:ℝ)-y j-(#I-y j') = -(y j - y j') by ring, abs_neg])]
  unfold F score
  rw [split_sum c v0, r0, sum_congr rfl rI, sum_congr rfl rZ]
  simp only [sum_add_distrib]
  rw [sum_comm (s := Z) (t := I)]
  ring

end word

end UnevenGraph
