import LeanProofs.CubeTiling.Rooted
import LeanProofs.CubeTiling.State

/-!
# Groups of four cells (Definition 3.1 and equations (5))

The labels of the cells `x i` and `l i` of the groups can be chosen freely without changing the label
of any cell outside the groups; they determine the labels of `y i` and `q i`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {m : ℕ}

/-- `m` groups. The cells are `x i`, its only child `l i`, and the leaves `y i`, `q i`, opposite to
`x i` and `l i`. The parents of `x i`, `y i`, `q i` are the anchors `a i`, `b i`, `c i`. -/
structure Grp (p : V → Option V) (opp : V → V) (x l y q a b c : Fin m → V) : Prop where
  px : ∀ i, p (x i) = some (a i)
  pl : ∀ i, p (l i) = some (x i)
  py : ∀ i, p (y i) = some (b i)
  pq : ∀ i, p (q i) = some (c i)
  cx : ∀ i u, p u = some (x i) → u = l i
  cl : ∀ i u, p u ≠ some (l i)
  cy : ∀ i u, p u ≠ some (y i)
  cq : ∀ i u, p u ≠ some (q i)
  oxy : ∀ i, opp (x i) = y i
  olq : ∀ i, opp (l i) = q i
  injx : Function.Injective x
  oa : ∀ i j, a i ≠ x j
  ob : ∀ i j, b i ≠ x j
  oc : ∀ i j, c i ≠ x j

/-- A cell outside the groups. -/
def Out (x l y q : Fin m → V) (v : V) : Prop := ∀ i, v ≠ x i ∧ v ≠ l i ∧ v ≠ y i ∧ v ≠ q i

theorem leaf_le {p : V → Option V} {v w : V} (hv : ∀ u, p u ≠ some v) (h : Le p v w) : w = v := by
  by_contra hne
  obtain ⟨z, hz, -⟩ := h.child (Ne.symm hne)
  exact hv z hz

namespace Grp
variable {p : V → Option V} {opp : V → V} {x l y q a b c : Fin m → V} (G : Grp p opp x l y q a b c)
  {o : V} (H : RT p o) (hopp : IsPairing opp)
include G

theorem oyx (hopp : IsPairing opp) (i) : opp (y i) = x i := by rw [← G.oxy, hopp.invol]
theorem oql (hopp : IsPairing opp) (i) : opp (q i) = l i := by rw [← G.olq, hopp.invol]

theorem x_ne_l (i j) : x i ≠ l j := fun e => G.cl j (l i) (e ▸ G.pl i)
theorem x_ne_y (i j) : x i ≠ y j := fun e => G.cy j (l i) (e ▸ G.pl i)
theorem x_ne_q (i j) : x i ≠ q j := fun e => G.cq j (l i) (e ▸ G.pl i)
theorem l_ne_y (i j) : l i ≠ y j := fun e => by
  have := G.pl i; rw [e, G.py] at this; exact G.ob _ _ (Option.some.inj this)
theorem l_ne_q (i j) : l i ≠ q j := fun e => by
  have := G.pl i; rw [e, G.pq] at this; exact G.oc _ _ (Option.some.inj this)
theorem injl : Function.Injective l := fun i j h => G.injx (by
  have := G.pl i; rw [h, G.pl] at this; exact (Option.some.inj this).symm)
include hopp in
theorem y_ne_q (i j) : y i ≠ q j := fun e => G.x_ne_l i j (by rw [← G.oyx hopp, e, G.oql hopp])
include hopp in
theorem injy : Function.Injective y := fun i j h => G.injx (by rw [← G.oyx hopp, h, G.oyx hopp])
include hopp in
theorem injq : Function.Injective q := fun i j h => G.injl (by rw [← G.oql hopp, h, G.oql hopp])

theorem has_child {v u : V} (h : p v = some u) : (∀ i, u ≠ l i) ∧ (∀ i, u ≠ y i) ∧ ∀ i, u ≠ q i :=
  ⟨fun i e => G.cl i v (e ▸ h), fun i e => G.cy i v (e ▸ h), fun i e => G.cq i v (e ▸ h)⟩

theorem out_of_child {v u : V} (h : p v = some u) (hx : ∀ i, u ≠ x i) : Out x l y q u := fun i =>
  ⟨hx i, (G.has_child h).1 i, (G.has_child h).2.1 i, (G.has_child h).2.2 i⟩

theorem out_a (i) : Out x l y q (a i) := G.out_of_child (G.px i) (G.oa i)
theorem out_b (i) : Out x l y q (b i) := G.out_of_child (G.py i) (G.ob i)
theorem out_c (i) : Out x l y q (c i) := G.out_of_child (G.pq i) (G.oc i)

theorem out_parent {v u : V} (h : p v = some u) (hv : Out x l y q v) : Out x l y q u :=
  G.out_of_child h fun i e => (hv i).2.1 (G.cx i v (e ▸ h))

include H in
theorem out_root : Out x l y q o := fun i => by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · have := G.px i; rw [H.root] at this; cases this
  · have := G.pl i; rw [H.root] at this; cases this
  · have := G.py i; rw [H.root] at this; cases this
  · have := G.pq i; rw [H.root] at this; cases this

theorem le_x {i : Fin m} {v : V} (h : Le p (x i) v) : v = x i ∨ v = l i := by
  by_cases e : x i = v
  · exact Or.inl e.symm
  · obtain ⟨z, hz, h2⟩ := h.child e
    rw [G.cx i z hz] at h2
    exact Or.inr (leaf_le (G.cl i) h2)

theorem seed_x (i) : ¬ Le p (opp (x i)) (x i) := by
  rw [G.oxy]; exact fun h => G.x_ne_y i i (leaf_le (G.cy i) h)
include hopp in
theorem seed_y (i) : ¬ Le p (opp (y i)) (y i) := by
  rw [G.oyx hopp]
  exact fun h => (G.le_x h).elim (fun e => G.x_ne_y i i e.symm) fun e => G.l_ne_y i i e.symm
theorem seed_l (i) : ¬ Le p (opp (l i)) (l i) := by
  rw [G.olq]; exact fun h => G.l_ne_q i i (leaf_le (G.cq i) h)
include hopp in
theorem seed_q (i) : ¬ Le p (opp (q i)) (q i) := by
  rw [G.oql hopp]; exact fun h => G.l_ne_q i i (leaf_le (G.cl i) h).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rolling opp (gr p) ι) (hL : Legal opp (gr p))
include H hopp hL

/-- The edges with the axis of `x i`. -/
theorem heads_x {i : Fin m} {k : ι} (hk : R.Ax (x i) k) (z : V) : R.Ax z k → z = x i ∨ z = y i := by
  induction z using H.acyc.transGen.induction with
  | _ z ih =>
    intro hz
    by_cases hc : Le p (opp z) z
    · exfalso
      obtain ⟨w, hw, h1, h2, h3⟩ := R.st_copy H hL hopp hc
      have h4 : R.Ax w k := by rw [Rolling.Ax, h3]; exact hz
      have hlt := (Relation.reflTransGen_iff_eq_or_transGen.1 h1).resolve_left (Ne.symm h2)
      rcases ih w hlt h4 with e | e
      · subst e
        rcases G.le_x h1 with e | e
        · exact h2 e.symm
        · rw [G.px, e, G.olq] at hw
          exact (G.out_a i i).2.2.2 (Option.some.inj hw)
      · subst e; exact h2 (leaf_le (G.cy i) h1).symm
    · rcases R.seeds_eq H hopp hL hz hk hc (G.seed_x i) with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [e, G.oxy])

/-- The edges with the axis of `l i`. -/
theorem heads_l {i : Fin m} {k : ι} (hk : R.Ax (l i) k) (z : V) : R.Ax z k → z = l i ∨ z = q i := by
  induction z using H.acyc.transGen.induction with
  | _ z ih =>
    intro hz
    by_cases hc : Le p (opp z) z
    · exfalso
      obtain ⟨w, hw, h1, h2, h3⟩ := R.st_copy H hL hopp hc
      have h4 : R.Ax w k := by rw [Rolling.Ax, h3]; exact hz
      have hlt := (Relation.reflTransGen_iff_eq_or_transGen.1 h1).resolve_left (Ne.symm h2)
      rcases ih w hlt h4 with e | e
      · subst e; exact h2 (leaf_le (G.cl i) h1).symm
      · subst e; exact h2 (leaf_le (G.cq i) h1).symm
    · rcases R.seeds_eq H hopp hL hz hk hc (G.seed_l i) with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [e, G.olq])

theorem st_y (i) : R.st (y i) = - R.st (x i) := by
  have h1 : x i ≠ o := fun e => (G.out_root H i).1 e.symm
  have h2 : y i ≠ o := fun e => (G.out_root H i).2.2.1 e.symm
  rw [R.st_seed H hopp h1 (G.seed_x i), R.st_seed H hopp h2 (G.seed_y hopp i), ← G.oxy,
    (R.frame o).neg]

theorem st_q (i) : R.st (q i) = - R.st (l i) := by
  have h1 : l i ≠ o := fun e => (G.out_root H i).2.1 e.symm
  have h2 : q i ≠ o := fun e => (G.out_root H i).2.2.2 e.symm
  rw [R.st_seed H hopp h1 (G.seed_l i), R.st_seed H hopp h2 (G.seed_q hopp i), ← G.olq,
    (R.frame o).neg]

theorem val_single_mul {M : ℕ} [NeZero M] {v : V} (hv : v ≠ o) {k : ι} (hk : R.Ax v k)
    (δ : ι → ZMod M) (z : ZMod M) (h : δ k = (R.st v k : ZMod M) * z) : val δ (R.st v) = z := by
  obtain ⟨j, s, hs, e⟩ := R.st_single H hL hv
  have hj : k = j := by
    by_contra hne; rw [Rolling.Ax, e, Pi.single_eq_of_ne hne] at hk; exact hk rfl
  subst hj
  unfold val
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [e, Pi.single_eq_of_ne hi]; simp) (by simp), h, e]
  rcases hs with rfl | rfl <;> simp

/-- **Free labels in the groups.** -/
theorem relabel {M : ℕ} [NeZero M] (h0 : R.pos o = 0) (t : ι → ZMod M) (X P : Fin m → ZMod M) :
    ∃ t' : ι → ZMod M, (∀ v, Out x l y q v → val t' (R.pos v) = val t (R.pos v)) ∧
      ∀ i, val t' (R.pos (x i)) = X i ∧ val t' (R.pos (l i)) = P i ∧
        val t' (R.pos (y i)) = val t (R.pos (a i)) + val t (R.pos (b i)) - X i ∧
        val t' (R.pos (q i)) = X i + val t (R.pos (c i)) - P i := by
  let dx : Fin m → ZMod M := fun i => X i - val t (R.pos (x i))
  let dl : Fin m → ZMod M := fun i => P i - val t (R.pos (l i)) - dx i
  let δ : ι → ZMod M := fun k =>
    if h : ∃ i, R.Ax (x i) k then (R.st (x h.choose) k : ZMod M) * dx h.choose else
    if h : ∃ i, R.Ax (l i) k then (R.st (l h.choose) k : ZMod M) * dl h.choose else 0
  have nx : ∀ i, x i ≠ o := fun i e => (G.out_root H i).1 e.symm
  have nl : ∀ i, l i ≠ o := fun i e => (G.out_root H i).2.1 e.symm
  have ex : ∀ i, val δ (R.st (x i)) = dx i := by
    intro i
    obtain ⟨k, hk⟩ := R.exists_ax H hL (nx i)
    refine G.val_single_mul H hopp R hL (nx i) hk δ _ ?_
    have h : ∃ i, R.Ax (x i) k := ⟨i, hk⟩
    have e : h.choose = i := by
      rcases G.heads_x H hopp R hL hk _ h.choose_spec with e | e
      · exact G.injx e
      · exact absurd e (G.x_ne_y _ _)
    simp only [δ]; rw [dif_pos h, e]
  have el : ∀ i, val δ (R.st (l i)) = dl i := by
    intro i
    obtain ⟨k, hk⟩ := R.exists_ax H hL (nl i)
    refine G.val_single_mul H hopp R hL (nl i) hk δ _ ?_
    have h' : ¬ ∃ i, R.Ax (x i) k := fun ⟨j, hj⟩ => by
      rcases G.heads_l H hopp R hL hk _ hj with e | e
      · exact G.x_ne_l _ _ e
      · exact G.x_ne_q _ _ e
    have h : ∃ i, R.Ax (l i) k := ⟨i, hk⟩
    have e : h.choose = i := by
      rcases G.heads_l H hopp R hL hk _ h.choose_spec with e | e
      · exact G.injl e
      · exact absurd e (G.l_ne_q _ _)
    simp only [δ]; rw [dif_neg h', dif_pos h, e]
  have vneg : ∀ (τ : ι → ZMod M) f, val τ (-f) = - val τ f := fun τ f => by
    simp [val, Finset.sum_neg_distrib]
  have vadd : ∀ (τ : ι → ZMod M) f g, val τ (f + g) = val τ f + val τ g := fun τ f g => by
    simp [val, add_mul, Finset.sum_add_distrib]
  have vt : ∀ f, val (t + δ) f = val t f + val δ f := fun f => by
    simp [val, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ v, Out x l y q v → val δ (R.pos v) = 0 := by
    refine H.induct (P := fun v => Out x l y q v → val δ (R.pos v) = 0) (fun _ => by rw [h0]; simp [val]) ?_
    intro v u h ih hv
    rw [R.pos_step H h, vadd, ih (G.out_parent h hv), zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : R.Ax v k
    · have g1 : ¬ ∃ i, R.Ax (x i) k := fun ⟨i, hi⟩ => by
        rcases G.heads_x H hopp R hL hi _ hk with e | e
        · exact (hv i).1 e
        · exact (hv i).2.2.1 e
      have g2 : ¬ ∃ i, R.Ax (l i) k := fun ⟨i, hi⟩ => by
        rcases G.heads_l H hopp R hL hi _ hk with e | e
        · exact (hv i).2.1 e
        · exact (hv i).2.2.2 e
      simp only [δ]; rw [dif_neg g1, dif_neg g2, mul_zero]
    · have : R.st v k = 0 := by_contra hk
      rw [this]; simp
  refine ⟨t + δ, fun v hv => by rw [vt, h1 v hv, add_zero], fun i => ?_⟩
  have px := R.pos_step H (G.px i)
  have pl := R.pos_step H (G.pl i)
  have py := R.pos_step H (G.py i)
  have pq := R.pos_step H (G.pq i)
  have h2 : val δ (R.pos (x i)) = dx i := by rw [px, vadd, h1 _ (G.out_a i), ex, zero_add]
  have h3 : val δ (R.pos (l i)) = dx i + dl i := by rw [pl, vadd, h2, el]
  have h4 : val δ (R.pos (y i)) = - dx i := by
    rw [py, vadd, h1 _ (G.out_b i), G.st_y H hopp R hL, vneg, ex, zero_add]
  have h5 : val δ (R.pos (q i)) = - dl i := by
    rw [pq, vadd, h1 _ (G.out_c i), G.st_q H hopp R hL, vneg, el, zero_add]
  have k1 : val t (R.pos (x i)) = val t (R.pos (a i)) + val t (R.st (x i)) := by rw [px, vadd]
  have k2 : val t (R.pos (y i)) = val t (R.pos (b i)) - val t (R.st (x i)) := by
    rw [py, vadd, G.st_y H hopp R hL, vneg]; ring
  have k3 : val t (R.pos (l i)) = val t (R.pos (x i)) + val t (R.st (l i)) := by rw [pl, vadd]
  have k4 : val t (R.pos (q i)) = val t (R.pos (c i)) - val t (R.st (l i)) := by
    rw [pq, vadd, G.st_q H hopp R hL, vneg]; ring
  rw [vt, vt, vt, vt, h2, h3, h4, h5]
  refine ⟨by simp only [dx]; ring, by simp only [dl]; ring, ?_, ?_⟩
  · simp only [dx]; rw [k2]; linear_combination k1
  · simp only [dl, dx]; rw [k4]; linear_combination k3

end Grp
end CubeTiling
