/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Orienting a 2-regular graph

`exists_orientation`: if every vertex of a finite simple graph `F` has exactly two neighbours, there
is a permutation `σ` with `F.Adj v (σ v)` whose two values `σ v`, `σ⁻¹ v` are exactly the neighbours
of `v`.

Proof. On darts, `next (u, v) = (v, w)` with `w` the other neighbour of `v` is a permutation, and
reversal conjugates it to its inverse. No dart lies in the `next`-orbit of its reverse: if
`rev d = next^c d`, then `rev (next^j d) = next^(c-j) d`, and `c = 2j` makes a dart equal to its own
reverse while `c = 2j + 1` makes `next` reverse a dart, both impossible. So orbits come in disjoint
reversed pairs. Keeping, in each pair, the orbit whose least element (in a fixed enumeration) is
smaller gives a `next`-closed set of darts containing exactly one direction of every edge, and `σ`
reads off the out-dart of each vertex.
-/

@[expose] public section

namespace DomaticGirth

open SimpleGraph

variable {V : Type*} (F : SimpleGraph V)

/-- Two-regularity: every vertex has exactly two (distinct) neighbours. -/
def TwoRegular : Prop := ∀ v, ∃ a b, a ≠ b ∧ ∀ x, F.Adj v x ↔ x = a ∨ x = b

namespace TwoRegular

variable {F} (hF : TwoRegular F)
include hF

/-- The other neighbour of `v`, given one neighbour `u`. -/
noncomputable def other (v u : V) : V :=
  open Classical in
  if u = (hF v).choose then (hF v).choose_spec.choose else (hF v).choose

theorem other_spec {v u : V} (hu : F.Adj v u) :
    F.Adj v (hF.other v u) ∧ hF.other v u ≠ u ∧ hF.other v (hF.other v u) = u := by
  classical
  obtain ⟨hab, hx⟩ := (hF v).choose_spec.choose_spec
  have ha := (hx _).2 (Or.inl rfl)
  have hb := (hx _).2 (Or.inr rfl)
  have hoa : hF.other v (hF v).choose = (hF v).choose_spec.choose := by simp [other]
  have hob : hF.other v (hF v).choose_spec.choose = (hF v).choose := by simp [other, Ne.symm hab]
  rcases (hx u).1 hu with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hoa, hob]
    exacts [hb, Ne.symm hab]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [hoa, hob]
    exacts [ha, hab]

/-- `next (u, v) = (v, other v u)`. -/
noncomputable def nextFun (d : F.Dart) : F.Dart :=
  ⟨(d.snd, hF.other d.snd d.fst), (hF.other_spec d.adj.symm).1⟩

theorem nextFun_symm_nextFun_symm (d : F.Dart) : hF.nextFun (hF.nextFun d.symm).symm = d := by
  ext
  · simp [nextFun, Dart.symm]
  · simpa [nextFun, Dart.symm] using (hF.other_spec d.adj).2.2

theorem symm_nextFun_symm_nextFun (d : F.Dart) : (hF.nextFun (hF.nextFun d).symm).symm = d := by
  ext
  · simpa [nextFun, Dart.symm] using (hF.other_spec d.adj.symm).2.2
  · simp [nextFun, Dart.symm]

/-- `next` as a permutation of the darts; its inverse is `rev ∘ next ∘ rev`. -/
noncomputable def next : Equiv.Perm F.Dart where
  toFun := hF.nextFun
  invFun d := (hF.nextFun d.symm).symm
  left_inv d := hF.symm_nextFun_symm_nextFun d
  right_inv d := hF.nextFun_symm_nextFun_symm d

/-- Reversal of darts, as a permutation. -/
def rev : Equiv.Perm F.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩

omit hF in
@[simp] theorem rev_apply (d : F.Dart) : rev d = d.symm := rfl

/-- Reversal conjugates `next` to its inverse. -/
theorem semiconj_rev : SemiconjBy rev hF.next hF.next⁻¹ := by
  ext d : 1
  change (hF.nextFun d).symm = (hF.nextFun d.symm.symm).symm
  simp

theorem symm_zpow_apply (j : ℤ) (d : F.Dart) :
    ((hF.next ^ j) d).symm = (hF.next ^ (-j)) d.symm := by
  have h := congrArg (fun f : Equiv.Perm F.Dart => f d) ((hF.semiconj_rev.zpow_right j).eq)
  simpa [Equiv.Perm.mul_apply, inv_zpow'] using h

theorem next_ne_symm (d : F.Dart) : hF.next d ≠ d.symm := by
  intro h
  have h2 := congrArg (fun e : F.Dart => e.snd) h
  exact (hF.other_spec d.adj.symm).2.1 (by simpa [next, nextFun, Dart.symm] using h2)

/-- **No dart is in the `next`-orbit of its reverse.** -/
theorem not_sameCycle_symm (d : F.Dart) : ¬ hF.next.SameCycle d d.symm := by
  rintro ⟨c, hc⟩
  set j := c / 2 with hj
  have key : ((hF.next ^ j) d).symm = (hF.next ^ (c - j)) d := by
    rw [hF.symm_zpow_apply, ← hc, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; omega
  rcases Int.emod_two_eq_zero_or_one c with h0 | h1
  · have : c - j = j := by omega
    rw [this] at key
    exact Dart.symm_ne _ key
  · have : c - j = 1 + j := by omega
    rw [this, zpow_add, zpow_one, Equiv.Perm.mul_apply] at key
    exact hF.next_ne_symm _ key.symm

theorem other_eq {v a b : V} (_hab : a ≠ b) (hx : ∀ x, F.Adj v x ↔ x = a ∨ x = b) :
    hF.other v a = b := by
  have h := hF.other_spec ((hx a).2 (Or.inl rfl))
  rcases (hx _).1 h.1 with h' | h'
  · exact absurd h' h.2.1
  · exact h'

section select

variable [Finite V]

omit hF in
instance : Finite F.Dart := Finite.of_injective _ Dart.toProd_injective

omit hF in
/-- A fixed injection of the darts into `ℕ`. -/
noncomputable def enc : F.Dart → ℕ := (exists_injective_nat F.Dart).choose

omit hF in
theorem enc_injective : Function.Injective (enc (F := F)) :=
  (exists_injective_nat F.Dart).choose_spec

/-- The least code of a dart in the `next`-orbit of `d`. -/
noncomputable def orbitMin (d : F.Dart) : ℕ :=
  open Classical in
  Nat.find (p := fun k => ∃ e, hF.next.SameCycle d e ∧ enc e = k)
    ⟨_, d, Equiv.Perm.SameCycle.refl _ _, rfl⟩

theorem orbitMin_spec (d : F.Dart) : ∃ e, hF.next.SameCycle d e ∧ enc e = hF.orbitMin d := by
  classical
  exact Nat.find_spec (p := fun k => ∃ e, hF.next.SameCycle d e ∧ enc e = k) _

theorem orbitMin_le {d e : F.Dart} (h : hF.next.SameCycle d e) : hF.orbitMin d ≤ enc e := by
  classical
  exact Nat.find_min' (p := fun k => ∃ e, hF.next.SameCycle d e ∧ enc e = k) _ ⟨e, h, rfl⟩

theorem orbitMin_congr {d d' : F.Dart} (h : hF.next.SameCycle d d') :
    hF.orbitMin d = hF.orbitMin d' := by
  obtain ⟨e, he, hd⟩ := hF.orbitMin_spec d
  obtain ⟨e', he', hd'⟩ := hF.orbitMin_spec d'
  refine le_antisymm ?_ ?_
  · exact hd' ▸ hF.orbitMin_le (h.trans he')
  · exact hd ▸ hF.orbitMin_le (h.symm.trans he)

theorem orbitMin_ne_symm (d : F.Dart) : hF.orbitMin d ≠ hF.orbitMin d.symm := by
  intro hEq
  obtain ⟨e, he, hd⟩ := hF.orbitMin_spec d
  obtain ⟨e', he', hd'⟩ := hF.orbitMin_spec d.symm
  have : e = e' := enc_injective (hd.trans (hEq.trans hd'.symm))
  subst this
  exact hF.not_sameCycle_symm d (he.trans he'.symm)

/-- The selected darts: those whose orbit has a smaller least code than the reversed orbit. -/
def Sel (d : F.Dart) : Prop := hF.orbitMin d < hF.orbitMin d.symm

theorem sel_symm_iff (d : F.Dart) : hF.Sel d.symm ↔ ¬ hF.Sel d := by
  have := hF.orbitMin_ne_symm d
  unfold Sel; rw [Dart.symm_symm]; omega

theorem sel_next_iff (d : F.Dart) : hF.Sel (hF.next d) ↔ hF.Sel d := by
  have h1 : hF.next.SameCycle d (hF.next d) := ⟨1, by simp⟩
  have h2 : hF.next.SameCycle d.symm (hF.next d).symm :=
    ⟨-1, by simpa using (hF.symm_zpow_apply 1 d).symm⟩
  unfold Sel; rw [hF.orbitMin_congr h1, hF.orbitMin_congr h2]

/-- The dart `(u, v)`. -/
def dt {u v : V} (h : F.Adj u v) : F.Dart := ⟨(u, v), h⟩

omit hF [Finite V] in
theorem dt_symm {u v : V} (h : F.Adj u v) : (dt h).symm = dt h.symm := rfl

omit [Finite V] in
theorem next_dt {u v : V} (h : F.Adj u v) :
    hF.next (dt h) = dt (hF.other_spec h.symm).1 := rfl

/-- Exactly one of the two out-darts at `v` is selected. -/
theorem sel_out_iff {v a b : V} (hab : a ≠ b) (hx : ∀ x, F.Adj v x ↔ x = a ∨ x = b) :
    hF.Sel (dt ((hx b).2 (Or.inr rfl))) ↔ ¬ hF.Sel (dt ((hx a).2 (Or.inl rfl))) := by
  have hva : F.Adj v a := (hx a).2 (Or.inl rfl)
  have heq : hF.next (dt hva.symm) = dt ((hx b).2 (Or.inr rfl)) := by
    rw [next_dt]; exact Dart.toProd_injective (by simp [dt, hF.other_eq hab hx])
  rw [← heq, hF.sel_next_iff, ← hF.sel_symm_iff, dt_symm]

omit [Finite V] in
/-- If `v ≠ v'` are both neighbours of `w`, they are all of them. -/
theorem nbrs_eq {w v v' : V} (hvv : v ≠ v') (h : F.Adj w v) (h' : F.Adj w v') :
    ∀ x, F.Adj w x ↔ x = v ∨ x = v' := by
  obtain ⟨a, b, hab, hx⟩ := hF w
  intro x
  rw [hx]
  rcases (hx v).1 h with rfl | rfl <;> rcases (hx v').1 h' with rfl | rfl <;>
    first | exact absurd rfl hvv | tauto

/-- The out-neighbour of `v`. -/
noncomputable def sigmaFun (v : V) : V :=
  open Classical in
  if hF.Sel (dt (((hF v).choose_spec.choose_spec.2 (hF v).choose).2 (Or.inl rfl)))
  then (hF v).choose else (hF v).choose_spec.choose

theorem adj_sigmaFun (v : V) : F.Adj v (hF.sigmaFun v) := by
  obtain ⟨hab, hx⟩ := (hF v).choose_spec.choose_spec
  unfold sigmaFun; split_ifs
  · exact (hx _).2 (Or.inl rfl)
  · exact (hx _).2 (Or.inr rfl)

theorem sel_iff_eq_sigmaFun {v w : V} (h : F.Adj v w) : hF.Sel (dt h) ↔ w = hF.sigmaFun v := by
  obtain ⟨hab, hx⟩ := (hF v).choose_spec.choose_spec
  have hxor := hF.sel_out_iff hab hx
  unfold sigmaFun
  rcases (hx w).1 h with rfl | rfl
  · split_ifs with hs
    · exact iff_of_true hs rfl
    · exact iff_of_false hs hab
  · split_ifs with hs
    · exact iff_of_false (fun hb => hxor.1 hb hs) (Ne.symm hab)
    · exact iff_of_true (hxor.2 hs) rfl

theorem sigmaFun_injective : Function.Injective hF.sigmaFun := by
  intro v v' hvv'
  by_contra hne
  set w := hF.sigmaFun v
  have hw : F.Adj v w := hF.adj_sigmaFun v
  have hw' : F.Adj v' w := hvv' ▸ hF.adj_sigmaFun v'
  have hs : hF.Sel (dt hw) := (hF.sel_iff_eq_sigmaFun hw).2 rfl
  have hs' : hF.Sel (dt hw') := (hF.sel_iff_eq_sigmaFun hw').2 hvv'
  have hx := hF.nbrs_eq hne hw.symm hw'.symm
  have hnext : hF.next (dt hw) = dt hw'.symm := by
    rw [next_dt]; exact Dart.toProd_injective (by simp [dt, hF.other_eq hne hx])
  have h1 : hF.Sel (dt hw'.symm) := hnext ▸ (hF.sel_next_iff _).2 hs
  exact (hF.sel_symm_iff (dt hw')).1 (by rwa [dt_symm]) hs'

end select

end TwoRegular

/-- **Orientation of a 2-regular graph.** If every vertex of the finite simple graph `F` has exactly
two neighbours, some permutation `σ` sends each vertex to one neighbour and has the other as its
preimage: the neighbours of `v` are exactly `σ v` and `σ⁻¹ v`. -/
theorem exists_orientation [Finite V] (hF : TwoRegular F) :
    ∃ σ : Equiv.Perm V, ∀ v x, F.Adj v x ↔ x = σ v ∨ x = σ.symm v := by
  have hbij := Finite.injective_iff_bijective.1 hF.sigmaFun_injective
  refine ⟨Equiv.ofBijective _ hbij, fun v x => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hs : hF.Sel (TwoRegular.dt h)
    · exact Or.inl ((hF.sel_iff_eq_sigmaFun h).1 hs)
    · have hs' : hF.Sel (TwoRegular.dt h.symm) := (hF.sel_symm_iff _).2 hs
      refine Or.inr ((Equiv.ofBijective _ hbij).symm_apply_eq.2 ?_).symm
      exact (hF.sel_iff_eq_sigmaFun h.symm).1 hs'
  · rintro (rfl | rfl)
    · exact hF.adj_sigmaFun v
    · have := hF.adj_sigmaFun ((Equiv.ofBijective _ hbij).symm v)
      rw [show hF.sigmaFun ((Equiv.ofBijective _ hbij).symm v) = v from
        (Equiv.ofBijective _ hbij).apply_symm_apply v] at this
      exact this.symm

end DomaticGirth
