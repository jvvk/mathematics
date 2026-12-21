/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth336.Count
public import LeanProofs.DomaticGirth.OfGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Cubic graphs of girth at least 337 have domatic number three

**Main theorems.**

* `domatic_three_of_girth_337`: a finite cubic graph with a perfect matching and girth at least
  `337` splits into three dominating sets.
* `domatic_three_of_bipartite_girth_336`: a finite cubic bipartite graph with a perfect matching and
  girth at least `336` splits into three dominating sets. (Every cubic bipartite graph has a perfect
  matching, by König's theorem (D. König, Math. Ann. 77 (1916) 453–465); the matching is taken as a
  hypothesis here, as in `DomaticGirth.domatic_three_of_girth`.)

Construction (Codex round 3, Theorem A; working text `checks/codex-round3/result.md`, cold-checked in
`STATUS.md`): windows of length `W = 84`, slots of length in `[2 W, B]` with `B = 252` (`251` when
all cycles are even), two candidate windows per slot chosen by a fair coin, offers from the
unselected candidates and private coins, and an exact window-failure computation
(`Window.missTotal_eq`, the proof's computer-assisted step, checked by the kernel). The local lemma
closes with `e · pBad · (29242 + 1) ≤ 1` (about `0.944`).

STATUS (2026-12-21): see `LEAN336_PLAN.md`.
-/

@[expose] public section

namespace DomaticGirth336

open DomaticGirth

/-- Under `Far K`, every `σ`-cycle has length at least `K`. -/
theorem per_ge_of_far {V : Type*} [Finite V] {P : CycleModel V} {K : ℕ} (hP : P.Far K) (v : V) :
    K ≤ P.per v := by
  by_contra h
  apply hP.cycle_long v (P.per v) (by have := P.per_pos v; omega)
    (by rw [Nat.abs_cast]; exact_mod_cast (by omega : P.per v < K))
  rw [zpow_natCast, P.pow_per]

/-- **The construction in the cycle model.** If `P` is `Far (W + B + 1)`, every `σ`-cycle has
length at least `4 W`, and the slot bound `B ≤ 252` allows slotting, `P` has a domatic colouring. -/
theorem exists_colouring {V : Type*} [Fintype V] (P : CycleModel V) (B : ℕ) (hB252 : B ≤ 252)
    (hP : P.Far (W + B + 1)) (hL : ∀ v, 4 * W ≤ P.per v)
    (hB : ∀ v, 3 * W ≤ B ∨ (P.per v % 2 = 0 ∧ 3 * W ≤ B + 1)) :
    ∃ φ : V → ZMod 3, P.IsDomatic φ := by
  classical
  let D := CycleModel.slots P B hL hB
  haveI : Finite (CycleModel.Idx P) :=
    Finite.of_surjective D.slot fun s => ⟨D.base s, D.slot_base s⟩
  haveI := Fintype.ofFinite (CycleModel.Idx P)
  obtain ⟨ω, hω⟩ := UniformPi.exists_avoid (ι := CycleModel.Idx P ⊕ CycleModel.Idx P ⊕ V) (X := X)
    D.Bad D.vbl D.determined_bad (fun k => D.card_nbhd_le hB252 k)
    (fun k => (D.measureReal_bad_eq hP k.1 k.2).le) lll_numeric
  exact D.isDomatic_of_good hω

/-- A cubic graph with a perfect matching and girth at least `L` has a cycle model satisfying
`Far L` whose `σ` follows edges of `G`, and whose domatic colourings are domatic colourings of the
graph. -/
theorem exists_cycleModel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3) (M : G.Subgraph) (hM : M.IsPerfectMatching)
    {L : ℕ} (hg : (L : ℕ∞) ≤ G.egirth) :
    ∃ P : CycleModel V, P.Far L ∧ (∀ v, G.Adj v (P.σ v)) ∧
      ∀ φ, P.IsDomatic φ → IsDomatic G φ := by
  classical
  have h2 := twoRegular_twoFactor hM h3
  obtain ⟨σ, hσ⟩ := exists_orientation (twoFactor M) h2
  have hF : ∀ v, (twoFactor M).Adj v (σ v) := fun v => (hσ v _).2 (Or.inl rfl)
  have hF' : ∀ v, (twoFactor M).Adj v (σ.symm v) := fun v => (hσ v _).2 (Or.inr rfl)
  have hσG : ∀ v, G.Adj v (σ v) := fun v => (twoFactor_adj.1 (hF v)).1
  have hmateG : ∀ v, G.Adj v (mate hM v) := fun v => (adj_mate hM v).adj_sub
  have hσm : ∀ v, σ v ≠ mate hM v := fun v he =>
    (twoFactor_adj.1 (hF v)).2 (he ▸ adj_mate hM v)
  have hσσ : ∀ v, σ v ≠ σ.symm v := by
    intro v he
    obtain ⟨a, b, hab, hx⟩ := h2 v
    have ha := (hσ v a).1 ((hx a).2 (Or.inl rfl))
    have hb := (hσ v b).1 ((hx b).2 (Or.inr rfl))
    rw [← he, or_self] at ha hb
    exact hab (ha.trans hb.symm)
  refine ⟨⟨σ, mate hM, mate_mate hM⟩, far_of_egirth hσG hmateG (mate_mate hM) hσm hσσ hg, hσG,
    fun φ hφ v c => ?_⟩
  rcases hφ v c with h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨σ v, hσG v, h⟩
  · exact Or.inr ⟨σ.symm v, (twoFactor_adj.1 (hF' v)).1, h⟩
  · exact Or.inr ⟨mate hM v, hmateG v, h⟩

/-- In a bipartite graph, a permutation along edges has even cycles. -/
theorem per_even_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V} (hbip : G.Colorable 2)
    (P : CycleModel V) (hσ : ∀ v, G.Adj v (P.σ v)) (v : V) : P.per v % 2 = 0 := by
  obtain ⟨C⟩ := hbip
  have hstep : ∀ w, ((C (P.σ w) : Fin 2) : ℕ) = (((C w : Fin 2) : ℕ) + 1) % 2 := by
    intro w
    have hne : C (P.σ w) ≠ C w := fun h => C.valid (hσ w).symm h
    have h1 := (C w).isLt
    have h2 := (C (P.σ w)).isLt
    have : ((C (P.σ w) : Fin 2) : ℕ) ≠ ((C w : Fin 2) : ℕ) := fun h => hne (Fin.ext h)
    omega
  have hpow : ∀ n : ℕ, ((C ((P.σ ^ n) v) : Fin 2) : ℕ) = (((C v : Fin 2) : ℕ) + n) % 2 := by
    intro n
    induction n with
    | zero => simp [Nat.mod_eq_of_lt (C v).isLt]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
      omega
  have := hpow (P.per v)
  rw [P.pow_per] at this
  have h1 := (C v).isLt
  omega

/-- **Main theorem.** A finite cubic graph with a perfect matching and girth at least `337` splits
into three dominating sets. -/
theorem domatic_three_of_girth_337 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3) (M : G.Subgraph) (hM : M.IsPerfectMatching)
    (hg : (337 : ℕ∞) ≤ G.egirth) : ∃ φ : V → ZMod 3, IsDomatic G φ := by
  obtain ⟨P, hP, -, hdom⟩ := exists_cycleModel G h3 M hM (L := W + 252 + 1)
    (by rw [W_eq]; exact hg)
  have hL : ∀ v, 4 * W ≤ P.per v := fun v => le_trans (by rw [W_eq]; norm_num) (per_ge_of_far hP v)
  obtain ⟨φ, hφ⟩ := exists_colouring P 252 le_rfl hP hL fun _ => Or.inl (by rw [W_eq])
  exact ⟨φ, hdom φ hφ⟩

/-- **Main theorem, bipartite case.** A finite cubic bipartite graph with a perfect matching and
girth at least `336` splits into three dominating sets. -/
theorem domatic_three_of_bipartite_girth_336 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3) (hbip : G.Colorable 2) (M : G.Subgraph)
    (hM : M.IsPerfectMatching) (hg : (336 : ℕ∞) ≤ G.egirth) :
    ∃ φ : V → ZMod 3, IsDomatic G φ := by
  obtain ⟨P, hP, hσ, hdom⟩ := exists_cycleModel G h3 M hM (L := W + 251 + 1)
    (by rw [W_eq]; exact hg)
  have hL : ∀ v, 4 * W ≤ P.per v := fun v => le_trans (by rw [W_eq]) (per_ge_of_far hP v)
  obtain ⟨φ, hφ⟩ := exists_colouring P 251 (by norm_num) hP hL fun v =>
    Or.inr ⟨per_even_of_colorable hbip P hσ v, by rw [W_eq]⟩
  exact ⟨φ, hdom φ hφ⟩

end DomaticGirth336
