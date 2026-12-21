/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth.Statement
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import LeanProofs.DomaticGirth.Orientation

/-!
# From a cubic graph with a perfect matching to a cycle model

Towards `exists_cycleModel` (stated in `LeanProofs.DomaticGirth.Main`).

* `egirth_le_of_walk_avoiding`: a walk from `v` to `u` that avoids the edge `uv` closes, with that
  edge, a cycle no longer than the walk plus one. This is the single girth fact the three `Far`
  properties need.
-/

@[expose] public section

namespace DomaticGirth

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk from `v` to `u` avoiding the edge `uv` gives `girth ≤ length + 1`: shortcut it to a path
(which still avoids `uv`) and close it with the edge. -/
theorem egirth_le_of_walk_avoiding {u v : V} (h : G.Adj u v) (q : G.Walk v u)
    (hq : s(u, v) ∉ q.edges) : G.egirth ≤ q.length + 1 := by
  classical
  have hc : (Walk.cons h q.bypass).IsCycle :=
    (Walk.cons_isCycle_iff _ h).2 ⟨q.bypass_isPath, fun hm => hq (q.edges_bypass_subset_edges hm)⟩
  calc G.egirth ≤ (Walk.cons h q.bypass).length := hc.egirth_le_length
    _ = q.bypass.length + 1 := by simp
    _ ≤ q.length + 1 := by exact_mod_cast Nat.add_le_add_right q.length_bypass_le_length 1

section construction

variable {M : G.Subgraph} (hM : M.IsPerfectMatching)

/-- The matching partner. -/
noncomputable def mate (hM : M.IsPerfectMatching) (v : V) : V :=
  (Subgraph.isPerfectMatching_iff.1 hM v).exists.choose

theorem adj_mate (v : V) : M.Adj v (mate hM v) :=
  (Subgraph.isPerfectMatching_iff.1 hM v).exists.choose_spec

theorem eq_mate_of_adj {v w : V} (h : M.Adj v w) : w = mate hM v :=
  (Subgraph.isPerfectMatching_iff.1 hM v).unique h (adj_mate hM v)

theorem mate_mate (v : V) : mate hM (mate hM v) = v :=
  (eq_mate_of_adj hM (adj_mate hM v).symm).symm

/-- The 2-factor `G - M`. -/
def twoFactor (M : G.Subgraph) : SimpleGraph V := G \ M.spanningCoe

theorem twoFactor_adj {u v : V} : (twoFactor M).Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := by
  simp [twoFactor]

include hM in
theorem twoRegular_twoFactor [Fintype V] [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3) :
    TwoRegular (twoFactor M) := by
  classical
  intro v
  have hmem : mate hM v ∈ G.neighborFinset v :=
    (mem_neighborFinset _ _ _).2 (adj_mate hM v).adj_sub
  have hcard : ((G.neighborFinset v).erase (mate hM v)).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, h3.degree_eq]
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hcard
  refine ⟨a, b, hab, fun x => ?_⟩
  rw [twoFactor_adj, show (x = a ∨ x = b) ↔ x ∈ (G.neighborFinset v).erase (mate hM v) by
    rw [hs]; simp, Finset.mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨hx, hm⟩; exact ⟨fun he => hm (he ▸ adj_mate hM v), hx⟩
  · rintro ⟨hne, hx⟩; exact ⟨hx, fun hm => hne (eq_mate_of_adj hM hm)⟩

end construction

section walks

variable (σ : Equiv.Perm V) (hσ : ∀ v, G.Adj v (σ v))

/-- The walk `v, σ v, …, σⁿ v`. -/
def sWalk : (v : V) → (n : ℕ) → G.Walk v ((σ ^ n) v)
  | v, 0 => Walk.nil.copy rfl (by simp)
  | v, n + 1 => (Walk.cons (hσ v) (sWalk (σ v) n)).copy rfl (by rw [pow_succ, Equiv.Perm.mul_apply])

theorem length_sWalk (v : V) (n : ℕ) : (sWalk σ hσ v n).length = n := by
  induction n generalizing v with
  | zero => simp [sWalk]
  | succ n ih => simp [sWalk, ih]

theorem mem_edges_sWalk {v : V} {n : ℕ} {e : Sym2 V} (he : e ∈ (sWalk σ hσ v n).edges) :
    ∃ k < n, e = s((σ ^ k) v, (σ ^ (k + 1)) v) := by
  induction n generalizing v with
  | zero => simp [sWalk] at he
  | succ n ih =>
    simp only [sWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨0, n.succ_pos, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih he
      refine ⟨k + 1, by omega, ?_⟩
      simp only [pow_succ, Equiv.Perm.mul_apply]

include hσ in
/-- For every integer `j` a walk of length `|j|` joins `v` and `σʲ v`, using only edges `aσa`. -/
theorem exists_zWalk (v : V) (j : ℤ) : ∃ q : G.Walk v ((σ ^ j) v),
    q.length = j.natAbs ∧ ∀ e ∈ q.edges, ∃ a, e = s(a, σ a) := by
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · refine ⟨(sWalk σ hσ v n).copy rfl (by simp), by simp [length_sWalk], fun e he => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_edges_sWalk σ hσ (by simpa using he)
    exact ⟨(σ ^ k) v, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  · refine ⟨((sWalk σ hσ ((σ ^ (-(n : ℤ))) v) n).copy rfl (by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp)).reverse,
      by simp [length_sWalk], fun e he => ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_copy] at he
    obtain ⟨k, -, rfl⟩ := mem_edges_sWalk σ hσ he
    exact ⟨_, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

end walks

section far

variable {σ : Equiv.Perm V} {mate : V → V} (hσ : ∀ v, G.Adj v (σ v)) (hmate : ∀ v, G.Adj v (mate v))
  (hmm : ∀ v, mate (mate v) = v) (hσm : ∀ v, σ v ≠ mate v) (hσσ : ∀ v, σ v ≠ σ.symm v)
  {L : ℕ} (hg : (L : ℕ∞) ≤ G.egirth)

include hg in
theorem false_of_egirth_le {n : ℕ} (hn : n + 1 < L) (h : G.egirth ≤ (n : ℕ∞) + 1) : False := by
  have := hg.trans h
  norm_cast at this
  omega

include hmm hσm in
theorem sigma_edge_ne_mate_edge (a y : V) : s(a, σ a) ≠ s(y, mate y) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact hσm a h2
  · exact hσm (mate y) (by rw [h2, hmm])

include hσ hmate hmm hσm hg in
theorem far_mate {v : V} {j : ℤ} (hj : |j| + 1 < L) : (σ ^ j) v ≠ mate v := by
  intro heq
  obtain ⟨q, hlen, hedges⟩ := exists_zWalk σ hσ v j
  refine false_of_egirth_le hg (n := j.natAbs) (by rw [Int.abs_eq_natAbs] at hj; omega) ?_
  rw [← hlen, ← Walk.length_copy q rfl heq]
  refine egirth_le_of_walk_avoiding (hmate v).symm (q.copy rfl heq) fun hm => ?_
  rw [Walk.edges_copy] at hm
  obtain ⟨a, ha⟩ := hedges _ hm
  exact sigma_edge_ne_mate_edge hmm hσm a v (ha ▸ Sym2.eq_swap)

include hσ hσσ hg in
theorem far_cycle {v : V} {j : ℤ} (hj0 : j ≠ 0) (hj : |j| < L) : (σ ^ j) v ≠ v := by
  classical
  intro heq
  set N := j.natAbs with hNdef
  have hNpos : 0 < N := Int.natAbs_pos.2 hj0
  have hNL : N < L := by rw [Int.abs_eq_natAbs] at hj; omega
  have hN : (σ ^ N) v = v := by
    rcases Int.natAbs_eq j with h | h
    · rw [h, zpow_natCast] at heq; exact heq
    · have h2 := congrArg (σ ^ (N : ℤ)) heq
      rw [← Equiv.Perm.mul_apply, ← zpow_add, h, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply, zpow_natCast] at h2
      exact h2.symm
  have hex : ∃ n, 0 < n ∧ (σ ^ n) v = v := ⟨N, hNpos, hN⟩
  set m := Nat.find hex with hmdef
  obtain ⟨hmpos, hm⟩ : 0 < m ∧ (σ ^ m) v = v := Nat.find_spec hex
  have hmin : ∀ n, n < m → ¬ (0 < n ∧ (σ ^ n) v = v) := fun n hn => Nat.find_min hex hn
  have hmN : m ≤ N := Nat.find_min' hex ⟨hNpos, hN⟩
  have hm1 : m ≠ 1 := by
    rintro h1; rw [h1, pow_one] at hm; exact G.irrefl (hm ▸ hσ v)
  have hm2 : m ≠ 2 := by
    rintro h2; rw [h2, pow_two, Equiv.Perm.mul_apply] at hm
    exact hσσ v ((Equiv.symm_apply_eq σ).2 hm.symm).symm
  have hshift : ∀ k : ℕ, (σ ^ k) (σ v) = (σ ^ (k + 1)) v := fun k => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have hend : (σ ^ (m - 1)) (σ v) = v := by rw [hshift, Nat.sub_add_cancel hmpos, hm]
  let q := (sWalk σ hσ (σ v) (m - 1)).copy rfl hend
  refine false_of_egirth_le hg (n := m - 1) (by omega) ?_
  have hlen : q.length = m - 1 := by simp [q, length_sWalk]
  rw [← hlen]
  refine egirth_le_of_walk_avoiding (hσ v) q fun he => ?_
  rw [Walk.edges_copy] at he
  obtain ⟨k, hk, hke⟩ := mem_edges_sWalk σ hσ he
  rw [hshift, hshift, add_assoc] at hke
  rcases Sym2.eq_iff.1 hke with ⟨h1, -⟩ | ⟨h2, h1⟩
  · exact hmin (k + 1) (by omega) ⟨by omega, h1.symm⟩
  · rw [pow_succ', Equiv.Perm.mul_apply] at h1
    have hk0 : (σ ^ k) v = v := σ.injective h1.symm
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have : m ≤ 2 := Nat.find_min' hex ⟨by norm_num, by simpa using h2.symm⟩
      omega
    · exact hmin k (by omega) ⟨hkpos, hk0⟩

include hσ hmate hmm hσm hσσ hg in
theorem far_two_mates {v : V} {i j : ℤ} (hij : i ≠ 0 ∨ j ≠ 0) (hK : |i| + |j| + 2 < L) :
    mate ((σ ^ i) v) ≠ (σ ^ j) (mate v) := by
  intro heq
  obtain ⟨q1, hl1, he1⟩ := exists_zWalk σ hσ v i
  obtain ⟨q2, hl2, he2⟩ := exists_zWalk σ hσ (mate v) j
  let q : G.Walk v (mate v) := q1.append (Walk.cons (hmate _) (q2.reverse.copy heq.symm rfl))
  have hlen : q.length = (i.natAbs + j.natAbs) + 1 := by
    simp [q, hl1, hl2]; omega
  have hi := abs_nonneg i
  have hj := abs_nonneg j
  refine false_of_egirth_le hg (n := (i.natAbs + j.natAbs) + 1)
    (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hK; omega) ?_
  rw [← hlen]
  refine egirth_le_of_walk_avoiding (hmate v).symm q fun hm => ?_
  simp only [q, Walk.edges_append, Walk.edges_cons, Walk.edges_copy, Walk.edges_reverse,
    List.mem_append, List.mem_cons, List.mem_reverse] at hm
  rcases hm with hm | hm | hm
  · obtain ⟨a, ha⟩ := he1 _ hm
    exact sigma_edge_ne_mate_edge hmm hσm a v (ha ▸ Sym2.eq_swap)
  · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact far_mate hσ hmate hmm hσm hg (j := i) (by omega) h1.symm
    · rcases eq_or_ne i 0 with rfl | hi0
      · have hj0 : j ≠ 0 := hij.resolve_left (by simp)
        exact far_cycle hσ hσσ hg hj0 (by omega) (by simpa using heq.symm)
      · exact far_cycle hσ hσσ hg hi0 (by omega) h2.symm
  · obtain ⟨a, ha⟩ := he2 _ hm
    exact sigma_edge_ne_mate_edge hmm hσm a v (ha ▸ Sym2.eq_swap)

include hσ hmate hσm hσσ hg in
/-- The girth gives the `Far` properties of the cycle model. -/
theorem far_of_egirth : (⟨σ, mate, hmm⟩ : CycleModel V).Far L where
  cycle_long _ _ hj0 hj := far_cycle hσ hσσ hg hj0 hj
  mate_far _ _ hj := far_mate hσ hmate hmm hσm hg hj
  two_mates_far _ _ _ hij hK := far_two_mates hσ hmate hmm hσm hσσ hg hij hK

end far

end DomaticGirth
