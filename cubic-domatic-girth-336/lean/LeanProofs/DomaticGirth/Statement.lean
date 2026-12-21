/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic

/-!
# Cubic graphs of large girth have domatic number three: statements

The main theorem (`domatic_three_of_girth`): every finite cubic graph with a perfect matching and
girth at least `8850` has a vertex 3-colouring in which every closed neighbourhood sees all three
colours, i.e. its vertex set partitions into three dominating sets.

The proof (working text: `gtfoc1-gera/domatic3/PROOF_largegirth.md`) runs through a *cycle model*:
an orientation `σ` of the 2-factor `G - M` and the matching involution `mate`. This file states the
model, the colouring property, and the two halves of the proof:

* `CycleModel.exists_colouring`: the probabilistic construction (Lovász local lemma), in the model;
* `CycleModel.ofGraph`: a cubic graph with a perfect matching and large girth yields a model whose
  `Far` hypotheses hold.
-/

@[expose] public section

namespace DomaticGirth

/-- A colouring `φ` is *domatic* for a graph if every closed neighbourhood sees every colour. -/
def IsDomatic {V : Type*} (G : SimpleGraph V) (φ : V → ZMod 3) : Prop :=
  ∀ v (c : ZMod 3), φ v = c ∨ ∃ u, G.Adj v u ∧ φ u = c

/-- The cycle model of a cubic graph with a perfect matching: `σ` orients the 2-factor `G - M`
(so `v`'s 2-factor neighbours are `σ v` and `σ⁻¹ v`), and `mate` is the perfect matching. -/
structure CycleModel (V : Type*) where
  σ : Equiv.Perm V
  mate : V → V
  mate_mate : ∀ v, mate (mate v) = v

namespace CycleModel

variable {V : Type*} (P : CycleModel V)

/-- A colouring is domatic in the model if `v, σ v, σ⁻¹ v, mate v` together carry every colour. -/
def IsDomatic (φ : V → ZMod 3) : Prop :=
  ∀ v (c : ZMod 3), φ v = c ∨ φ (P.σ v) = c ∨ φ (P.σ.symm v) = c ∨ φ (P.mate v) = c

/-- The girth consequences used by the construction, for a length scale `K`:
`σ`-cycles are longer than `K`, no matching edge joins two vertices within `σ`-distance `K`, and
two matching edges never close a cycle of length below `K` with two `σ`-paths. -/
structure Far (K : ℕ) : Prop where
  cycle_long : ∀ v (j : ℤ), j ≠ 0 → |j| < K → (P.σ ^ j) v ≠ v
  mate_far : ∀ v (j : ℤ), |j| + 1 < K → (P.σ ^ j) v ≠ P.mate v
  two_mates_far : ∀ v (i j : ℤ), (i ≠ 0 ∨ j ≠ 0) → |i| + |j| + 2 < K →
    P.mate ((P.σ ^ i) v) ≠ (P.σ ^ j) (P.mate v)

end CycleModel

/-- The window length of the construction. -/
def w : ℕ := 650
/-- The minimum slot length: a window `w` plus `2300` offset choices. -/
def R : ℕ := 2950
/-- The maximum slot length: a cycle of length `L = k R + r` (`k ≥ 3`, `r < R`) is cut into
`k - 3` slots of length `R` and three that share the remainder `r`. -/
def Lmax : ℕ := R + (R + 1) / 3
/-- The girth scale: every cycle has at least three slots, and partners of a window lie in
far-apart slots once the girth reaches this. `K = 8850`. -/
def K : ℕ := 3 * R

end DomaticGirth
