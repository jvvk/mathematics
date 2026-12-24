-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
import Mathlib

/-!
# Layer 0 — definitions for a machine-checked lower bound on the SAW connective constant

Everything downstream depends on this file, so it is deliberately small and stable.
See `ARCHITECTURE.md` for the layer plan.
-/

namespace SawBound

/-- A lattice step. -/
inductive Step | E | W | N | S
  deriving DecidableEq, Repr

instance : Fintype Step := ⟨{Step.E, Step.W, Step.N, Step.S}, by intro x; cases x <;> decide⟩

def Step.delta : Step → ℤ × ℤ
  | .E => (1, 0)
  | .W => (-1, 0)
  | .N => (0, 1)
  | .S => (0, -1)

/-- Vertices visited, origin first; `(path w).length = w.length + 1`. -/
def path (w : List Step) : List (ℤ × ℤ) :=
  w.scanl (fun p s => (p.1 + s.delta.1, p.2 + s.delta.2)) (0, 0)

@[simp] theorem path_nil : path [] = [(0, 0)] := rfl

theorem path_length (w : List Step) : (path w).length = w.length + 1 := by
  simp [path]

/-- Self-avoiding: no vertex repeats. -/
def IsSAW (w : List Step) : Prop := (path w).Nodup

instance (w : List Step) : Decidable (IsSAW w) := by unfold IsSAW; infer_instance

/-- The x-coordinate of the endpoint. -/
def endX (w : List Step) : ℤ := ((path w).getLast (by simp [path])).1

/-- A bridge: nonempty, self-avoiding, and every vertex after the origin has
    `0 < x ≤ endX`.  (The origin has `x = 0`.) -/
def IsBridge (w : List Step) : Prop :=
  w ≠ [] ∧ IsSAW w ∧ ∀ p ∈ (path w).tail, 0 < p.1 ∧ p.1 ≤ endX w

instance (w : List Step) : Decidable (IsBridge w) := by unfold IsBridge; infer_instance

/-- An irreducible bridge: a bridge that does not split into two bridges.

    The split is indexed by a cut position `i` with `0 < i < w.length`, which keeps the
    quantifier finite and hence decidable.  `isIrredBridge_iff_no_decomp` in `Basic.lean`
    records that this is equivalent to the usual phrasing "not a concatenation of two
    nonempty bridges". -/
def IsIrredBridge (w : List Step) : Prop :=
  IsBridge w ∧ ∀ i : Fin w.length, 0 < i.val →
    ¬(IsBridge (w.take i.val) ∧ IsBridge (w.drop i.val))

instance (w : List Step) : Decidable (IsIrredBridge w) := by
  unfold IsIrredBridge; infer_instance

/-! ## Counting -/

/-- Walks of length `n`, as functions — a `Fintype`, which is what makes the counts finite. -/
abbrev Walk (n : ℕ) := Fin n → Step

def toList {n : ℕ} (f : Walk n) : List Step := List.ofFn f

/-- `c n` = number of `n`-step self-avoiding walks from the origin. -/
def c (n : ℕ) : ℕ := Fintype.card {f : Walk n // IsSAW (toList f)}

/-- `b n` = number of `n`-step bridges. -/
def b (n : ℕ) : ℕ := Fintype.card {f : Walk n // IsBridge (toList f)}

/-- `a n` = number of `n`-step irreducible bridges. -/
def a (n : ℕ) : ℕ := Fintype.card {f : Walk n // IsIrredBridge (toList f)}

/-- The connective constant, as the limsup of `c n ^ (1/n)`.

    By Fekete this equals the limit and the infimum (`Basic.lean`, obligation `mu_eq_lim`);
    the lower-bound argument only needs the limsup form, which is what Cauchy–Hadamard
    gives for the radius of convergence of `∑ c n xⁿ`. -/
noncomputable def mu : ℝ :=
  Filter.limsup (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop

end SawBound
