import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Saari's conjecture when all bodies but one stay on a moving line: statement

The definitions `inertia`, `newton` and `Solution` are those of the module `Statement` of
tomato414941/truth-mines, PR 740 (MIT licence), so the two results can be compared directly.
-/

open Finset

namespace Saari

/-- Polar inertia about zero. -/
noncomputable def inertia {B : Type*} [Fintype B] (m : B → ℝ) (p : B → ℂ) : ℝ :=
  ∑ b, m b * ‖p b‖ ^ 2

/-- Newton's law in units where the gravitational constant is one. -/
def newton {B : Type*} [Fintype B] [DecidableEq B] (m : B → ℝ) (p a : B → ℂ) : Prop :=
  ∀ i, a i = ∑ j ∈ univ.erase i, (m j : ℂ) * (p j - p i) / (↑‖p j - p i‖ : ℂ) ^ 3

/-- A collision-free solution with centre of mass at zero, on an open interval. -/
structure Solution {B : Type*} [Fintype B] [DecidableEq B]
    (m : B → ℝ) (s : Set ℝ) (q v a : ℝ → B → ℂ) : Prop where
  positive : ∀ i, 0 < m i
  domain : IsOpen s
  interval : Convex ℝ s
  position : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => q r i) (v t i) t
  velocity : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => v r i) (a t i) t
  centered : ∀ t ∈ s, ∑ i, (m i : ℂ) * q t i = 0
  regular : ∀ t ∈ s, Function.Injective (q t)
  equation : ∀ t ∈ s, newton m (q t) (a t)

/-- The target. At least five bodies, any positive masses, constant inertia. All bodies except `o`
are on one line at every time (the line may move and turn), and at some time `o` is on it too.
Then the motion is a uniform rotation. -/
def AllButOneOnALine.{u} : Prop :=
  ∀ {B : Type u} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ} (o : B),
    5 ≤ Fintype.card B → Solution m s q v a →
    (∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r)) →
    (∀ t ∈ s, Collinear ℝ (q t '' {i | i ≠ o})) →
    (∃ t ∈ s, Collinear ℝ (Set.range (q t))) →
    ∃ ω : ℝ, ∀ t ∈ s, ∀ r ∈ s, ∀ i,
      q t i = Complex.exp ((ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))) * q r i

end Saari
