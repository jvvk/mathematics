import Mathlib

/-!
# Finite facts about sign vectors of length four

`val d v` pairs a coefficient vector `d ∈ {0, ±1}⁴` with a sign vector `v`.
-/

namespace TwoValued

/-- The sign attached to a Boolean. -/
def sg (x : Bool) : ℤ := if x then 1 else -1

/-- The pairing. -/
def val (d : Fin 4 → SignType) (v : Fin 4 → Bool) : ℤ :=
  (d 0 : ℤ) * sg (v 0) + (d 1 : ℤ) * sg (v 1) + (d 2 : ℤ) * sg (v 2) + (d 3 : ℤ) * sg (v 3)

/-- One nonzero coefficient. -/
def One (d : Fin 4 → SignType) : Prop := ∃ k, d k ≠ 0 ∧ ∀ i, i ≠ k → d i = 0
/-- Exactly one zero coefficient. -/
def Three (d : Fin 4 → SignType) : Prop := ∃ l, d l = 0 ∧ ∀ i, i ≠ l → d i ≠ 0

instance : DecidablePred One := fun _ ↦ inferInstanceAs (Decidable (∃ _, _))
instance : DecidablePred Three := fun _ ↦ inferInstanceAs (Decidable (∃ _, _))

/-- A value `±1` forces an odd number of nonzero coefficients. -/
theorem one_or_three (d : Fin 4 → SignType) (v : Fin 4 → Bool) (h : val d v = 1 ∨ val d v = -1) :
    One d ∨ Three d := by
  have key : ∀ x0 x1 x2 x3 : SignType, ∀ v0 v1 v2 v3 : Bool,
      (val ![x0, x1, x2, x3] ![v0, v1, v2, v3] = 1 ∨ val ![x0, x1, x2, x3] ![v0, v1, v2, v3] = -1) →
        One ![x0, x1, x2, x3] ∨ Three ![x0, x1, x2, x3] := by decide +kernel
  have hd : d = ![d 0, d 1, d 2, d 3] := by funext i; fin_cases i <;> rfl
  have hv : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [hd, hv] at h; rw [hd]
  exact key _ _ _ _ _ _ _ _ h

/-- Two different relations of length four leave at most ten sign vectors. -/
theorem card_two_three (d e : Fin 4 → SignType) (hd : Three d) (he : Three e) (h1 : e ≠ d) (h2 : e ≠ -d) :
    (Finset.univ.filter fun v : Fin 4 → Bool ↦
      (val d v = 1 ∨ val d v = -1) ∧ (val e v = 1 ∨ val e v = -1)).card ≤ 10 := by
  revert d e
  decide +kernel

theorem card_one : (Finset.univ.filter fun d : Fin 4 → SignType ↦ One d).card = 8 := by decide +kernel

end TwoValued
