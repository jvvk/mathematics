import Mathlib

/-!
# `t`-tone colourings: definitions and basic facts

The three definitions have the same bodies as `SimpleGraph.IsTToneColoring`,
`SimpleGraph.IsTToneColorable` and `SimpleGraph.tToneChromaticNumber` in PaperLib
(google-deepmind/formal-papers, Apache-2.0).
-/

open Finset SimpleGraph

namespace TTone

variable {V W : Type*}

/-- Every vertex gets a `t`-set of colours, and two distinct vertices at distance `d` share fewer
than `d` colours. -/
def IsTToneColoring {C : Type*} [DecidableEq C] (G : SimpleGraph V) (t : ℕ) (f : V → Finset C) :
    Prop :=
  (∀ v, (f v).card = t) ∧ ∀ ⦃u v⦄, u ≠ v → ((f u ∩ f v).card : ℕ∞) < G.edist u v

/-- `G` has a `t`-tone colouring with colours in `Fin k`. -/
def IsTToneColorable (G : SimpleGraph V) (t k : ℕ) : Prop :=
  ∃ f : V → Finset (Fin k), IsTToneColoring G t f

/-- The `t`-tone chromatic number. -/
noncomputable def tToneChromaticNumber (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k | IsTToneColorable G t k}

lemma IsTToneColoring.colorable {C : Type*} [Fintype C] [DecidableEq C] {G : SimpleGraph V}
    {t : ℕ} {f : V → Finset C} (hf : IsTToneColoring G t f) :
    IsTToneColorable G t (Fintype.card C) := by
  refine ⟨fun v ↦ (f v).map (Fintype.equivFin C).toEmbedding, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [card_map, hf.1]
  · rw [← map_inter, card_map]; exact hf.2 huv

lemma IsTToneColorable.of_hom {H : SimpleGraph W} {G : SimpleGraph V} {t k : ℕ} (φ : H →g G)
    (hφ : Function.Injective φ) (h : IsTToneColorable G t k) : IsTToneColorable H t k := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun w ↦ f (φ w), fun w ↦ h1 _, fun u v huv ↦
    lt_of_lt_of_le (h2 (hφ.ne huv)) (φ.edist_le _ _)⟩

/-- The chromatic number is `k` once `k` colours suffice and are needed. -/
lemma tToneChromaticNumber_eq {G : SimpleGraph V} {t k : ℕ} (h : IsTToneColorable G t k)
    (h' : ∀ l, IsTToneColorable G t l → k ≤ l) : tToneChromaticNumber G t = k :=
  le_antisymm (Nat.sInf_le h) (le_csInf ⟨k, h⟩ h')

end TTone
