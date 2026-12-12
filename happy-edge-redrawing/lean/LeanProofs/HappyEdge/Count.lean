import Mathlib

/-!
# Counting the steps of the new sequence

The last part of the proof of Theorem 1 of the happy-edge paper. A redrawing sequence is a list of drawings
`D 0, …, D L` (a drawing assigns an arc to each edge) in which consecutive drawings differ in exactly one edge.
The new drawings are `Q i e = e₀` and `Q i g = N g (D i g)` for `g ≠ e`, with each `N g` injective. Then a step
of `Q` is non-trivial exactly when the original step redraws an edge other than `e`, it changes exactly that
edge, and the number of non-trivial steps is `L - m`, where `m` counts the steps on `e`.
-/

namespace HappyEdge

variable {ι α : Type*} [DecidableEq ι]

/-- The new drawings: `e` is kept at `e₀`, every other edge is replaced by its compressed arc. -/
def newDrawing (D : ℕ → ι → α) (e : ι) (e₀ : α) (N : ι → α → α) (i : ℕ) (g : ι) : α :=
  if g = e then e₀ else N g (D i g)

variable {D : ℕ → ι → α} {e : ι} {e₀ : α} {N : ι → α → α} {L : ℕ}

/-- A step on `e` becomes a repetition. -/
theorem newDrawing_step_e (hstep : ∀ i < L, ∃! g, D i g ≠ D (i + 1) g) {i : ℕ} (hi : i < L)
    (he : D i e ≠ D (i + 1) e) : newDrawing D e e₀ N i = newDrawing D e e₀ N (i + 1) := by
  funext g
  unfold newDrawing
  split_ifs with hg
  · rfl
  · obtain ⟨g₀, -, huniq⟩ := hstep i hi
    have h1 := huniq e he
    by_contra hne
    have h2 := huniq g (fun hD => hne (by rw [hD]))
    exact hg (h2.trans h1.symm)

/-- A step on `g ≠ e` changes the new drawing in the arc of `g` and in no other arc. -/
theorem newDrawing_step_other (hN : ∀ g, Function.Injective (N g))
    (hstep : ∀ i < L, ∃! g, D i g ≠ D (i + 1) g) {i : ℕ} (hi : i < L) {g : ι} (hg : g ≠ e)
    (hmove : D i g ≠ D (i + 1) g) :
    newDrawing D e e₀ N i g ≠ newDrawing D e e₀ N (i + 1) g ∧
      ∀ h, h ≠ g → newDrawing D e e₀ N i h = newDrawing D e e₀ N (i + 1) h := by
  obtain ⟨g₀, -, huniq⟩ := hstep i hi
  have hg₀ := huniq g hmove
  refine ⟨?_, fun h hh => ?_⟩
  · simp only [newDrawing, hg, if_false]
    exact fun hEq => hmove (hN g hEq)
  · unfold newDrawing
    split_ifs with he'
    · rfl
    · have : D i h = D (i + 1) h := by
        by_contra hne; exact hh ((huniq h hne).trans hg₀.symm)
      rw [this]

open Classical in
/-- The step count: the new sequence has exactly `L - m` non-trivial steps, where `m` is the number of steps
that redraw `e`. -/
theorem card_newDrawing_steps (hN : ∀ g, Function.Injective (N g))
    (hstep : ∀ i < L, ∃! g, D i g ≠ D (i + 1) g) :
    ((Finset.range L).filter
        (fun i => newDrawing D e e₀ N i ≠ newDrawing D e e₀ N (i + 1))).card =
      L - ((Finset.range L).filter (fun i => D i e ≠ D (i + 1) e)).card := by
  classical
  have hcongr : (Finset.range L).filter
        (fun i => newDrawing D e e₀ N i ≠ newDrawing D e e₀ N (i + 1)) =
      (Finset.range L).filter (fun i => ¬ (D i e ≠ D (i + 1) e)) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : i < L := Finset.mem_range.1 hi
    constructor
    · intro hQ he
      exact hQ (newDrawing_step_e hstep hi' he)
    · intro he hQ
      obtain ⟨g, hg, -⟩ := hstep i hi'
      have hge : g ≠ e := by
        rintro rfl; exact he hg
      exact (newDrawing_step_other hN hstep hi' hge hg).1 (congrFun hQ g)
  rw [hcongr]
  have := Finset.card_filter_add_card_filter_not (s := Finset.range L)
    (p := fun i => D i e ≠ D (i + 1) e)
  rw [Finset.card_range] at this
  omega

end HappyEdge
