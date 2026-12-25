import LeanProofs.Arrow32.Core

/-!
# Arrow pattern (32; 1→3): the list-level statement

A permutation is a list of distinct naturals (only relative order matters); `Contains π` is `Cont` of its
position function. Blocks start at the left-to-right maxima, and `θ⁻¹` reads each block `M b₁ … b_t` as the
cycle `M → b₁ → … → b_t → M` (Berman-Tenner; Zhou-Yu, arXiv 2609.29392, Section 1). `π` contains
`(32; 1→3)` iff there are values `x₁ < x₂ < x₃` with `x₃` left of `x₂` and `θ⁻¹(π)(x₁) = x₃`.
-/

namespace Arrow32

/-- Position function of a list. -/
def gd (π : List ℕ) : ℕ → ℕ := fun i => π.getD i 0

/-- `π` contains `(32; 1→3)`. -/
def Contains (π : List ℕ) : Prop := Cont (gd π) π.length

instance (π : List ℕ) : Decidable (Contains π) := by unfold Contains Cont; infer_instance

/-- The avoiders among the permutations of `{0, …, n-1}`. -/
def avoiders (n : ℕ) : List (List ℕ) := (List.range n).permutations.filter fun π => ¬ Contains π

/-- The paper's example: `π = 4167253` gives `θ⁻¹(π) = (41)(6)(7253)`. -/
example : ([0, 1, 2, 3, 4, 5, 6].map (fun i => gd [4, 1, 6, 7, 2, 5, 3]
    (hat (gd [4, 1, 6, 7, 2, 5, 3]) 7 i))) = [1, 4, 6, 2, 5, 3, 7] := by decide

/-- Sanity: `321` contains the pattern (`θ⁻¹ = (321)`, `θ⁻¹(1) = 3`, `3` before `2`); `312` and `231`
avoid it. Values shifted down by one. -/
example : Contains [2, 1, 0] ∧ ¬ Contains [2, 0, 1] ∧ ¬ Contains [1, 2, 0] := by decide

end Arrow32
