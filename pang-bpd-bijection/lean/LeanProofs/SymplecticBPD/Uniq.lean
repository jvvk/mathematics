import LeanProofs.SymplecticBPD.Basic

/-!
# Labels are the unique solution of the local tile equations

`LabelSol n g LV LH` says that `LV` (bottom edges) and `LH` (right edges) satisfy the boundary conditions and, at every
cell, the output labels are the tile's function of its input labels. `labV`, `labH` satisfy this (`lab_sol`), and any
solution agrees with them (`sol_unique`). To compute the labels of a modified grid it then suffices to exhibit a
solution.
-/

namespace SymplecticBPD

/-- Label on the top edge, from the tile and its bottom and left input labels. -/
def topOut (t : Tile) (b l : ℕ) : ℕ :=
  match t with
  | .vert | .cross => b
  | .j => l
  | _ => 0

/-- Label on the right edge, from the tile and its bottom and left input labels. -/
def rgtOut (t : Tile) (b l : ℕ) : ℕ :=
  match t with
  | .horiz | .cross => l
  | .r => b
  | _ => 0

/-- `LV`, `LH` solve the label equations of `g` on the `n × n` box. -/
structure LabelSol (n : ℕ) (g : Grid) (LV LH : ℕ → ℕ → ℕ) : Prop where
  bot : ∀ j, j ≤ n → LV n j = j
  left : ∀ i, i ≤ n → LH i 0 = 0
  top : ∀ i j, 1 ≤ i → i ≤ n → j ≤ n → LV (i - 1) j = topOut (g i j) (LV i j) (LH i (j - 1))
  rgt : ∀ i j, i ≤ n → 1 ≤ j → j ≤ n → LH i j = rgtOut (g i j) (LV i j) (LH i (j - 1))

theorem lab_sol (n : ℕ) (g : Grid) : LabelSol n g (labV n g) (labH n g) where
  bot j _ := labV_of_le g j le_rfl
  left i _ := labH_zero n g i
  top i j hi hin _ := by
    rw [labV_of_lt g j (by omega), show i - 1 + 1 = i by omega]
    rcases g i j <;> rfl
  rgt i j _ hj _ := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [labH_succ, Nat.add_sub_cancel]
    rcases g i (j' + 1) <;> rfl

/-- Any solution of the label equations equals the labels on the box. -/
theorem sol_unique {n : ℕ} {g : Grid} {LV LH : ℕ → ℕ → ℕ} (h : LabelSol n g LV LH) :
    ∀ k i, i = n - k → i ≤ n → ∀ j, j ≤ n → LV i j = labV n g i j ∧ LH i j = labH n g i j := by
  have hL := lab_sol n g
  have hrow : ∀ i, i ≤ n → (∀ j, j ≤ n → LV i j = labV n g i j) → ∀ j, j ≤ n → LH i j = labH n g i j := by
    intro i hi hv j
    induction j with
    | zero => intro; rw [h.left i hi, hL.left i hi]
    | succ j ih =>
      intro hj
      rw [h.rgt i (j + 1) hi (by omega) hj, hL.rgt i (j + 1) hi (by omega) hj, Nat.add_sub_cancel, ih (by omega),
        hv _ hj]
  intro k
  induction k with
  | zero =>
    intro i hi _
    have : i = n := by omega
    subst this
    have hv : ∀ j, j ≤ i → LV i j = labV i g i j := fun j hj => by rw [h.bot j hj, hL.bot j hj]
    exact fun j hj => ⟨hv j hj, hrow i le_rfl hv j hj⟩
  | succ k ih =>
    intro i hi hin
    by_cases hk : n ≤ k
    · exact ih i (by omega) hin
    have IH := ih (i + 1) (by omega) (by omega)
    have hv : ∀ j, j ≤ n → LV i j = labV n g i j := by
      intro j hj
      have h1 := h.top (i + 1) j (by omega) (by omega) hj
      have h2 := hL.top (i + 1) j (by omega) (by omega) hj
      rw [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2, (IH j hj).1, (IH (j - 1) (by omega)).2]
    exact fun j hj => ⟨hv j hj, hrow i hin hv j hj⟩

theorem sol_unique' {n : ℕ} {g : Grid} {LV LH : ℕ → ℕ → ℕ} (h : LabelSol n g LV LH) {i j : ℕ} (hin : i ≤ n)
    (hjn : j ≤ n) : LV i j = labV n g i j ∧ LH i j = labH n g i j :=
  sol_unique h (n - i) i (by omega) hin j hjn

/-- Column `0` carries no pipe. -/
theorem labV_col0 (n : ℕ) (g : Grid) : ∀ k i, n - i = k → labV n g i 0 = 0 := by
  intro k
  induction k with
  | zero => intro i hi; exact labV_of_le g 0 (by omega)
  | succ k ih =>
    intro i hi
    by_cases hn : n ≤ i
    · exact labV_of_le g 0 hn
    have h1 : labV n g (i + 1) 0 = 0 := ih (i + 1) (by omega)
    rw [labV_of_lt g 0 (by omega)]
    rcases g (i + 1) 0 <;> simp [h1, labH_zero]

theorem labV_col0' (n : ℕ) (g : Grid) (i : ℕ) : labV n g i 0 = 0 := by
  by_cases hn : n ≤ i
  · exact labV_of_le g 0 hn
  exact labV_col0 n g (n - i) i rfl

end SymplecticBPD
