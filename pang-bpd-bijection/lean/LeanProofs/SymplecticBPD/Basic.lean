import Mathlib.Tactic

/-!
# Bumpless pipe dreams: tiles, pipe labels, transposition

Foundations for the formalisation of Pang's Conjecture 5.2.3 (the reduced case of Hamaker–Weigandt,
arXiv:2611.34697, Problem 7.2). Conventions follow `PROOF_P1.md`.

* A grid is a function `ℕ → ℕ → Tile`; only cells `(i, j)` with `1 ≤ i, j ≤ n` matter. Rows run top to bottom,
  columns left to right.
* Pipes enter at the bottom of every column and leave through the right edge of every row, moving up and right.
* `labV g i j` is the label (entry column) of the pipe on the bottom edge of cell `(i, j)`, and `labH g i j` the label
  of the pipe on the right edge of `(i, j)`. They are computed by propagating labels through the tiles.
* The *exit* labels (the row where the pipe leaves) are the entry labels of the transposed grid. So transposition
  needs no separate theory: `exitV g i j = labH g.T j i` and `exitH g i j = labV g.T j i` by definition.
* `consistency`: on every occupied edge, the pipe exiting row `exit e` is the pipe with label `lab e`.
-/

namespace SymplecticBPD

/-- The six tiles. `r`: in from below, out to the right. `j`: in from the left, out at the top. -/
inductive Tile
  | blank | vert | horiz | cross | r | j
  deriving DecidableEq, Repr

namespace Tile

/-- A pipe crosses the bottom edge. -/
def bot : Tile → Bool
  | vert | cross | r => true
  | _ => false

/-- A pipe crosses the left edge. -/
def lft : Tile → Bool
  | horiz | cross | j => true
  | _ => false

/-- A pipe crosses the top edge. -/
def top : Tile → Bool
  | vert | cross | j => true
  | _ => false

/-- A pipe crosses the right edge. -/
def rgt : Tile → Bool
  | horiz | cross | r => true
  | _ => false

/-- Reflection in the main diagonal: `|` and `-` swap, the other tiles are fixed. -/
def transpose : Tile → Tile
  | vert => horiz
  | horiz => vert
  | t => t

@[simp] theorem transpose_transpose (t : Tile) : t.transpose.transpose = t := by cases t <;> rfl
@[simp] theorem bot_transpose (t : Tile) : t.transpose.bot = t.rgt := by cases t <;> rfl
@[simp] theorem rgt_transpose (t : Tile) : t.transpose.rgt = t.bot := by cases t <;> rfl
@[simp] theorem top_transpose (t : Tile) : t.transpose.top = t.lft := by cases t <;> rfl
@[simp] theorem lft_transpose (t : Tile) : t.transpose.lft = t.top := by cases t <;> rfl

end Tile

/-- A grid of tiles, 1-indexed by (row, column). -/
abbrev Grid := ℕ → ℕ → Tile

/-- The transposed grid. -/
def Grid.T (g : Grid) : Grid := fun i j => (g j i).transpose

@[simp] theorem Grid.T_apply (g : Grid) (i j : ℕ) : g.T i j = (g j i).transpose := rfl
@[simp] theorem Grid.T_T (g : Grid) : g.T.T = g := by funext i j; simp

/-- An `n × n` bumpless pipe dream: adjacent tiles agree on their shared edge, nothing crosses the top or left
boundary, a pipe enters at the bottom of every column and one leaves at the right of every row. -/
structure IsBPD (n : ℕ) (g : Grid) : Prop where
  hmatch : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j < n → (g i j).rgt = (g i (j + 1)).lft
  vmatch : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n → (g i j).bot = (g (i + 1) j).top
  top1 : ∀ j, 1 ≤ j → j ≤ n → (g 1 j).top = false
  left1 : ∀ i, 1 ≤ i → i ≤ n → (g i 1).lft = false
  botn : ∀ j, 1 ≤ j → j ≤ n → (g n j).bot = true
  rightn : ∀ i, 1 ≤ i → i ≤ n → (g i n).rgt = true

theorem IsBPD.transpose {n : ℕ} {g : Grid} (h : IsBPD n g) : IsBPD n g.T where
  hmatch i j hi hin hj hjn := by simpa using h.vmatch j i hj hjn hi hin
  vmatch i j hi hin hj hjn := by simpa using h.hmatch j i hj hjn hi hin
  top1 j hj hjn := by simpa using h.left1 j hj hjn
  left1 i hi hin := by simpa using h.top1 i hi hin
  botn j hj hjn := by simpa using h.rightn j hj hjn
  rightn i hi hin := by simpa using h.botn i hi hin

/-! ## Entry labels by forward propagation -/

mutual
/-- Entry column of the pipe on the bottom edge of cell `(i, j)` (`0` if there is none). The bottom edge of row
`n` in column `j` carries pipe `j`; otherwise it is the top edge of cell `(i+1, j)`. -/
def labV (n : ℕ) (g : Grid) (i j : ℕ) : ℕ :=
  if n ≤ i then j else
  match g (i + 1) j with
  | .vert | .cross => labV n g (i + 1) j
  | .j => labH n g (i + 1) (j - 1)
  | _ => 0
termination_by (n - i, j, 0)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)

/-- Entry column of the pipe on the right edge of cell `(i, j)` (`0` if there is none, and `0` for `j = 0`, the
left boundary). -/
def labH (n : ℕ) (g : Grid) (i j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | j' + 1 =>
    match g i (j' + 1) with
    | .horiz | .cross => labH n g i j'
    | .r => labV n g i (j' + 1)
    | _ => 0
termination_by (n - i, j, 1)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
end

/-- Exit row of the pipe on the bottom edge of `(i, j)`: the entry label in the transposed grid. -/
def exitV (n : ℕ) (g : Grid) (i j : ℕ) : ℕ := labH n g.T j i

/-- Exit row of the pipe on the right edge of `(i, j)`. -/
def exitH (n : ℕ) (g : Grid) (i j : ℕ) : ℕ := labV n g.T j i

/-- `w i` is the pipe leaving row `i`, so the permutation of the BPD is `w⁻¹` (pipe `c` exits in row `π c`). -/
def w (n : ℕ) (g : Grid) (i : ℕ) : ℕ := labH n g i n

/-- `π c` is the row where pipe `c` exits. -/
def π (n : ℕ) (g : Grid) (c : ℕ) : ℕ := exitV n g n c

/-! ### Unfolding lemmas -/

theorem labV_of_le {n : ℕ} (g : Grid) {i : ℕ} (j : ℕ) (h : n ≤ i) : labV n g i j = j := by
  rw [labV]; simp [h]

theorem labV_of_lt {n : ℕ} (g : Grid) {i : ℕ} (j : ℕ) (h : i < n) :
    labV n g i j = match g (i + 1) j with
      | .vert | .cross => labV n g (i + 1) j
      | .j => labH n g (i + 1) (j - 1)
      | _ => 0 := by
  rw [labV]; simp [show ¬ n ≤ i by omega]

theorem labH_zero (n : ℕ) (g : Grid) (i : ℕ) : labH n g i 0 = 0 := by rw [labH]

theorem labH_succ (n : ℕ) (g : Grid) (i j : ℕ) :
    labH n g i (j + 1) = match g i (j + 1) with
      | .horiz | .cross => labH n g i j
      | .r => labV n g i (j + 1)
      | _ => 0 := by
  rw [labH]

/-- Through a cell: the label on its top edge. -/
theorem labV_pred_vert {n : ℕ} (g : Grid) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (ht : g i j = .vert ∨ g i j = .cross) : labV n g (i - 1) j = labV n g i j := by
  rw [labV_of_lt g j (by omega), show i - 1 + 1 = i by omega]
  rcases ht with ht | ht <;> rw [ht]

theorem labV_pred_j {n : ℕ} (g : Grid) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (ht : g i j = .j) :
    labV n g (i - 1) j = labH n g i (j - 1) := by
  rw [labV_of_lt g j (by omega), show i - 1 + 1 = i by omega, ht]

theorem labH_horiz {n : ℕ} (g : Grid) {i j : ℕ} (hj : 1 ≤ j)
    (ht : g i j = .horiz ∨ g i j = .cross) : labH n g i j = labH n g i (j - 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [labH_succ]; rcases ht with ht | ht <;> simp [ht]

theorem labH_r {n : ℕ} (g : Grid) {i j : ℕ} (hj : 1 ≤ j) (ht : g i j = .r) :
    labH n g i j = labV n g i j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [labH_succ, ht]

/-! ## Consistency: the exit label names the row where the labelled pipe leaves -/

/-- On every occupied edge, the pipe leaving row `exit e` carries the label of `e`. -/
theorem consistency {n : ℕ} {g : Grid} (hg : IsBPD n g) :
    ∀ i, 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j ≤ n →
      ((g i j).rgt = true → w n g (exitH n g i j) = labH n g i j) ∧
      ((g i j).bot = true → w n g (exitV n g i j) = labV n g i j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IHi =>
  intro hi hin
  -- First the right edges, by downward induction on the column.
  have hH : ∀ k, ∀ j, j = n - k → 1 ≤ j → (g i j).rgt = true →
      w n g (exitH n g i j) = labH n g i j := by
    intro k
    induction k with
    | zero =>
      intro j hj _ _
      have : j = n := by omega
      subst this
      simp [exitH, w, labV_of_le]
    | succ k IHk =>
      intro j hj hj1 hr
      have hjn : j < n := by omega
      have hl : (g i (j + 1)).lft = true := by rw [← hg.hmatch i j hi hin hj1 hjn]; exact hr
      have hex : exitH n g i j = labV n g.T j i := rfl
      rw [hex, labV_of_lt _ _ hjn]
      simp only [Grid.T_apply]
      rcases hgt : g i (j + 1) with _ | _ | _ | _ | _ | _ <;> rw [hgt] at hl <;>
        simp [Tile.lft] at hl <;> simp only [Tile.transpose]
      · -- horiz
        have := IHk (j + 1) (by omega) (by omega) (by rw [hgt]; rfl)
        rw [labH_horiz g (by omega) (Or.inl hgt)] at this
        simpa [exitH] using this
      · -- cross
        have := IHk (j + 1) (by omega) (by omega) (by rw [hgt]; rfl)
        rw [labH_horiz g (by omega) (Or.inr hgt)] at this
        simpa [exitH] using this
      · -- j tile: continue upward from cell (i, j+1)
        have hi2 : 2 ≤ i := by
          by_contra h
          have : i = 1 := by omega
          subst this
          have := hg.top1 (j + 1) (by omega) (by omega)
          rw [hgt] at this; exact absurd this (by decide)
        have hb : (g (i - 1) (j + 1)).bot = true := by
          rw [hg.vmatch (i - 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
            show i - 1 + 1 = i by omega, hgt]; rfl
        have := (IHi (i - 1) (by omega) (by omega) (by omega) (j + 1) (by omega) (by omega)).2 hb
        rw [labV_pred_j g hi hin hgt] at this
        simpa [exitV, Nat.sub_add_cancel hj1] using this
  refine fun j hj hjn => ⟨fun hr => hH (n - j) j (by omega) hj hr, fun hb => ?_⟩
  -- Bottom edges.
  rcases hgt : g i j with _ | _ | _ | _ | _ | _ <;> rw [hgt] at hb <;> simp [Tile.bot] at hb
  · -- vert
    have hi2 : 2 ≤ i := by
      by_contra h
      have : i = 1 := by omega
      subst this
      have := hg.top1 j hj hjn
      rw [hgt] at this; exact absurd this (by decide)
    have hb' : (g (i - 1) j).bot = true := by
      rw [hg.vmatch (i - 1) j (by omega) (by omega) hj hjn, show i - 1 + 1 = i by omega, hgt]; rfl
    have := (IHi (i - 1) (by omega) (by omega) (by omega) j hj hjn).2 hb'
    rw [labV_pred_vert g hi hin (Or.inl hgt)] at this
    have hex : exitV n g i j = exitV n g (i - 1) j := by
      unfold exitV
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [labH_succ]; simp [hgt, Tile.transpose]
    rw [hex]; exact this
  · -- cross
    have hi2 : 2 ≤ i := by
      by_contra h
      have : i = 1 := by omega
      subst this
      have := hg.top1 j hj hjn
      rw [hgt] at this; exact absurd this (by decide)
    have hb' : (g (i - 1) j).bot = true := by
      rw [hg.vmatch (i - 1) j (by omega) (by omega) hj hjn, show i - 1 + 1 = i by omega, hgt]; rfl
    have := (IHi (i - 1) (by omega) (by omega) (by omega) j hj hjn).2 hb'
    rw [labV_pred_vert g hi hin (Or.inr hgt)] at this
    have hex : exitV n g i j = exitV n g (i - 1) j := by
      unfold exitV
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [labH_succ]; simp [hgt, Tile.transpose]
    rw [hex]; exact this
  · -- r: the pipe turns right
    have := hH (n - j) j (by omega) hj (by rw [hgt]; rfl)
    rw [labH_r g hj hgt] at this
    have hex : exitV n g i j = exitH n g i j := by
      unfold exitV exitH
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [labH_succ]; simp [hgt, Tile.transpose]
    rw [hex]; exact this

end SymplecticBPD
