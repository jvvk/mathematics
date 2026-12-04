import LeanProofs.SymplecticBPD.Reduced

/-!
# The Gao–Huang column move as a tile rewrite

`PROOF_P1.md`, Lemma A, describes the move at a blank `(x, y)` with stop row `x1` tile by tile (rows `x..x1`,
columns `y, y+1`):

* row `x`: `(x, y)` blank becomes `r`; `(x, y+1)`: `|` becomes `j`, `r` becomes `-`;
* `x < z < x1`: the old column `y` moves to column `y+1`, and column `y` becomes a vertical pipe, crossing wherever
  the old tile had a left input;
* row `x1`: `(x1, y)`: `-` becomes `j`, `r` becomes `|`; `(x1, y+1)`: `j` becomes blank (case i), `+` becomes `r`
  (case ii, the final move).

`MoveSetup` records the configuration the move needs. This file proves that the result is again a BPD.
-/

namespace SymplecticBPD

/-- The column move at `(x, y)` with stop row `x1`. -/
def colMove (g : Grid) (x y x1 : ℕ) : Grid := fun i k =>
  if i = x then
    if k = y then .r
    else if k = y + 1 then (match g x (y + 1) with | .vert => .j | .r => .horiz | t => t)
    else g i k
  else if x < i ∧ i < x1 then
    if k = y then (if (g i y).lft then .cross else .vert)
    else if k = y + 1 then g i y
    else g i k
  else if i = x1 then
    if k = y then (match g x1 y with | .horiz => .j | .r => .vert | t => t)
    else if k = y + 1 then (match g x1 (y + 1) with | .j => .blank | .cross => .r | t => t)
    else g i k
  else g i k

/-- The configuration of a column move: a blank at `(x, y)`, the pipe `p` running down column `y+1` from row `x` to
row `x1`, and at row `x1` either `p`'s `j` (case i) or the cross of pipes `y` and `y+1` (case ii). -/
structure MoveSetup (n : ℕ) (g : Grid) (x y x1 : ℕ) : Prop where
  hx : 1 ≤ x
  hxx1 : x < x1
  hx1n : x1 ≤ n
  hy : 1 ≤ y
  hyn : y < n
  blank : g x y = .blank
  top : g x (y + 1) = .vert ∨ g x (y + 1) = .r
  mid : ∀ z, x < z → z < x1 → g z (y + 1) = .vert ∨ g z (y + 1) = .cross
  bot : (g x1 (y + 1) = .j ∧ (g x1 y = .horiz ∨ g x1 y = .r)) ∨ (g x1 (y + 1) = .cross ∧ g x1 y = .r)

section
variable {g : Grid} {x y x1 : ℕ}

theorem colMove_x_y : colMove g x y x1 x y = .r := by simp [colMove]

theorem colMove_x_y1 : colMove g x y x1 x (y + 1) =
    (match g x (y + 1) with | .vert => .j | .r => .horiz | t => t) := by simp [colMove]

theorem colMove_mid_y {i : ℕ} (h1 : x < i) (h2 : i < x1) :
    colMove g x y x1 i y = if (g i y).lft then .cross else .vert := by
  simp [colMove, show i ≠ x by omega, h1, h2]

theorem colMove_mid_y1 {i : ℕ} (h1 : x < i) (h2 : i < x1) : colMove g x y x1 i (y + 1) = g i y := by
  simp [colMove, show i ≠ x by omega, h1, h2]

theorem colMove_x1_y (h : x < x1) : colMove g x y x1 x1 y =
    (match g x1 y with | .horiz => .j | .r => .vert | t => t) := by
  simp [colMove, show x1 ≠ x by omega]

theorem colMove_x1_y1 (h : x < x1) : colMove g x y x1 x1 (y + 1) =
    (match g x1 (y + 1) with | .j => .blank | .cross => .r | t => t) := by
  simp [colMove, show x1 ≠ x by omega]

theorem colMove_other_row {i k : ℕ} (hxx1 : x < x1) (h : i < x ∨ x1 < i) : colMove g x y x1 i k = g i k := by
  unfold colMove
  split_ifs <;> first | rfl | (exfalso; omega)

theorem colMove_other_col {i k : ℕ} (h1 : k ≠ y) (h2 : k ≠ y + 1) : colMove g x y x1 i k = g i k := by
  unfold colMove
  split_ifs <;> rfl

end

/-! ## Edge facts on the strip -/

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ}

/-- In the strip, column `y+1` holds `p`'s vertical, crossing exactly where column `y` has a right output. -/
theorem MoveSetup.mid_rgt (hs : MoveSetup n g x y x1) (hg : IsBPD n g) {i : ℕ} (h1 : x < i) (h2 : i < x1) :
    (g i y).rgt = (g i (y + 1)).lft :=
  hg.hmatch i y (by have := hs.hx; omega) (by have := hs.hx1n; omega) hs.hy hs.hyn

/-- Left edges of column `y` are unchanged. -/
theorem MoveSetup.L1 (hs : MoveSetup n g x y x1) {i : ℕ} (h1 : x ≤ i) (h2 : i ≤ x1) :
    (colMove g x y x1 i y).lft = (g i y).lft := by
  rcases Nat.lt_or_ge x i with hxi | hxi
  · rcases Nat.lt_or_ge i x1 with hix | hix
    · rw [colMove_mid_y hxi hix]; split_ifs with h <;> simp_all [Tile.lft]
    · obtain rfl : i = x1 := by omega
      rw [colMove_x1_y hs.hxx1]
      rcases hs.bot with ⟨-, hb | hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> rfl
  · obtain rfl : i = x := by omega
    rw [colMove_x_y, hs.blank]; rfl

/-- Right edges of column `y+1` are unchanged. -/
theorem MoveSetup.L3 (hs : MoveSetup n g x y x1) (hg : IsBPD n g) {i : ℕ} (h1 : x ≤ i) (h2 : i ≤ x1) :
    (colMove g x y x1 i (y + 1)).rgt = (g i (y + 1)).rgt := by
  rcases Nat.lt_or_ge x i with hxi | hxi
  · rcases Nat.lt_or_ge i x1 with hix | hix
    · rw [colMove_mid_y1 hxi hix, hs.mid_rgt hg hxi hix]
      rcases hs.mid i hxi hix with hm | hm <;> rw [hm] <;> rfl
    · obtain rfl : i = x1 := by omega
      rw [colMove_x1_y1 hs.hxx1]
      rcases hs.bot with ⟨hb, -⟩ | ⟨hb, -⟩ <;> rw [hb] <;> rfl
  · obtain rfl : i = x := by omega
    rw [colMove_x_y1]
    rcases hs.top with ht | ht <;> rw [ht] <;> rfl

/-- Inside the strip, the new tiles of columns `y` and `y+1` agree on their shared edge. -/
theorem MoveSetup.L2 (hs : MoveSetup n g x y x1) {i : ℕ} (h1 : x ≤ i) (h2 : i ≤ x1) :
    (colMove g x y x1 i y).rgt = (colMove g x y x1 i (y + 1)).lft := by
  rcases Nat.lt_or_ge x i with hxi | hxi
  · rcases Nat.lt_or_ge i x1 with hix | hix
    · rw [colMove_mid_y hxi hix, colMove_mid_y1 hxi hix]; split_ifs with h <;> simp_all [Tile.rgt]
    · obtain rfl : i = x1 := by omega
      rw [colMove_x1_y hs.hxx1, colMove_x1_y1 hs.hxx1]
      rcases hs.bot with ⟨hb1, hb | hb⟩ | ⟨hb1, hb⟩ <;> rw [hb, hb1] <;> rfl
  · obtain rfl : i = x := by omega
    rw [colMove_x_y, colMove_x_y1]
    rcases hs.top with ht | ht <;> rw [ht] <;> rfl

/-- Top edges of row `x` are unchanged. -/
theorem MoveSetup.V1 (hs : MoveSetup n g x y x1) {k : ℕ} (hk : k = y ∨ k = y + 1) :
    (colMove g x y x1 x k).top = (g x k).top := by
  rcases hk with rfl | rfl
  · rw [colMove_x_y, hs.blank]; rfl
  · rw [colMove_x_y1]; rcases hs.top with ht | ht <;> rw [ht] <;> rfl

/-- Bottom edges of row `x1` are unchanged. -/
theorem MoveSetup.V2 (hs : MoveSetup n g x y x1) {k : ℕ} (hk : k = y ∨ k = y + 1) :
    (colMove g x y x1 x1 k).bot = (g x1 k).bot := by
  rcases hk with rfl | rfl
  · rw [colMove_x1_y hs.hxx1]; rcases hs.bot with ⟨-, hb | hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> rfl
  · rw [colMove_x1_y1 hs.hxx1]; rcases hs.bot with ⟨hb, -⟩ | ⟨hb, -⟩ <;> rw [hb] <;> rfl

/-- Inside the strip, vertical edges of column `y` match. -/
theorem MoveSetup.V3y (hs : MoveSetup n g x y x1) {i : ℕ} (h1 : x ≤ i) (h2 : i < x1) :
    (colMove g x y x1 i y).bot = (colMove g x y x1 (i + 1) y).top := by
  · -- column y: the new vertical
    have hb : (colMove g x y x1 i y).bot = true := by
      rcases Nat.lt_or_ge x i with hxi | hxi
      · rw [colMove_mid_y hxi h2]; split_ifs <;> rfl
      · obtain rfl : i = x := by omega
        rw [colMove_x_y]; rfl
    have ht : (colMove g x y x1 (i + 1) y).top = true := by
      rcases Nat.lt_or_ge (i + 1) x1 with hix | hix
      · rw [colMove_mid_y (by omega) hix]; split_ifs <;> rfl
      · obtain rfl : x1 = i + 1 := by omega
        rw [colMove_x1_y hs.hxx1]; rcases hs.bot with ⟨-, hb | hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> rfl
    rw [hb, ht]

/-- Inside the strip, vertical edges of column `y+1` match. -/
theorem MoveSetup.V3y1 (hs : MoveSetup n g x y x1) (hg : IsBPD n g) {i : ℕ} (h1 : x ≤ i) (h2 : i < x1) :
    (colMove g x y x1 i (y + 1)).bot = (colMove g x y x1 (i + 1) (y + 1)).top := by
  have hx := hs.hx; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  · -- column y+1: the old column y, shifted
    have hlow : (colMove g x y x1 (i + 1) (y + 1)).top = (if i + 1 < x1 then (g (i + 1) y).top else false) := by
      rcases Nat.lt_or_ge (i + 1) x1 with hix | hix
      · rw [colMove_mid_y1 (by omega) hix]; simp only [hix, ↓reduceIte]
      · obtain rfl : x1 = i + 1 := by omega
        rw [colMove_x1_y1 hs.hxx1]; simp only [lt_irrefl, ↓reduceIte]
        rcases hs.bot with ⟨hb, -⟩ | ⟨hb, -⟩ <;> rw [hb] <;> rfl
    rw [hlow]
    rcases Nat.lt_or_ge x i with hxi | hxi
    · rw [colMove_mid_y1 hxi h2, hg.vmatch i y (by omega) (by omega) hy (by omega)]
      split_ifs with hix
      · rfl
      · obtain rfl : x1 = i + 1 := by omega
        rcases hs.bot with ⟨-, hb | hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> rfl
    · obtain rfl : i = x := by omega
      rw [colMove_x_y1]
      have hbot : (match g i (y + 1) with | .vert => Tile.j | .r => .horiz | t => t).bot = false := by
        rcases hs.top with ht | ht <;> rw [ht] <;> rfl
      rw [hbot]
      split_ifs with hix
      · rw [← hg.vmatch i y (by omega) (by omega) hy (by omega), hs.blank]; rfl
      · rfl

theorem MoveSetup.V3 (hs : MoveSetup n g x y x1) (hg : IsBPD n g) {i k : ℕ} (h1 : x ≤ i) (h2 : i < x1)
    (hk : k = y ∨ k = y + 1) :
    (colMove g x y x1 i k).bot = (colMove g x y x1 (i + 1) k).top := by
  rcases hk with hk | hk <;> rw [hk]
  · exact hs.V3y h1 h2
  · exact hs.V3y1 hg h1 h2

/-- The column move of a BPD is a BPD. -/
theorem MoveSetup.isBPD (hs : MoveSetup n g x y x1) (hg : IsBPD n g) : IsBPD n (colMove g x y x1) := by
  have hx := hs.hx; have hxx1 := hs.hxx1; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  constructor
  · -- horizontal edges
    intro i j hi hin hj hjn
    by_cases hrow : x ≤ i ∧ i ≤ x1
    · by_cases hj1 : j = y
      · subst hj1; exact hs.L2 hrow.1 hrow.2
      by_cases hj2 : j = y + 1
      · subst hj2
        rw [hs.L3 hg hrow.1 hrow.2, colMove_other_col (by omega) (by omega)]
        exact hg.hmatch i (y + 1) hi hin (by omega) hjn
      by_cases hj3 : j + 1 = y
      · rw [colMove_other_col (by omega) (by omega), hj3, hs.L1 hrow.1 hrow.2, ← hj3]
        exact hg.hmatch i j hi hin hj hjn
      rw [colMove_other_col hj1 hj2, colMove_other_col hj3 (by omega)]
      exact hg.hmatch i j hi hin hj hjn
    · rw [colMove_other_row hxx1 (by omega), colMove_other_row hxx1 (by omega)]
      exact hg.hmatch i j hi hin hj hjn
  · -- vertical edges
    intro i j hi hin hj hjn
    by_cases hcol : j = y ∨ j = y + 1
    · by_cases h1 : x ≤ i ∧ i < x1
      · exact hs.V3 hg h1.1 h1.2 hcol
      by_cases h2 : i + 1 = x
      · rw [colMove_other_row hxx1 (by omega), show i + 1 = x from h2, hs.V1 hcol, ← show i + 1 = x from h2]
        exact hg.vmatch i j hi hin hj hjn
      by_cases h3 : i = x1
      · subst h3; rw [hs.V2 hcol, colMove_other_row hxx1 (by omega)]
        exact hg.vmatch _ j hi hin hj hjn
      rw [colMove_other_row hxx1 (by omega), colMove_other_row hxx1 (by omega)]
      exact hg.vmatch i j hi hin hj hjn
    · push Not at hcol
      rw [colMove_other_col hcol.1 hcol.2, colMove_other_col hcol.1 hcol.2]
      exact hg.vmatch i j hi hin hj hjn
  · intro j hj hjn
    by_cases h : x = 1 ∧ (j = y ∨ j = y + 1)
    · obtain ⟨hx1, hcol⟩ := h; subst hx1; rw [hs.V1 hcol]; exact hg.top1 j hj hjn
    · rw [show colMove g x y x1 1 j = g 1 j by
        by_cases hc : j = y ∨ j = y + 1
        · exact colMove_other_row hxx1 (by omega)
        · push Not at hc; exact colMove_other_col hc.1 hc.2]
      exact hg.top1 j hj hjn
  · intro i hi hin
    by_cases h : y = 1 ∧ x ≤ i ∧ i ≤ x1
    · obtain ⟨hy1, hr⟩ := h; rw [← hy1, hs.L1 hr.1 hr.2, hy1]; exact hg.left1 i hi hin
    · rw [show colMove g x y x1 i 1 = g i 1 by
        by_cases hc : y = 1
        · exact colMove_other_row hxx1 (by omega)
        · exact colMove_other_col (Ne.symm hc) (by omega)]
      exact hg.left1 i hi hin
  · intro j hj hjn
    by_cases h : x1 = n ∧ (j = y ∨ j = y + 1)
    · obtain ⟨h1, hcol⟩ := h; rw [← h1, hs.V2 hcol, h1]; exact hg.botn j hj hjn
    · rw [show colMove g x y x1 n j = g n j by
        by_cases hc : j = y ∨ j = y + 1
        · exact colMove_other_row hxx1 (by omega)
        · push Not at hc; exact colMove_other_col hc.1 hc.2]
      exact hg.botn j hj hjn
  · intro i hi hin
    by_cases h : y + 1 = n ∧ x ≤ i ∧ i ≤ x1
    · obtain ⟨h1, hr⟩ := h; rw [← h1, hs.L3 hg hr.1 hr.2, h1]; exact hg.rightn i hi hin
    · rw [show colMove g x y x1 i n = g i n by
        by_cases hc : y + 1 = n
        · exact colMove_other_row hxx1 (by omega)
        · exact colMove_other_col (by omega) (Ne.symm hc)]
      exact hg.rightn i hi hin

end

end SymplecticBPD
