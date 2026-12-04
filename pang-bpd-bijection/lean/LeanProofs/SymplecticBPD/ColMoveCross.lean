import LeanProofs.SymplecticBPD.ColMove

/-!
# The column move and the number of crosses

`MoveSetup.totalCross_colMove`: the move keeps the number of cross tiles in case (i) and removes one in case (ii).
In the strip, the cross count changes by `Σ ([left input] - [right output])` over the old column `y` strictly between
rows `x` and `x1`; by flow conservation in each tile this equals `Σ ([top] - [bottom])`, which telescopes to
`[bottom of (x, y)] - [top of (x1, y)] = 0`.
-/

namespace SymplecticBPD

open Finset

/-- `1` for `true`, `0` for `false`, in `ℤ`. -/
def bz (b : Bool) : ℤ := if b then 1 else 0

/-- Flow conservation in one tile. -/
theorem Tile.flow (t : Tile) : bz t.lft - bz t.rgt = bz t.top - bz t.bot := by cases t <;> rfl

/-- Indicator of a cross tile. -/
def isX (t : Tile) : ℤ := if t = .cross then 1 else 0

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ}

theorem totalCross_int (n : ℕ) (g : Grid) :
    (totalCross n g : ℤ) = ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, isX (g i k) := by
  unfold totalCross isX; push_cast; rfl

/-- Telescoping down the old column `y`. -/
theorem MoveSetup.telescope (hs : MoveSetup n g x y x1) (hg : IsBPD n g) :
    ∀ m, x < m → m ≤ x1 →
      ∑ z ∈ Ioo x m, (bz (g z y).top - bz (g z y).bot) = bz (g x y).bot - bz (g (m - 1) y).bot := by
  have hx := hs.hx; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hm hm1
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | h
    · -- m + 1 = x + 1
      have : m = x := by omega
      subst this
      have he : Ioo m (m + 1) = ∅ := by
        ext z; simp only [mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [he, sum_empty, Nat.add_sub_cancel, sub_self]
    · have hxm : x < m := by omega
      rw [show Ioo x (m + 1) = insert m (Ioo x m) by ext z; simp; omega, sum_insert (by simp),
        ih hxm (by omega), Nat.add_sub_cancel]
      have hv := hg.vmatch (m - 1) y (by omega) (by omega) hy (by omega)
      rw [show m - 1 + 1 = m by omega] at hv
      rw [← hv]; ring

theorem MoveSetup.strip_sum (hs : MoveSetup n g x y x1) (hg : IsBPD n g) :
    ∑ z ∈ Ioo x x1, (bz (g z y).lft - bz (g z y).rgt) = 0 := by
  have hx := hs.hx; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn; have hxx1 := hs.hxx1
  simp_rw [Tile.flow]
  rw [hs.telescope hg x1 hs.hxx1 le_rfl, hs.blank]
  have hv := hg.vmatch (x1 - 1) y (by omega) (by omega) hy (by omega)
  rw [show x1 - 1 + 1 = x1 by omega] at hv
  rw [hv]
  rcases hs.bot with ⟨-, hb | hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> rfl

/-- Change of the cross indicator in the two strip columns, row by row. -/
theorem MoveSetup.rowDelta (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (i : ℕ) :
    isX (colMove g x y x1 i y) + isX (colMove g x y x1 i (y + 1)) - (isX (g i y) + isX (g i (y + 1))) =
      if x < i ∧ i < x1 then bz (g i y).lft - bz (g i y).rgt
      else if i = x1 then -(if g x1 (y + 1) = .cross then 1 else 0) else 0 := by
  have hxx1 := hs.hxx1
  by_cases hmid : x < i ∧ i < x1
  · rw [if_pos hmid, colMove_mid_y hmid.1 hmid.2, colMove_mid_y1 hmid.1 hmid.2, hs.mid_rgt hg hmid.1 hmid.2]
    rcases hs.mid i hmid.1 hmid.2 with hm | hm <;> rw [hm] <;>
      rcases hgt : g i y with _ | _ | _ | _ | _ | _ <;> simp [isX, bz, Tile.lft]
  rw [if_neg hmid]
  by_cases hx1 : i = x1
  · subst hx1
    rw [if_pos rfl, colMove_x1_y hxx1, colMove_x1_y1 hxx1]
    rcases hs.bot with ⟨hb1, hb | hb⟩ | ⟨hb1, hb⟩ <;> rw [hb1, hb] <;> simp [isX]
  rw [if_neg hx1]
  by_cases hxi : i = x
  · subst hxi
    rw [colMove_x_y, colMove_x_y1, hs.blank]
    rcases hs.top with ht | ht <;> rw [ht] <;> simp [isX]
  · rw [colMove_other_row hxx1 (by omega), colMove_other_row hxx1 (by omega)]; ring

/-- **Cross count under the column move.** Case (i) keeps it; case (ii) removes one cross. -/
theorem MoveSetup.totalCross_colMove (hs : MoveSetup n g x y x1) (hg : IsBPD n g) :
    (totalCross n (colMove g x y x1) : ℤ) = totalCross n g - (if g x1 (y + 1) = .cross then 1 else 0) := by
  have hx := hs.hx; have hxx1 := hs.hxx1; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  rw [totalCross_int, totalCross_int]
  suffices key : (∑ i ∈ Icc 1 n, ((∑ k ∈ Icc 1 n, isX (colMove g x y x1 i k)) - ∑ k ∈ Icc 1 n, isX (g i k))) =
      -(if g x1 (y + 1) = .cross then 1 else 0) by
    rw [sum_sub_distrib] at key; linarith
  -- per row, only columns y and y+1 change
  have hrow : ∀ i ∈ Icc 1 n, (∑ k ∈ Icc 1 n, isX (colMove g x y x1 i k)) - ∑ k ∈ Icc 1 n, isX (g i k) =
      isX (colMove g x y x1 i y) + isX (colMove g x y x1 i (y + 1)) - (isX (g i y) + isX (g i (y + 1))) := by
    intro i _
    rw [← sum_sub_distrib, sum_eq_add_of_mem y (y + 1) (by simp; omega) (by simp; omega) (by omega)]
    · ring
    · intro k _ hk; rw [colMove_other_col hk.1 hk.2]; ring
  rw [sum_congr rfl hrow]
  simp_rw [hs.rowDelta hg]
  -- only rows x..x1 contribute
  rw [← sum_subset (s₁ := Icc x x1) (by intro i; simp; omega) (by
    intro i _ hi; simp at hi
    split_ifs <;> first | rfl | (exfalso; omega))]
  rw [show Icc x x1 = insert x1 (Ioo x x1 ∪ {x}) by ext i; simp; omega]
  rw [sum_insert (by simp; omega), sum_union (by simp), sum_singleton]
  rw [sum_congr rfl (fun i hi => if_pos (mem_Ioo.mp hi)), hs.strip_sum hg]
  simp [show x ≠ x1 by omega]

end

end SymplecticBPD
