import LeanProofs.SymplecticBPD.SymShift

/-!
# Theorem P1 (sync lemma)

`PROOF_P1.md`, Theorem P1. Let `B` be a reduced symmetric BPD of a fixed-point-free involution, `(x, y)` a blank
with a non-blank right neighbour, `x ≠ y`, `x ≠ y + 1`, and `x1` its stop row. Put `B1 = μ B` and `G2 = T B1`.
Then `μ` applies to `G2` at `(x, y)` with the same stop row and flag, and `μ G2` is symmetric; so Pang's
`SymmetricShift(B, x, y) = T (μ G2)` equals `μ G2`.

The proof follows the text: `G2` agrees with `B` on columns `y, y+1` except inside the diagonal block in the overlap
case (Lemma D), where the walk down column `y+1` still passes. Symmetry is checked cell by cell: outside the two
rectangles nothing changed, on one rectangle the second move repeats the first, and on the diagonal block it is the
explicit table `++++ → ++++` or `-+.| → +-|.`.
-/

open Finset

namespace SymplecticBPD

/-- Pang's symmetric shift: column move, transpose, column move at the same place, transpose. -/
def symShift (g : Grid) (x y x1 : ℕ) : Grid := (colMove (colMove g x y x1).T x y x1).T

/-- Cell `(i, k)` lies in the rectangle `[x, x1] × {y, y+1}`. -/
def inR (x y x1 i k : ℕ) : Prop := x ≤ i ∧ i ≤ x1 ∧ (k = y ∨ k = y + 1)

section
variable {g g' : Grid} {x y x1 i k : ℕ}

theorem colMove_out (hxx1 : x < x1) (h : ¬ inR x y x1 i k) : colMove g x y x1 i k = g i k := by
  unfold inR at h
  by_cases hr : i < x ∨ x1 < i
  · exact colMove_other_row hxx1 hr
  · exact colMove_other_col (by omega) (by omega)

/-- On columns `y, y+1`, the move reads only the same row of those two columns. -/
theorem colMove_congr (h1 : g' i y = g i y) (h2 : g' i (y + 1) = g i (y + 1)) (hk : k = y ∨ k = y + 1) :
    colMove g' x y x1 i k = colMove g x y x1 i k := by
  rcases hk with rfl | rfl
  · unfold colMove
    by_cases hx : i = x
    · subst hx; simp
    by_cases hm : x < i ∧ i < x1
    · simp [hx, hm, h1]
    by_cases h3 : i = x1
    · subst h3; simp [hx, h1]
    · simp [hx, hm, h3, h1]
  · unfold colMove
    by_cases hx : i = x
    · subst hx; simp [h2]
    by_cases hm : x < i ∧ i < x1
    · simp [hx, hm, h1]
    by_cases h3 : i = x1
    · subst h3; simp [hx, h2]
    · simp [hx, hm, h3, h2]

end

/-- The two rectangles `[x, x1] × {y, y+1}` and its mirror overlap. -/
abbrev Ov (x y x1 : ℕ) : Prop := x ≤ y + 1 ∧ y ≤ x1

/-- The hypotheses of the sync lemma. -/
structure ShiftCtx (n : ℕ) (g : Grid) (x y x1 : ℕ) : Prop where
  hg : IsBPD n g
  hsym : Symm g
  hf : FPF n g
  hred : Reduced n g
  hs : GoodSetup n g x y x1
  hxy : x ≠ y
  hxy1 : x ≠ y + 1

namespace ShiftCtx

variable {n : ℕ} {g : Grid} {x y x1 : ℕ} (c : ShiftCtx n g x y x1)
include c

theorem D (hov : Ov x y x1) : x < y ∧ y + 2 ≤ x1 ∧
      ((g y y = .cross ∧ g y (y + 1) = .cross ∧ g (y + 1) y = .cross ∧ g (y + 1) (y + 1) = .cross) ∨
       (g y y = .blank ∧ g y (y + 1) = .vert ∧ g (y + 1) y = .horiz ∧ g (y + 1) (y + 1) = .cross)) :=
  lemmaD c.hs c.hg c.hsym c.hf c.hxy c.hxy1 hov

theorem x1_ne : x1 ≠ y ∧ x1 ≠ y + 1 := by
  have := c.hs.hxx1
  by_cases hov : Ov x y x1
  · have := (c.D hov).2.1; omega
  · unfold Ov at hov; omega

/-- `G2 = T (μ B)` agrees with `B` off the mirror rectangle. -/
theorem G2_eq_of {i k : ℕ} (h : ¬ inR x y x1 k i) : (colMove g x y x1).T i k = g i k := by
  rw [Grid.T_apply, colMove_out c.hs.hxx1 h, ← c.hsym.val]

theorem G2_col {i k : ℕ} (hk : k = y ∨ k = y + 1) (hi : ¬ (Ov x y x1 ∧ (i = y ∨ i = y + 1))) :
    (colMove g x y x1).T i k = g i k := by
  refine c.G2_eq_of ?_
  unfold inR; unfold Ov at hi; omega

/-- The diagonal block of `G2`: `++++` (type A) or `-+.|` (type B). -/
theorem G2_diag (hov : Ov x y x1) :
    let G2 := (colMove g x y x1).T
    (G2 y y = .cross ∧ G2 y (y + 1) = .cross ∧ G2 (y + 1) y = .cross ∧ G2 (y + 1) (y + 1) = .cross) ∨
    (G2 y y = .horiz ∧ G2 y (y + 1) = .cross ∧ G2 (y + 1) y = .blank ∧ G2 (y + 1) (y + 1) = .vert) := by
  obtain ⟨h1, h2, hAB⟩ := c.D hov
  simp only [Grid.T_apply]
  rw [colMove_mid_y h1 (by omega), colMove_mid_y (by omega) (by omega), colMove_mid_y1 h1 (by omega),
    colMove_mid_y1 (by omega) (by omega)]
  rcases hAB with ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩
  · left; simp [a, c', Tile.lft, Tile.transpose]
  · right; simp [a, c', Tile.lft, Tile.transpose]

/-- The second move has the same set-up (same stop row and flag). -/
theorem G2_setup : GoodSetup n (colMove g x y x1).T x y x1 := by
  have hs := c.hs
  have hx := hs.hx; have hxx1 := hs.hxx1; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  have hne := c.x1_ne
  have hxr : ¬ (Ov x y x1 ∧ (x = y ∨ x = y + 1)) := by have := c.hxy; have := c.hxy1; omega
  have hx1r : ¬ (Ov x y x1 ∧ (x1 = y ∨ x1 = y + 1)) := by omega
  refine ⟨⟨hx, hxx1, hx1n, hy, hyn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [c.G2_col (Or.inl rfl) hxr]; exact hs.blank
  · rw [c.G2_col (Or.inr rfl) hxr]; exact hs.top
  · intro z h1 h2
    by_cases hz : Ov x y x1 ∧ (z = y ∨ z = y + 1)
    · obtain ⟨hov, hz⟩ := hz
      rcases c.G2_diag hov with ⟨_, b, _, d⟩ | ⟨_, b, _, d⟩ <;> rcases hz with rfl | rfl <;> simp_all
    · rw [c.G2_col (Or.inr rfl) hz]; exact hs.mid z h1 h2
  · rw [c.G2_col (Or.inr rfl) hx1r, c.G2_col (Or.inl rfl) hx1r]; exact hs.bot
  · intro hc z h1 h2
    have hzr : ¬ (Ov x y x1 ∧ (z = y ∨ z = y + 1)) := by
      rintro ⟨hov, hz⟩; have := (c.D hov).2.1; omega
    rw [c.G2_col (Or.inr rfl) hx1r] at hc
    rw [c.G2_col (Or.inl rfl) hzr, c.G2_col (Or.inr rfl) hzr]
    exact c.hs.below hc z h1 h2

theorem G2_x1 : (colMove g x y x1).T x1 (y + 1) = g x1 (y + 1) := by
  have := c.x1_ne
  exact c.G2_col (Or.inr rfl) (by omega)

/-! ### The result cell by cell -/

/-- Off both rectangles nothing changes. -/
theorem h_out {i k : ℕ} (h1 : ¬ inR x y x1 i k) (h2 : ¬ inR x y x1 k i) :
    colMove (colMove g x y x1).T x y x1 i k = g i k := by
  rw [colMove_out c.hs.hxx1 h1, c.G2_eq_of h2]

/-- On the rectangle, away from the diagonal block, the second move repeats the first. -/
theorem h_R {i k : ℕ} (h1 : inR x y x1 i k) (h2 : ¬ (Ov x y x1 ∧ (i = y ∨ i = y + 1))) :
    colMove (colMove g x y x1).T x y x1 i k = colMove g x y x1 i k :=
  colMove_congr (c.G2_col (Or.inl rfl) h2) (c.G2_col (Or.inr rfl) h2) h1.2.2

/-- On the mirror rectangle, away from the diagonal block, the result is the mirror of the first move. -/
theorem h_RT {i k : ℕ} (h1 : ¬ inR x y x1 i k) :
    colMove (colMove g x y x1).T x y x1 i k = (colMove g x y x1 k i).transpose := by
  rw [colMove_out c.hs.hxx1 h1, Grid.T_apply]

/-- The diagonal block of the result: `++++` (type A) or `+-|.` (type B). -/
theorem h_diag (hov : Ov x y x1) :
    let h := colMove (colMove g x y x1).T x y x1
    (h y y = .cross ∧ h y (y + 1) = .cross ∧ h (y + 1) y = .cross ∧ h (y + 1) (y + 1) = .cross) ∨
    (h y y = .cross ∧ h y (y + 1) = .horiz ∧ h (y + 1) y = .vert ∧ h (y + 1) (y + 1) = .blank) := by
  obtain ⟨h1, h2, -⟩ := c.D hov
  simp only
  rw [colMove_mid_y h1 (by omega), colMove_mid_y (by omega) (by omega), colMove_mid_y1 h1 (by omega),
    colMove_mid_y1 (by omega) (by omega)]
  rcases c.G2_diag hov with ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩ <;> simp only [Grid.T_apply] at a c' <;>
    simp [a, c', Tile.lft]

/-- **Sync, symmetry.** The second move gives a symmetric grid. -/
theorem h_symm : Symm (colMove (colMove g x y x1).T x y x1) := by
  funext i k
  simp only [Grid.T_apply]
  by_cases hik : inR x y x1 i k <;> by_cases hki : inR x y x1 k i
  · -- both in the rectangle: the diagonal block
    have hov : Ov x y x1 := by unfold inR at hik hki; unfold Ov; omega
    have hi : i = y ∨ i = y + 1 := by unfold inR at hki; omega
    have hk : k = y ∨ k = y + 1 := by unfold inR at hik; omega
    rcases c.h_diag hov with ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩ <;>
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all [Tile.transpose]
  · -- in R only
    have hi : ¬ (Ov x y x1 ∧ (i = y ∨ i = y + 1)) := by
      rintro ⟨hov, hi⟩
      have := (c.D hov).2.1; have := (c.D hov).1
      apply hki; unfold inR at hik ⊢; omega
    rw [c.h_RT hki, c.h_R hik hi, Tile.transpose_transpose]
  · have hk : ¬ (Ov x y x1 ∧ (k = y ∨ k = y + 1)) := by
      rintro ⟨hov, hk⟩
      have := (c.D hov).2.1; have := (c.D hov).1
      apply hik; unfold inR at hki ⊢; omega
    rw [c.h_RT hik, c.h_R hki hk]
  · rw [c.h_out hik hki, c.h_out hki hik, ← c.hsym.val]

theorem symShift_eq : symShift g x y x1 = colMove (colMove g x y x1).T x y x1 := c.h_symm

/-! ### Validity, reducedness, permutation -/

theorem B1_bpd : IsBPD n (colMove g x y x1) := c.hs.isBPD c.hg

theorem G2_bpd : IsBPD n (colMove g x y x1).T := c.B1_bpd.transpose

theorem bpd : IsBPD n (symShift g x y x1) := by
  rw [c.symShift_eq]; exact c.G2_setup.isBPD c.G2_bpd

theorem symm : Symm (symShift g x y x1) := by rw [c.symShift_eq]; exact c.h_symm

/-- **Sync, case (i).** A non-final shift gives a reduced BPD with the same exit pipes. -/
theorem nonfinal (hj : g x1 (y + 1) = .j) :
    Reduced n (symShift g x y x1) ∧ (∀ i, 1 ≤ i → i ≤ n → w n (symShift g x y x1) i = w n g i) := by
  obtain ⟨r1, p1⟩ := c.hs.lemmaA_i c.hg c.hred hj
  have hr2 := reduced_T c.B1_bpd r1
  have hj2 : (colMove g x y x1).T x1 (y + 1) = .j := by rw [c.G2_x1, hj]
  obtain ⟨r3, p3⟩ := c.G2_setup.lemmaA_i c.G2_bpd hr2 hj2
  rw [c.symShift_eq]
  refine ⟨r3, fun i hi hin => ?_⟩
  rw [← c.h_symm.pi_eq_w, p3 i hi hin, pi_T, c.hs.w_colMove_i c.hg hj hin]

theorem nonfinal_blank (hj : g x1 (y + 1) = .j) : symShift g x y x1 x1 (y + 1) = .blank := by
  rw [c.symShift_eq, colMove_x1_y1 c.hs.hxx1, c.G2_x1, hj]

theorem fpf_of_w {g' : Grid} (hw : ∀ i, 1 ≤ i → i ≤ n → w n g' i = w n g i) : FPF n g' := fun i h1 h2 => by
  rw [hw i h1 h2]; exact c.hf i h1 h2

/-- **Sync, case (ii).** A final shift gives a reduced BPD of `s_y z s_y`, two inversions fewer. -/
theorem final (hc : g x1 (y + 1) = .cross) :
    Reduced n (symShift g x y x1) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        w n (symShift g x y x1) i = Equiv.swap y (y + 1) (w n g (Equiv.swap y (y + 1) i))) ∧
      w n g (y + 1) < w n g y ∧ inv n (symShift g x y x1) + 2 = inv n g := by
  have hpq := c.hs.labels hc
  obtain ⟨r1, p1, lt1, i1⟩ := c.hs.lemmaA_ii c.hg c.hred hc hpq
  have hr2 := reduced_T c.B1_bpd r1
  have hc2 : (colMove g x y x1).T x1 (y + 1) = .cross := by rw [c.G2_x1, hc]
  obtain ⟨r3, p3, _, i3⟩ := c.G2_setup.lemmaA_ii c.G2_bpd hr2 hc2 (c.G2_setup.labels hc2)
  have hy := c.hs.hy; have hyn := c.hs.hyn
  rw [c.symShift_eq]
  refine ⟨r3, fun i hi hin => ?_, ?_, ?_⟩
  · have hsi : 1 ≤ Equiv.swap y (y + 1) i ∧ Equiv.swap y (y + 1) i ≤ n := by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [← c.h_symm.pi_eq_w, p3 i hi hin, pi_T, c.hs.w_colMove_ii c.hg hc hsi.2, hpq.1, hpq.2,
      Equiv.swap_comm]
  · rwa [c.hsym.pi_eq_w, c.hsym.pi_eq_w] at lt1
  · rw [inv_T c.B1_bpd] at i3; omega

end ShiftCtx

end SymplecticBPD
