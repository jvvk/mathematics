import LeanProofs.SymplecticBPD.LemmaA

/-!
# The symmetric shift and the sync lemma

`PROOF_P1.md`, Lemma D and Theorem P1. Pang's `SymmetricShift(B, x, y)` is `T (μ (T (μ B)))`, with `μ` the column
move at `(x, y)`. For a reduced symmetric BPD of a fixed-point-free involution, with the mark off the diagonal and
not just below it (Lemma C), both column moves stop at the same row with the same flag, and the result is again a
reduced symmetric BPD. A non-final shift keeps the involution and leaves a blank at `(x1, y+1)`; a final shift
conjugates it by `s_y` and lowers the inversion count by two.

* `GoodSetup`: `MoveSetup` together with the straight runs below `x1` in case (ii); it determines `x1`
  (`GoodSetup.unique`).
* `lemmaD`: if the rectangle meets its mirror, then `x < y`, `y + 2 ≤ x1`, and the diagonal block is
  `+ + + +` or `. | - +`.
* `inv_T`, `reduced_T`: transposition keeps the inversion count and reducedness.
-/

open Finset

namespace SymplecticBPD

/-- A column move set-up whose stop row is pinned down: in case (ii), columns `y` and `y+1` run straight to the
bottom below `x1`. -/
structure GoodSetup (n : ℕ) (g : Grid) (x y x1 : ℕ) : Prop extends MoveSetup n g x y x1 where
  below : g x1 (y + 1) = .cross → ∀ z, x1 < z → z ≤ n →
    (g z y = .vert ∨ g z y = .cross) ∧ (g z (y + 1) = .vert ∨ g z (y + 1) = .cross)

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ}

/-- A column that runs straight from row `a` to the bottom carries the pipe of its own column. -/
theorem labV_straight {k a : ℕ} (hkn : k ≤ n) (ha : a ≤ n)
    (h : ∀ z, a < z → z ≤ n → g z k = .vert ∨ g z k = .cross) : labV n g a k = k := by
  rw [labV_run (k := k) hkn n ha le_rfl h]; exact labV_of_le g _ le_rfl

theorem GoodSetup.labels (hs : GoodSetup n g x y x1) (hc : g x1 (y + 1) = .cross) :
    labV n g x1 (y + 1) = y + 1 ∧ labV n g x1 y = y := by
  have := hs.hyn; have := hs.hx1n
  exact ⟨labV_straight (by omega) hs.hx1n (fun z h1 h2 => (hs.below hc z h1 h2).2),
    labV_straight (by omega) hs.hx1n (fun z h1 h2 => (hs.below hc z h1 h2).1)⟩

theorem GoodSetup.r_of_cross (hs : GoodSetup n g x y x1) (hc : g x1 (y + 1) = .cross) : g x1 y = .r := by
  rcases hs.bot with ⟨h, _⟩ | ⟨_, h⟩
  · rw [hc] at h; cases h
  · exact h

theorem GoodSetup.j_or_cross (hs : GoodSetup n g x y x1) : g x1 (y + 1) = .j ∨ g x1 (y + 1) = .cross := by
  rcases hs.bot with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem GoodSetup.unique_lt {x2 : ℕ} (h1 : GoodSetup n g x y x1) (h2 : GoodSetup n g x y x2) (hlt : x1 < x2) :
    False := by
  have hvc := h2.mid x1 h1.hxx1 hlt
  rcases h1.bot with ⟨hj, _⟩ | ⟨hc, _⟩
  · rw [hj] at hvc; rcases hvc with h | h <;> cases h
  · obtain ⟨hy', hy1'⟩ := h1.below hc x2 hlt h2.hx1n
    rcases h2.bot with ⟨hj, _⟩ | ⟨_, hr⟩
    · rw [hj] at hy1'; rcases hy1' with h | h <;> cases h
    · rw [hr] at hy'; rcases hy' with h | h <;> cases h

/-- The stop row is determined. -/
theorem GoodSetup.unique {x2 : ℕ} (h1 : GoodSetup n g x y x1) (h2 : GoodSetup n g x y x2) : x1 = x2 := by
  rcases Nat.lt_trichotomy x1 x2 with h | h | h
  · exact (h1.unique_lt h2 h).elim
  · exact h
  · exact (h2.unique_lt h1 h).elim

/-- **Lemma A, setup**, in the pinned-down form. -/
theorem exists_goodSetup (hg : IsBPD n g) (hred : Reduced n g) (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y)
    (hyn : y < n) (hb : g x y = .blank) (hnb : g x (y + 1) ≠ .blank) : ∃ x1, GoodSetup n g x y x1 := by
  obtain ⟨x1, hs, hb'⟩ := exists_moveSetup hg hred hx hxn hy hyn hb hnb
  exact ⟨x1, ⟨hs, hb'⟩⟩

end

/-! ## Symmetric grids -/

theorem Symm.val {g : Grid} (hs : Symm g) (i j : ℕ) : g i j = (g j i).transpose := by
  have := congrFun (congrFun hs i) j
  rw [Grid.T_apply] at this; exact this.symm

theorem Symm.T_eq {g : Grid} (hs : Symm g) : g.T = g := hs

/-! ## Lemma D -/

section
variable {n : ℕ} {g : Grid} {x y x1 : ℕ}

/-- **Lemma D (overlap shape).** If the rectangle `[x, x1] × {y, y+1}` meets its mirror, then `x < y`,
`y + 2 ≤ x1`, and the diagonal block `(y,y), (y,y+1), (y+1,y), (y+1,y+1)` is `+ + + +` (type A) or `. | - +`
(type B). -/
theorem lemmaD (hs : GoodSetup n g x y x1) (hg : IsBPD n g) (hsym : Symm g) (hf : FPF n g) (hxy : x ≠ y)
    (hxy1 : x ≠ y + 1) (hov : x ≤ y + 1 ∧ y ≤ x1) :
    x < y ∧ y + 2 ≤ x1 ∧
      ((g y y = .cross ∧ g y (y + 1) = .cross ∧ g (y + 1) y = .cross ∧ g (y + 1) (y + 1) = .cross) ∨
       (g y y = .blank ∧ g y (y + 1) = .vert ∧ g (y + 1) y = .horiz ∧ g (y + 1) (y + 1) = .cross)) := by
  have hx := hs.hx; have hxx1 := hs.hxx1; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  have hxy' : x < y := by omega
  have hB : ∀ i, 1 ≤ i → i ≤ n → g i i = .blank ∨ g i i = .cross := fun i h1 h2 =>
    (lemmaB hg hsym hf h1 h2).imp id (fun h => h.1)
  have hne1 : x1 ≠ y := by
    rintro rfl
    rcases hB x1 hy (by omega) with h | h <;>
      rcases hs.bot with ⟨_, h' | h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h <;> cases h
  have hne2 : x1 ≠ y + 1 := by
    rintro rfl
    rcases hs.bot with ⟨hj, _⟩ | ⟨_, hr⟩
    · rcases hB (y + 1) (by omega) hx1n with h | h <;> rw [hj] at h <;> cases h
    · have hm := hs.mid y hxy' (by omega)
      rw [hsym.val y (y + 1), hr] at hm
      rcases hm with h | h <;> cases h
  have hx1 : y + 2 ≤ x1 := by omega
  refine ⟨hxy', hx1, ?_⟩
  have m0 := hs.mid y hxy' (by omega)
  have m1 := hs.mid (y + 1) (by omega) (by omega)
  have d1 : g (y + 1) (y + 1) = .cross := by
    rcases hB (y + 1) (by omega) (by omega) with h | h
    · rw [h] at m1; rcases m1 with h' | h' <;> cases h'
    · exact h
  have hm := hg.hmatch y y hy (by omega) hy hyn
  rcases m0 with hv | hc
  · right
    have hr : (g y y).rgt = false := by rw [hm, hv]; rfl
    have d0 : g y y = .blank := by
      rcases hB y hy (by omega) with h | h
      · exact h
      · rw [h] at hr; cases hr
    refine ⟨d0, hv, ?_, d1⟩
    rw [hsym.val (y + 1) y, hv]; rfl
  · left
    have hr : (g y y).rgt = true := by rw [hm, hc]; rfl
    have d0 : g y y = .cross := by
      rcases hB y hy (by omega) with h | h
      · rw [h] at hr; cases hr
      · exact h
    refine ⟨d0, hc, ?_, d1⟩
    rw [hsym.val (y + 1) y, hc]; rfl

end

/-! ## Transposition keeps the inversion count and reducedness -/

section
variable {n : ℕ} {g : Grid}

theorem pi_T (n : ℕ) (g : Grid) (c : ℕ) : π n g.T c = w n g c := by
  rw [pi_eq_w_T, Grid.T_T]

theorem totalCross_T (n : ℕ) (g : Grid) : totalCross n g.T = totalCross n g := by
  unfold totalCross
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => ?_))
  simp only [Grid.T_apply]
  have key : ∀ t : Tile, (if t.transpose = .cross then (1 : ℕ) else 0) = if t = .cross then 1 else 0 := by
    intro t; cases t <;> rfl
  exact key _

theorem inv_T (hg : IsBPD n g) : inv n g.T = inv n g := by
  unfold inv
  simp only [pi_T]
  have hmaps : ∀ a ∈ Icc 1 n, π n g a ∈ Icc 1 n := fun a ha => by
    simp only [mem_Icc] at ha ⊢; exact pi_range hg ha.1 ha.2
  have hmaps' : ∀ a ∈ Icc 1 n, w n g a ∈ Icc 1 n := fun a ha => by
    simp only [mem_Icc] at ha ⊢; exact w_range hg ha.1 ha.2
  have hwp : ∀ a ∈ Icc 1 n, w n g (π n g a) = a := fun a ha => by
    simp only [mem_Icc] at ha; exact w_pi hg ha.1 ha.2
  have hpw : ∀ a ∈ Icc 1 n, π n g (w n g a) = a := fun a ha => by
    simp only [mem_Icc] at ha; exact pi_w hg ha.1 ha.2
  -- substitute c = π b, d = π a
  have step : ∀ F : ℕ → ℕ → ℕ, ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, F c d =
      ∑ b ∈ Icc 1 n, ∑ a ∈ Icc 1 n, F (π n g b) (π n g a) := by
    intro F
    rw [← sum_nbij' (π n g) (w n g) hmaps hmaps' hwp hpw (fun _ _ => rfl)]
    refine sum_congr rfl (fun b _ => ?_)
    rw [← sum_nbij' (π n g) (w n g) hmaps hmaps' hwp hpw (fun _ _ => rfl)]
  rw [step, sum_comm]
  refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
  rw [hwp a ha, hwp b hb]
  by_cases h1 : a < b <;> by_cases h2 : π n g b < π n g a <;> simp [h1, h2]

theorem reduced_T (hg : IsBPD n g) (hred : Reduced n g) : Reduced n g.T := by
  refine (reduced_iff hg.transpose).mp ?_
  rw [totalCross_T, inv_T hg]
  exact (reduced_iff hg).mpr hred

end

end SymplecticBPD
