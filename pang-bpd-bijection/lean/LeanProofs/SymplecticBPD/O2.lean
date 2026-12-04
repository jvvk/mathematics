import LeanProofs.SymplecticBPD.Runs

/-!
# O2: equal first rows force a strictly smaller pop

`PROOF_O2.md`. Let `B ↦ B'` and `B' ↦ B''` be consecutive steps with the same first blank row `x0`, and pops `a`
and `a'`. Then `a' < a`.

Step 1 leaves its runs `(tp i, cl i, bt i)` in `B'` (`Runs.lean`). Step 2 keeps a local invariant at every mark
`(X, Y)` with grid `C`:

* (U) `C` agrees with `B'` right of the mark column in rows `≥ X`, and below the mark in its own column;
* (A) some run covering row `X` lies strictly right of the mark;
* (C) a run passing through row `X` (not at its bottom) and lying at or left of the mark forces the mark above
  the diagonal.

(U) is a frame property of shifts, slides and hops, and symmetry. (A) and (C) follow from the run order (columns
increase, each run starts at or one row above the end of the last) and from K1 (run cells are `r`, then `|` or
`+`, never a `j` except at a bottom). The final shift then pops `Y < cl j ≤ a`.

This invariant is checked by `probe_o2i.py` at every step-2 mark moment for `n ≤ 10` (182,707 at `n = 10`). It
replaces the history argument of case 4 in `PROOF_O2.md` by the local condition (C).
-/

open Relation

namespace SymplecticBPD

section
variable {n : ℕ} {C0 B : Grid} {X0 Y0 : ℕ} {RL : List (ℕ × ℕ × ℕ)} {a : ℕ}

/-! ## The order of the runs -/

namespace TrSpec
variable (S : TrSpec n C0 X0 Y0 RL B a)
include S

theorem tp_le_bt {i : ℕ} (hi : i < RL.length) : tp RL i ≤ bt RL i := by
  by_cases h : i + 1 < RL.length
  · exact (S.run i h).1.le
  · have : i = RL.length - 1 := by omega
    subst this; rw [S.last_bt]; exact S.last_tp

theorem next_tp {i : ℕ} (hi : i + 1 < RL.length) : tp RL (i + 1) ≤ bt RL i ∧ bt RL i ≤ tp RL (i + 1) + 1 := by
  rcases (S.next i hi).2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem tp_mono {i j : ℕ} (hij : i ≤ j) (hj : j < RL.length) : tp RL i ≤ tp RL j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := (S.run j hj).1
    have h2 := (S.next_tp hj).2
    have := ih (by omega); omega

theorem cl_mono {i j : ℕ} (hij : i ≤ j) (hj : j < RL.length) : cl RL i ≤ cl RL j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := (S.next j hj).1
    have := ih (by omega); omega

theorem cl_lt {i j : ℕ} (hij : i < j) (hj : j < RL.length) : cl RL i < cl RL j := by
  have h1 := (S.next i (by omega)).1
  have h2 := S.cl_mono (show i + 1 ≤ j by omega) hj
  omega

theorem bt_le {i j : ℕ} (hij : i < j) (hj : j < RL.length) : bt RL i ≤ tp RL j + 1 := by
  have h1 := (S.next_tp (i := i) (by omega)).2
  have h2 := S.tp_mono (show i + 1 ≤ j by omega) hj
  omega

theorem cl_le_a {i : ℕ} (hi : i < RL.length) : cl RL i ≤ a := by
  have := S.cl_mono (show i ≤ RL.length - 1 by omega) (by omega)
  rw [S.last_cl] at this; exact this

/-- Every row from the top of run `j` to `n` is covered by a run at or after `j`. -/
theorem cover {j z : ℕ} (hj : j < RL.length) (h1 : tp RL j ≤ z) (h2 : z ≤ n) :
    ∃ m, j ≤ m ∧ m < RL.length ∧ tp RL m ≤ z ∧ z ≤ bt RL m := by
  obtain ⟨d, hd⟩ : ∃ d, RL.length = j + 1 + d := ⟨RL.length - j - 1, by omega⟩
  induction d generalizing j with
  | zero =>
    refine ⟨j, le_rfl, hj, h1, ?_⟩
    have : j = RL.length - 1 := by omega
    subst this; rw [S.last_bt]; exact h2
  | succ d ih =>
    by_cases hz : z ≤ bt RL j
    · exact ⟨j, le_rfl, hj, h1, hz⟩
    · have hj1 : j + 1 < RL.length := by omega
      obtain ⟨m, hm1, hm2, hm3⟩ := ih hj1 (by have := (S.next_tp hj1).1; omega) (by omega)
      exact ⟨m, by omega, hm2, hm3⟩

/-- No run cell is a `j`, except at the bottom of a run that is not the last. -/
theorem not_j {i z : ℕ} (hi : i < RL.length) (h1 : tp RL i ≤ z)
    (h2 : z < bt RL i ∨ (i + 1 = RL.length ∧ z ≤ bt RL i)) : B z (cl RL i) ≠ .j := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · rw [S.top i hi]; simp
  · rcases S.vc i hi z h1 (by omega) with h | h <;> rw [h] <;> simp

end TrSpec

/-! ## The first row is kept non-blank by a step -/

theorem ShiftCtx.top1 {g : Grid} {x y x1 : ℕ} (c : ShiftCtx n g x y x1) (h : g x (y + 1) ≠ .blank) :
    symShift g x y x1 x (y + 1) ≠ .blank := by
  have := c.hxy; have := c.hxy1
  rw [c.symShift_eq, c.h_R ⟨le_rfl, c.hs.hxx1.le, Or.inr rfl⟩ (by omega), colMove_x_y1]
  revert h; cases g x (y + 1) <;> simp

/-- A cell of row `x0` that is non-blank at a state stays non-blank to the end of the step. -/
theorem tr_row_keep {x0 : ℕ} {s : St} {RL : List (ℕ × ℕ × ℕ)} {g' : Grid} {a : ℕ} (h : Tr n s RL g' a)
    (I : MarkInv n x0 s) : ∀ w, s.1 x0 w ≠ .blank → g' x0 w ≠ .blank := by
  have shift : ∀ {g : Grid} {x y x1 : ℕ}, MarkInv n x0 (g, x, y) → g x (y + 1) ≠ .blank →
      GoodSetup n g x y x1 → ∀ w, g x0 w ≠ .blank → symShift g x y x1 x0 w ≠ .blank := by
    intro g x y x1 I hnb hs w hw
    have c := I.ctx hnb hs
    have hx := I.hx; have hy := I.hy; have hb := I.blank
    simp only at hx hy hb
    by_cases hR : inR x y x1 x0 w
    · obtain ⟨h1, -, h3⟩ := hR
      have : x0 = x := by omega
      subst this
      rcases h3 with rfl | rfl
      · exact absurd hb hw
      · exact c.top1 hnb
    · rw [c.out hR (by unfold inR; omega)]; exact hw
  induction h with
  | fin hnb hs _ => exact shift I hnb hs
  | slide hb hne _ ih => exact ih (I.micro (Micro.slide hb hne))
  | hop hb hxy _ ih => exact ih (I.micro (Micro.hop hb hxy))
  | move hnb hs hj _ ih =>
    intro w hw
    exact ih (I.micro (Micro.move hnb hs hj)) w (shift I hnb hs w hw)

/-! ## The step-2 invariant -/

/-- The invariant at a step-2 state, relative to the result `B` of step 1 and its runs. -/
structure Inv2 (B : Grid) (RL : List (ℕ × ℕ × ℕ)) (s : St) : Prop where
  U : ∀ z w, ((s.2.1 ≤ z ∧ s.2.2 < w) ∨ (w = s.2.2 ∧ s.2.1 < z)) → s.1 z w = B z w
  A : ∃ j, j < RL.length ∧ tp RL j ≤ s.2.1 ∧ s.2.1 ≤ bt RL j ∧ s.2.2 < cl RL j
  C : ∀ i, i < RL.length → tp RL i ≤ s.2.1 → s.2.1 < bt RL i → cl RL i ≤ s.2.2 → s.2.1 < s.2.2

theorem Inv2.micro (S : TrSpec n C0 X0 Y0 RL B a) (fbB : FBPD n B) {x0 : ℕ} (htp0 : tp RL 0 ≤ x0)
    {s t : St} (I : MarkInv n x0 s) (J : Inv2 B RL s) (h : Micro n s t) : Inv2 B RL t := by
  cases h with
  | @slide g x y hb hne =>
    obtain ⟨U, ⟨j, hj, a1, a2, a3⟩, Cc⟩ := J
    simp only at U Cc a1 a2 a3 ⊢
    have hU : g x (y + 1) = B x (y + 1) := U x (y + 1) (Or.inl ⟨le_rfl, by omega⟩)
    refine ⟨fun z w hzw => ?_, ⟨j, hj, a1, a2, ?_⟩, fun i hi b1 b2 b3 => ?_⟩ <;> dsimp only at *
    · exact U z w (by omega)
    · by_contra hc
      have : cl RL j = y + 1 := by omega
      exact S.nb j hj x a1 a2 (by rw [this, ← hU, hb])
    · by_cases h3 : cl RL i ≤ y
      · have := Cc i hi b1 b2 h3; omega
      · have : cl RL i = y + 1 := by omega
        exact absurd (by rw [this, ← hU, hb]) (S.nb i hi x b1 b2.le)
  | @hop g x y hb hxy =>
    subst hxy
    obtain ⟨U, ⟨j, hj, a1, a2, a3⟩, Cc⟩ := J
    simp only at U Cc a1 a2 a3 ⊢
    have hU : g (y + 1) (y + 1) = B (y + 1) (y + 1) := U _ _ (Or.inl ⟨le_rfl, by omega⟩)
    have hsC := I.fb.hsym; have hsB := fbB.hsym
    refine ⟨fun z w hzw => ?_, ?_, fun i _ _ _ _ => ?_⟩ <;> dsimp only at *
    · by_cases hz : y + 1 ≤ z
      · exact U z w (Or.inl ⟨hz, by omega⟩)
      · have hz' : z = y := by omega
        subst hz'
        rcases hzw with ⟨-, hw⟩ | ⟨-, hw⟩
        · rw [hsC.val, hsB.val, U w z (Or.inr ⟨rfl, by omega⟩)]
        · omega
    · have hne : cl RL j ≠ y + 1 := fun he => S.nb j hj (y + 1) a1 a2 (by rw [he, ← hU, hb])
      by_cases ht : tp RL j ≤ y
      · exact ⟨j, hj, ht, by omega, by omega⟩
      · have hj0 : j ≠ 0 := by
          rintro rfl
          have := I.hy; simp only at this; omega
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hr := S.run k hj
        rcases S.next k hj with ⟨hcl, ⟨e1, e2⟩ | ⟨e1, e2, e3⟩⟩
        · refine ⟨k, by omega, by omega, by omega, ?_⟩
          rcases e2 with e2 | e2 <;> omega
        · exact absurd (Cc k (by omega) (by omega) (by omega) (by omega)) (by omega)
    · omega
  | @move g x y x1 hnb hs hj =>
    have c := I.ctx hnb hs
    have hxx1 := hs.hxx1; have hx1n := hs.hx1n
    obtain ⟨U, ⟨j, hjl, a1, a2, a3⟩, Cc⟩ := J
    simp only at U Cc a1 a2 a3 ⊢
    have hU : B x1 (y + 1) = .j := by rw [← U x1 (y + 1) (Or.inl ⟨hxx1.le, by omega⟩), hj]
    refine ⟨fun z w hzw => ?_, ?_, fun i hi b1 b2 b3 => ?_⟩ <;> dsimp only at *
    · rw [c.out (by unfold inR; omega) (by unfold inR; omega)]
      exact U z w (by omega)
    · by_cases hc : y + 1 < cl RL j
      · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := S.cover hjl (show tp RL j ≤ x1 by omega) hx1n
        exact ⟨m, hm2, hm3, hm4, by have := S.cl_mono hm1 hm2; omega⟩
      · have hcl : cl RL j = y + 1 := by omega
        have hlast : j + 1 < RL.length := by
          by_contra hl
          exact S.not_j hjl (show tp RL j ≤ x1 by omega)
            (Or.inr ⟨by omega, by have := S.last_bt; have : j = RL.length - 1 := by omega
                                  subst this; omega⟩) (by rw [hcl]; exact hU)
        have hbt : bt RL j ≤ x1 := by
          by_contra hl
          exact S.not_j hjl (show tp RL j ≤ x1 by omega) (Or.inl (by omega)) (by rw [hcl]; exact hU)
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
          S.cover hlast (show tp RL (j + 1) ≤ x1 by have := (S.next_tp hlast).1; omega) hx1n
        exact ⟨m, hm2, hm3, hm4, by have := S.cl_mono hm1 hm2; have := (S.next j hlast).1; omega⟩
    · exfalso
      by_cases h3 : cl RL i = y + 1
      · exact S.not_j hi b1 (Or.inl b2) (by rw [h3]; exact hU)
      · have hij : i < j := by
          by_contra hl
          have := S.cl_mono (show j ≤ i by omega) hi; omega
        have := S.bt_le hij hjl; omega

theorem Inv2.star (S : TrSpec n C0 X0 Y0 RL B a) (fbB : FBPD n B) {x0 : ℕ} (htp0 : tp RL 0 ≤ x0)
    {s t : St} (I : MarkInv n x0 s) (J : Inv2 B RL s) (h : ReflTransGen (Micro n) s t) : Inv2 B RL t := by
  induction h with
  | refl => exact J
  | tail hst hm ih => exact ih.micro S fbB htp0 (I.star hst) hm

/-! ## O2 -/

theorem o2 : O2Statement n := by
  intro g g1 g2 a a' x0 fb hN h1 h2
  have fb1 := (nabla_spec fb hN h1).1
  obtain ⟨y0, s, hst, hstar, hfin⟩ := h1
  obtain ⟨y0', s', hst', hstar', hfin'⟩ := h2
  have I0 := hst.inv fb
  obtain ⟨RL, hT⟩ := tr_of_star hstar hfin
  have S := tr_spec hT I0
  simp only at S
  have hxy0 := I0.hy; simp only at hxy0
  have hlow0 : lowRow x0 y0 = x0 := by unfold lowRow; simp; omega
  have htp0 : tp RL 0 = x0 := by
    have := (S.low 0 S.pos).1; rw [hlow0] at this
    rcases S.first.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  -- the invariant at the start of step 2
  have I0' := hst'.inv fb1
  have J0 : Inv2 g1 RL (g1, x0, y0') := by
    refine ⟨fun _ _ _ => rfl, ⟨0, S.pos, by simp only; omega, ?_, ?_⟩, ?_⟩
    · have := S.tp_le_bt S.pos; simp only; omega
    · simp only
      by_contra hc
      have hy' : cl RL 0 ≤ y0' := by omega
      rcases Nat.eq_or_lt_of_le hy' with he | hlt
      · have := S.top 0 S.pos; rw [htp0, he, hst'.blank] at this; exact absurd this (by simp)
      · have hc0 := S.first.1
        exact tr_row_keep hT I0 y0' (hst.right y0' (by omega) hst'.hy0n hst'.offd) hst'.blank
    · intro i _ _ _ _
      have := I0'.hy; simp only at this ⊢; omega
  have J := J0.star S fb1 htp0.le I0' hstar'
  have I := I0'.star hstar'
  obtain ⟨-, ⟨j, hj, -, -, hY⟩, -⟩ := J
  have ha' := (final_spec I hfin').2.1
  have := S.cl_le_a hj
  omega

end

end SymplecticBPD
