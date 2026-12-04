import LeanProofs.SymplecticBPD.Traj

/-!
# P3: one step is invertible given its pop

`PROOF_P2_P3.md`, P3. Two steps with the same result, the same pop column and the same start row come from the
same grid. Following the text:

1. A column move is invertible given its stop row: the mark is the last `r` above the stop row in column `y`, and
   the old tiles are read back from the new ones (`colMove_inv_x`, `colMove_inv_g`); for a final move the stop row
   is the last `r` of column `y+1` (`colMove_inv_x1`). Hence a symmetric shift is invertible (`symShift_inv`).
2. Every transition has at most one predecessor among invariant states (`micro_leftUnique`): a slide ends to the
   right of a blank, a shift ends to the right of `p`'s `j` or `|`, a hop ends at `(y, y+1)`, which neither a
   slide (the mark is never on the diagonal) nor a shift (Lemma D: `x1 ≠ y`) can produce.
3. Every state after the start lies below the start row, so the backward walk stops exactly at the start
   (`back_unique`).

With the uniqueness of the start row from `r` (Lemma S: it is odd), the list of pops determines the grid
(`pops_inj`).
-/

open Relation

namespace SymplecticBPD

section
variable {n : ℕ} {g g' : Grid} {x x' y x1 x1' : ℕ}

theorem colMove_inv_x (hs : MoveSetup n g x y x1) (hs' : MoveSetup n g' x' y x1)
    (h : colMove g x y x1 = colMove g' x' y x1) : x = x' := by
  have key : ∀ {g g' : Grid} {x x' : ℕ}, MoveSetup n g x y x1 → MoveSetup n g' x' y x1 →
      colMove g x y x1 = colMove g' x' y x1 → x < x' → False := by
    intro g g' x x' hs hs' h hlt
    have e := congrFun (congrFun h x') y
    rw [colMove_x_y, colMove_mid_y hlt hs'.hxx1] at e
    split_ifs at e
  rcases Nat.lt_trichotomy x x' with hl | he | hl
  · exact (key hs hs' h hl).elim
  · exact he
  · exact (key hs' hs h.symm hl).elim

theorem colMove_inv_g (hg : IsBPD n g) (hg' : IsBPD n g') (hs : MoveSetup n g x y x1) (hs' : MoveSetup n g' x y x1)
    (hcase : g x1 (y + 1) = g' x1 (y + 1)) (h : colMove g x y x1 = colMove g' x y x1) : g = g' := by
  funext i k
  have e := congrFun (congrFun h i) k
  by_cases hR : inR x y x1 i k
  · obtain ⟨h1, h2, hk⟩ := hR
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rcases hk with rfl | rfl
      · rw [hs.blank, hs'.blank]
      · rw [colMove_x_y1, colMove_x_y1] at e
        rcases hs.top with a | a <;> rcases hs'.top with b | b <;> rw [a, b] at e ⊢ <;> cases e
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · rcases hk with rfl | rfl
      · rw [colMove_x1_y hs.hxx1, colMove_x1_y hs'.hxx1] at e
        have ha : g i k = .horiz ∨ g i k = .r := by
          rcases hs.bot with ⟨_, a⟩ | ⟨_, a⟩ <;> [exact a; exact Or.inr a]
        have hb : g' i k = .horiz ∨ g' i k = .r := by
          rcases hs'.bot with ⟨_, a⟩ | ⟨_, a⟩ <;> [exact a; exact Or.inr a]
        rcases ha with a | a <;> rcases hb with b | b <;> rw [a, b] at e ⊢ <;> cases e
      · exact hcase
    -- strip
    have ey := congrFun (congrFun h i) (y + 1)
    rw [colMove_mid_y1 h1 h2, colMove_mid_y1 h1 h2] at ey
    rcases hk with rfl | rfl
    · exact ey
    · have l1 := hs.mid_rgt hg h1 h2
      have l2 := hs'.mid_rgt hg' h1 h2
      rw [ey, l2] at l1
      rcases hs.mid i h1 h2 with a | a <;> rcases hs'.mid i h1 h2 with b | b <;> rw [a, b] at l1 ⊢ <;>
        first | rfl | cases l1
  · rwa [colMove_out hs.hxx1 hR, colMove_out hs'.hxx1 hR] at e

/-- In a final move the stop row is the last `r` of column `y+1`. -/
theorem colMove_inv_x1 (hs : GoodSetup n g x y x1) (hs' : GoodSetup n g' x' y x1')
    (hc : g x1 (y + 1) = .cross) (hc' : g' x1' (y + 1) = .cross)
    (h : colMove g x y x1 = colMove g' x' y x1') : x1 = x1' := by
  have key : ∀ {g g' : Grid} {x x' x1 x1' : ℕ}, GoodSetup n g x y x1 → GoodSetup n g' x' y x1' →
      g x1 (y + 1) = .cross → g' x1' (y + 1) = .cross →
      colMove g x y x1 = colMove g' x' y x1' → x1 < x1' → False := by
    intro g g' x x' x1 x1' hs hs' hc hc' h hlt
    have e := congrFun (congrFun h x1') (y + 1)
    rw [colMove_other_row hs.hxx1 (Or.inr hlt), colMove_x1_y1 hs'.hxx1, hc'] at e
    rcases (hs.below hc x1' hlt hs'.hx1n).2 with a | a <;> rw [a] at e <;> cases e
  rcases Nat.lt_trichotomy x1 x1' with hl | he | hl
  · exact (key hs hs' hc hc' h hl).elim
  · exact he
  · exact (key hs' hs hc' hc h.symm hl).elim

end

namespace ShiftCtx
variable {n : ℕ} {g g' : Grid} {x x' y x1 x1' : ℕ}

/-- A symmetric shift is invertible: the result and the stop row determine the grid and the mark. -/
theorem inv_of_eq (c : ShiftCtx n g x y x1) (c' : ShiftCtx n g' x' y x1)
    (hcase : g x1 (y + 1) = g' x1 (y + 1)) (h : symShift g x y x1 = symShift g' x' y x1) : x = x' ∧ g = g' := by
  rw [c.symShift_eq, c'.symShift_eq] at h
  have s2 := c.G2_setup; have s2' := c'.G2_setup
  have hx := colMove_inv_x s2.toMoveSetup s2'.toMoveSetup h
  subst hx
  have hc2 : (colMove g x y x1).T x1 (y + 1) = (colMove g' x y x1).T x1 (y + 1) := by
    rw [c.G2_x1, c'.G2_x1, hcase]
  have hG := colMove_inv_g c.G2_bpd c'.G2_bpd s2.toMoveSetup s2'.toMoveSetup hc2 h
  have hB : colMove g x y x1 = colMove g' x y x1 := by
    have := congrArg Grid.T hG; rwa [Grid.T_T, Grid.T_T] at this
  exact ⟨rfl, colMove_inv_g c.hg c'.hg c.hs.toMoveSetup c'.hs.toMoveSetup hcase hB⟩

theorem x1_eq_of_final (c : ShiftCtx n g x y x1) (c' : ShiftCtx n g' x' y x1')
    (hc : g x1 (y + 1) = .cross) (hc' : g' x1' (y + 1) = .cross)
    (h : symShift g x y x1 = symShift g' x' y x1') : x1 = x1' := by
  rw [c.symShift_eq, c'.symShift_eq] at h
  exact colMove_inv_x1 c.G2_setup c'.G2_setup (by rw [c.G2_x1, hc]) (by rw [c'.G2_x1, hc']) h

/-- After a non-final shift, the cell left of the new mark carries `p` (`j` or `|`). -/
theorem left_of_landing (c : ShiftCtx n g x y x1) (hj : g x1 (y + 1) = .j) :
    symShift g x y x1 x1 y ≠ .blank := by
  have hne := c.x1_ne
  rw [c.symShift_eq, c.h_R ⟨by have := c.hs.hxx1; omega, le_rfl, Or.inl rfl⟩ (by omega),
    colMove_x1_y c.hs.hxx1]
  rcases c.hs.bot with ⟨_, a | a⟩ | ⟨a, _⟩
  · rw [a]; simp
  · rw [a]; simp
  · rw [hj] at a; cases a

end ShiftCtx

section
variable {n : ℕ}

/-- **P3, one transition.** Among invariant states, a transition has at most one predecessor. -/
theorem micro_leftUnique {x0 : ℕ} {s s' t t' : St} (I : MarkInv n x0 s) (I' : MarkInv n x0 s')
    (h : Micro n s t) (h' : Micro n s' t') (he : t = t') : s = s' := by
  cases h with
  | @slide g x y hb hne =>
    cases h' with
    | @slide g' x' y' hb' hne' =>
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, h3⟩ := he
      obtain rfl : y = y' := by omega
      rfl
    | @hop g' x' y' hb' hxy' =>
      -- the predecessor would be the diagonal cell `(y', y')`
      have := I.offd; simp only [Prod.mk.injEq] at he this; omega
    | @move g' x' y' x1' hnb' hs' hj' =>
      have c' := I'.ctx hnb' hs'
      have hb0 := I.blank
      simp only [Prod.mk.injEq] at he hb0; obtain ⟨rfl, rfl, h3⟩ := he
      obtain rfl : y = y' := by omega
      exact (c'.left_of_landing hj' hb0).elim
  | @hop g x y hb hxy =>
    cases h' with
    | @slide g' x' y' hb' hne' =>
      have := I'.offd; simp only [Prod.mk.injEq] at he this; omega
    | @hop g' x' y' hb' hxy' =>
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, -⟩ := he
      subst hxy; subst hxy'; rfl
    | @move g' x' y' x1' hnb' hs' hj' =>
      have c' := I'.ctx hnb' hs'
      simp only [Prod.mk.injEq] at he
      exact (c'.x1_ne.1 (by omega)).elim
  | @move g x y x1 hnb hs hj =>
    have c := I.ctx hnb hs
    cases h' with
    | @slide g' x' y' hb' hne' =>
      have hb0 := I'.blank
      simp only [Prod.mk.injEq] at he hb0; obtain ⟨rfl, rfl, h3⟩ := he
      obtain rfl : y = y' := by omega
      exact (c.left_of_landing hj hb0).elim
    | @hop g' x' y' hb' hxy' =>
      simp only [Prod.mk.injEq] at he
      exact (c.x1_ne.1 (by omega)).elim
    | @move g' x' y' x1' hnb' hs' hj' =>
      have c' := I'.ctx hnb' hs'
      simp only [Prod.mk.injEq] at he
      obtain ⟨he, rfl, hy⟩ := he
      obtain rfl : y = y' := by omega
      obtain ⟨rfl, rfl⟩ := c.inv_of_eq c' (by rw [hj, hj']) he
      rfl

/-- **P3, final shift.** The result and the pop column determine the state before the final shift. -/
theorem final_leftUnique {x0 : ℕ} {s s' : St} {G G' : Grid} {a a' : ℕ} (I : MarkInv n x0 s)
    (I' : MarkInv n x0 s') (h : Final n s G a) (h' : Final n s' G' a') (hG : G = G') (ha : a = a') : s = s' := by
  cases h with
  | @fin g x y x1 hnb hs hc =>
    cases h' with
    | @fin g' x' y' x1' hnb' hs' hc' =>
      subst ha
      have c := I.ctx hnb hs
      have c' := I'.ctx hnb' hs'
      obtain rfl := c.x1_eq_of_final c' hc hc' hG
      obtain ⟨rfl, rfl⟩ := c.inv_of_eq c' (by rw [hc, hc']) hG
      rfl

/-- States after the start lie strictly below the start row. -/
theorem reach_row {g0 : Grid} {x0 y0 : ℕ} (fb : FBPD n g0) (hst : Start n g0 x0 y0) {s : St}
    (h : ReflTransGen (Micro n) (g0, x0, y0) s) : s = (g0, x0, y0) ∨ x0 < s.2.1 := by
  have I0 := hst.inv fb
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c hb hbc ih =>
    right
    have Ib := I0.star hb
    cases hbc with
    | @slide g x y hbl hne =>
      rcases ih with he | hlt
      · simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2, h3⟩ := he
        subst h1; subst h2; subst h3
        have hy := I0.hy; have hyn := I0.yn
        simp only at hy hyn
        exact (hst.right (y + 1) (by omega) (by omega) (by omega) hbl).elim
      · exact hlt
    | @hop g x y hbl hxy => have h1 := Ib.hy; dsimp only at h1 ⊢; omega
    | @move g x y x1 hnb hs hj => have h1 := Ib.hx; have h2 := hs.hxx1; dsimp only at h1 ⊢; omega

theorem succ_row {g0 : Grid} {x0 y0 : ℕ} (fb : FBPD n g0) (hst : Start n g0 x0 y0) {b c : St}
    (hb : ReflTransGen (Micro n) (g0, x0, y0) b) (hbc : Micro n b c) : x0 < c.2.1 := by
  have Ib := (hst.inv fb).star hb
  cases hbc with
  | @slide g x y hbl hne =>
    rcases reach_row fb hst hb with he | hlt
    · simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst h1; subst h2; subst h3
      have hy := (hst.inv fb).hy; have hyn := (hst.inv fb).yn
      dsimp only at hy hyn
      exact (hst.right (y + 1) (by omega) (by omega) (by omega) hbl).elim
    · exact hlt
  | @hop g x y hbl hxy => have h1 := Ib.hy; dsimp only at h1 ⊢; omega
  | @move g x y x1 hnb hs hj => have h1 := Ib.hx; have h2 := hs.hxx1; dsimp only at h1 ⊢; omega

/-- **P3, backward walk.** Two runs from starts in the same row that reach the same state started at the same
grid and mark. -/
theorem back_unique {g0 g0' : Grid} {x0 y0 y0' : ℕ} (fb : FBPD n g0) (fb' : FBPD n g0')
    (hst : Start n g0 x0 y0) (hst' : Start n g0' x0 y0') {s : St}
    (h : ReflTransGen (Micro n) (g0, x0, y0) s) (h' : ReflTransGen (Micro n) (g0', x0, y0') s) :
    g0 = g0' ∧ y0 = y0' := by
  induction h with
  | refl =>
    rcases ReflTransGen.cases_tail h' with he | ⟨b', hb', hbc'⟩
    · simp only [Prod.mk.injEq] at he; exact ⟨he.1, he.2.2⟩
    · have := succ_row fb' hst' hb' hbc'; simp at this
  | @tail b c hb hbc ih =>
    rcases ReflTransGen.cases_tail h' with he | ⟨b', hb', hbc'⟩
    · have := succ_row fb hst hb hbc; rw [he] at this; simp at this
    · have Ib := (hst.inv fb).star hb
      have Ib' := (hst'.inv fb').star hb'
      obtain rfl := micro_leftUnique Ib Ib' hbc hbc' rfl
      exact ih hb'

/-- **P3.** A step is determined by its result, pop column and start row. -/
theorem nabla_inj {g g' G : Grid} {a x0 : ℕ} (fb : FBPD n g) (fb' : FBPD n g')
    (h : Nabla n g G a x0) (h' : Nabla n g' G a x0) : g = g' := by
  obtain ⟨y0, s, hst, hr, hf⟩ := h
  obtain ⟨y0', s', hst', hr', hf'⟩ := h'
  have I := (hst.inv fb).star hr
  have I' := (hst'.inv fb').star hr'
  obtain rfl := final_leftUnique I I' hf hf' rfl rfl
  exact (back_unique fb fb' hst hst' hr hr').1

/-- The start row is determined by `r`, since it is odd. -/
theorem x0_eq_of_rOf {x0 x0' : ℕ} (h1 : x0 % 2 = 1) (h2 : x0' % 2 = 1) (h : rOf x0 = rOf x0') : x0 = x0' := by
  unfold rOf at h; omega

/-- **Injectivity.** The list of pops determines the grid. -/
theorem pops_inj {g g' : Grid} {L L' : List (ℕ × ℕ)} (h : Pops n g L) (h' : Pops n g' L') (hL : L = L')
    (fb : FBPD n g) (fb' : FBPD n g') (hN : Normal n g) (hN' : Normal n g') : g = g' := by
  induction h generalizing g' L' with
  | @done g hno =>
    cases h' with
    | @done _ hno' =>
      funext i j
      by_cases hb : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n
      · rw [all_block fb hno i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2, all_block fb' hno' i j hb.1 hb.2.1 hb.2.2.1 hb.2.2.2]
      · rw [hN i j hb, hN' i j hb]
    | step => simp at hL
  | @step g g1 a x0 L hNab hL1 ih =>
    cases h' with
    | done => simp at hL
    | @step _ g1' a' x0' L1' hNab' hL1' =>
      simp only [List.cons.injEq, Prod.mk.injEq] at hL
      obtain ⟨⟨rfl, hr⟩, hLL⟩ := hL
      obtain ⟨fb1, N1, odd1, -⟩ := nabla_spec fb hN hNab
      obtain ⟨fb1', N1', odd1', -⟩ := nabla_spec fb' hN' hNab'
      obtain rfl := x0_eq_of_rOf odd1 odd1' hr
      obtain rfl := ih hL1' hLL fb1 fb1' N1 N1'
      exact nabla_inj fb fb' hNab hNab'

end

end SymplecticBPD
