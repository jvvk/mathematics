import LeanProofs.SymplecticBPD.P2

/-!
# The runs of a step (for O2)

`PROOF_O2.md`, Set-up and K1. A step records, for each shift at a mark `(x_i, y_i)` with stop row `x_i'`, the
*run* `(x_i, y_i, x_i')`: the cells `(z, y_i)`, `x_i ≤ z ≤ x_i'`, which the new vertical of the shifted pipe
occupies. The final shift at `(x_t, a)` gives the final run `(x_t, a, n)`.

`Tr s RL g' a` is a step from state `s` with run list `RL`, result `g'` and pop `a` (the transition system of
`Step.lean` with the shifts recorded). `tr_spec` proves, by induction along the step:

* the last run is the final one, in column `a`;
* consecutive runs: the column increases, and the next run starts in the stop row (the mark slid along it without
  passing the diagonal) or one row higher (after a hop, which happens left of the diagonal);
* a stop row is never in the shift column or the next one (`x1_ne`);
* **K1**: in the result, every run cell is non-blank, and every inner cell (and every cell of the final run below its
  top) is `|` or `+`;
* a frame: cells left of the mark column, or above the lowest row the step can still reach, keep their tiles.
-/

open Relation

namespace SymplecticBPD

/-- A step from a state, with its runs `(top, column, bottom)` recorded. -/
inductive Tr (n : ℕ) : St → List (ℕ × ℕ × ℕ) → Grid → ℕ → Prop
  | fin {g : Grid} {x y x1 : ℕ} : g x (y + 1) ≠ .blank → GoodSetup n g x y x1 → g x1 (y + 1) = .cross →
      Tr n (g, x, y) [(x, y, n)] (symShift g x y x1) y
  | slide {g : Grid} {x y : ℕ} {RL : List (ℕ × ℕ × ℕ)} {g' : Grid} {a : ℕ} :
      g x (y + 1) = .blank → x ≠ y + 1 → Tr n (g, x, y + 1) RL g' a → Tr n (g, x, y) RL g' a
  | hop {g : Grid} {x y : ℕ} {RL : List (ℕ × ℕ × ℕ)} {g' : Grid} {a : ℕ} :
      g x (y + 1) = .blank → x = y + 1 → Tr n (g, y, y + 1) RL g' a → Tr n (g, x, y) RL g' a
  | move {g : Grid} {x y x1 : ℕ} {RL : List (ℕ × ℕ × ℕ)} {g' : Grid} {a : ℕ} :
      g x (y + 1) ≠ .blank → GoodSetup n g x y x1 → g x1 (y + 1) = .j →
      Tr n (symShift g x y x1, x1, y + 1) RL g' a → Tr n (g, x, y) ((x, y, x1) :: RL) g' a

theorem tr_of_star {n : ℕ} {s t : St} {g' : Grid} {a : ℕ} (h : ReflTransGen (Micro n) s t) (hf : Final n t g' a) :
    ∃ RL, Tr n s RL g' a := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    cases hf with
    | fin hnb hs hc => exact ⟨_, Tr.fin hnb hs hc⟩
  | head hst _ ih =>
    obtain ⟨RL, hRL⟩ := ih
    cases hst with
    | slide hb hne => exact ⟨RL, Tr.slide hb hne hRL⟩
    | hop hb hxy => exact ⟨RL, Tr.hop hb hxy hRL⟩
    | move hnb hs hj => exact ⟨_, Tr.move hnb hs hj hRL⟩

/-- Top row, column and bottom row of run `i`. -/
def tp (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (RL.getD i (0, 0, 0)).1
def cl (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (RL.getD i (0, 0, 0)).2.1
def bt (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (RL.getD i (0, 0, 0)).2.2

@[simp] theorem tp_zero (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) : tp (r :: RL) 0 = r.1 := rfl
@[simp] theorem cl_zero (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) : cl (r :: RL) 0 = r.2.1 := rfl
@[simp] theorem bt_zero (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) : bt (r :: RL) 0 = r.2.2 := rfl
@[simp] theorem tp_succ (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : tp (r :: RL) (i + 1) = tp RL i := rfl
@[simp] theorem cl_succ (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : cl (r :: RL) (i + 1) = cl RL i := rfl
@[simp] theorem bt_succ (r : ℕ × ℕ × ℕ) (RL : List (ℕ × ℕ × ℕ)) (i : ℕ) : bt (r :: RL) (i + 1) = bt RL i := rfl

/-- `|` or `+`. -/
def VC (t : Tile) : Prop := t = .vert ∨ t = .cross

theorem VC.ne_blank {t : Tile} (h : VC t) : t ≠ .blank := by rcases h with h | h <;> rw [h] <;> simp

/-! ## The shape of a run right after its shift -/

namespace ShiftCtx
variable {n : ℕ} {g : Grid} {x y x1 : ℕ} (c : ShiftCtx n g x y x1)
include c

theorem run_top : symShift g x y x1 x y = .r := by
  rw [c.symShift_eq, c.h_R ⟨le_rfl, c.hs.hxx1.le, Or.inl rfl⟩ (by have := c.hxy; have := c.hxy1; omega),
    colMove_x_y]

theorem run_mid {z : ℕ} (h1 : x < z) (h2 : z < x1) : VC (symShift g x y x1 z y) := by
  rw [c.symShift_eq]
  by_cases hd : Ov x y x1 ∧ (z = y ∨ z = y + 1)
  · obtain ⟨hov, hz⟩ := hd
    rcases c.h_diag hov with ⟨a, -, b, -⟩ | ⟨a, -, b, -⟩ <;> rcases hz with rfl | rfl <;>
      first | (rw [a]; simp [VC]) | (rw [b]; simp [VC])
  · rw [c.h_R ⟨h1.le, h2.le, Or.inl rfl⟩ hd, colMove_mid_y h1 h2]
    unfold VC; split_ifs <;> simp

theorem run_bot_j (hj : g x1 (y + 1) = .j) : symShift g x y x1 x1 y ≠ .blank := c.left_of_landing hj

theorem run_bot_final (hc : g x1 (y + 1) = .cross) : VC (symShift g x y x1 x1 y) := by
  have hne := c.x1_ne
  rw [c.symShift_eq, c.h_R ⟨c.hs.hxx1.le, le_rfl, Or.inl rfl⟩ (by omega), colMove_x1_y c.hs.hxx1,
    c.hs.r_of_cross hc]
  left; rfl

theorem run_below_final (hc : g x1 (y + 1) = .cross) {z : ℕ} (h1 : x1 < z) (h2 : z ≤ n) :
    VC (symShift g x y x1 z y) := by
  have hxx1 := c.hs.hxx1
  rw [c.out (by unfold inR; omega) (by
    unfold inR
    rintro ⟨a1, a2, a3⟩
    have hov : Ov x y x1 := by unfold Ov; omega
    have := (c.D hov).2.1; omega)]
  exact (c.hs.below hc z h1 h2).1

/-- A single shift changes only cells of its rectangle and its mirror. -/
theorem frame1 {z k lo : ℕ} (hlo : lo ≤ x) (h1 : k < y ∨ z < lo) (h2 : z < y ∨ k < lo) :
    symShift g x y x1 z k = g z k :=
  c.out (by unfold inR; omega) (by unfold inR; omega)

end ShiftCtx

/-! ## The specification of a step with its runs -/

/-- The lowest row a step from mark `(X, Y)` can still put a mark in. -/
def lowRow (X Y : ℕ) : ℕ := if X < Y then X else X - 1

/-- Everything `tr_spec` proves about a step from state `(C, X, Y)` with runs `RL` and result `g'`. -/
structure TrSpec (n : ℕ) (C : Grid) (X Y : ℕ) (RL : List (ℕ × ℕ × ℕ)) (g' : Grid) (a : ℕ) : Prop where
  pos : 0 < RL.length
  last_cl : cl RL (RL.length - 1) = a
  last_bt : bt RL (RL.length - 1) = n
  last_tp : tp RL (RL.length - 1) ≤ n
  run : ∀ i, i + 1 < RL.length → tp RL i < bt RL i ∧ bt RL i ≤ n ∧ bt RL i ≠ cl RL i ∧ bt RL i ≠ cl RL i + 1
  next : ∀ i, i + 1 < RL.length → cl RL i < cl RL (i + 1) ∧
    ((tp RL (i + 1) = bt RL i ∧ (bt RL i ≤ cl RL i ∨ cl RL (i + 1) < bt RL i)) ∨
     (tp RL (i + 1) + 1 = bt RL i ∧ cl RL i + 2 ≤ bt RL i ∧ bt RL i ≤ cl RL (i + 1)))
  first : Y ≤ cl RL 0 ∧ ((tp RL 0 = X ∧ (X < Y ∨ cl RL 0 < X)) ∨
    (tp RL 0 + 1 = X ∧ Y + 1 ≤ X ∧ X ≤ cl RL 0))
  low : ∀ i, i < RL.length → lowRow X Y ≤ tp RL i ∧ Y ≤ cl RL i
  top : ∀ i, i < RL.length → g' (tp RL i) (cl RL i) = .r
  nb : ∀ i, i < RL.length → ∀ z, tp RL i ≤ z → z ≤ bt RL i → g' z (cl RL i) ≠ .blank
  vc : ∀ i, i < RL.length → ∀ z, tp RL i < z → (z < bt RL i ∨ (i + 1 = RL.length ∧ z = bt RL i)) →
    VC (g' z (cl RL i))
  frame : ∀ z k, (k < Y ∨ z < lowRow X Y) → (z < Y ∨ k < lowRow X Y) → g' z k = C z k

section
variable {n : ℕ}

theorem tr_spec {x0 : ℕ} {s : St} {RL : List (ℕ × ℕ × ℕ)} {g' : Grid} {a : ℕ} (h : Tr n s RL g' a)
    (I : MarkInv n x0 s) : TrSpec n s.1 s.2.1 s.2.2 RL g' a := by
  induction h with
  | @fin g x y x1 hnb hs hc =>
    have c := I.ctx hnb hs
    have hxy := I.offd; have hyn := I.yn; have hxn := I.hxn
    simp only at hxy hyn hxn
    have hxx1 := hs.hxx1; have hx1n := hs.hx1n
    have hlo : lowRow x y ≤ x := by unfold lowRow; split_ifs <;> omega
    show TrSpec n g x y [(x, y, n)] (symShift g x y x1) y
    refine ⟨by simp, rfl, rfl, by show x ≤ n; omega, by simp, by simp,
      ⟨le_rfl, Or.inl ⟨rfl, by show x < y ∨ y < x; omega⟩⟩, ?_, ?_, ?_, ?_, fun z k h1 h2 => c.frame1 hlo h1 h2⟩
    · intro i hi; simp at hi; subst hi; simp [tp, cl, hlo]
    · intro i hi; simp at hi; subst hi; exact c.run_top
    · intro i hi z h1 h2
      simp at hi; subst hi
      simp only [tp, cl, bt, List.getD_cons_zero] at h1 h2 ⊢
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [c.run_top]; simp
      rcases Nat.lt_trichotomy z x1 with h3 | rfl | h3
      · exact (c.run_mid h1 h3).ne_blank
      · exact (c.run_bot_final hc).ne_blank
      · exact (c.run_below_final hc h3 h2).ne_blank
    · intro i hi z h1 h2
      simp at hi; subst hi
      simp only [tp, cl, bt, List.getD_cons_zero, List.length_singleton] at h1 h2 ⊢
      have h2' : z ≤ n := by omega
      rcases Nat.lt_trichotomy z x1 with h3 | rfl | h3
      · exact c.run_mid h1 h3
      · exact c.run_bot_final hc
      · exact c.run_below_final hc h3 h2'
  | @slide g x y RL g' a hb hne _ ih =>
    have I' := I.micro (Micro.slide hb hne)
    have S := ih I'
    simp only at S ⊢
    have hxy := I.offd; simp only at hxy
    have hlo : lowRow x (y + 1) = lowRow x y := by unfold lowRow; split_ifs <;> omega
    refine ⟨S.pos, S.last_cl, S.last_bt, S.last_tp, S.run, S.next, ?_, fun i hi => ?_, S.top, S.nb, S.vc,
      fun z k h1 h2 => S.frame z k (by rw [hlo]; omega) (by rw [hlo]; omega)⟩
    · obtain ⟨f1, f2⟩ := S.first
      refine ⟨by omega, ?_⟩
      rcases f2 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
      · exact Or.inl ⟨a1, by omega⟩
      · exact Or.inr ⟨a1, by omega, a3⟩
    · have := S.low i hi; rw [hlo] at this; exact ⟨this.1, by omega⟩
  | @hop g x y RL g' a hb hxy _ ih =>
    have I' := I.micro (Micro.hop hb hxy)
    have S := ih I'
    simp only at S ⊢
    subst hxy
    have hlo1 : lowRow y (y + 1) = y := by unfold lowRow; simp
    have hlo2 : lowRow (y + 1) y = y := by unfold lowRow; simp
    refine ⟨S.pos, S.last_cl, S.last_bt, S.last_tp, S.run, S.next, ?_, fun i hi => ?_, S.top, S.nb, S.vc,
      fun z k h1 h2 => S.frame z k (by rw [hlo1]; rw [hlo2] at h1; omega) (by rw [hlo1]; rw [hlo2] at h2; omega)⟩
    · obtain ⟨f1, f2⟩ := S.first
      refine ⟨by omega, Or.inr ?_⟩
      rcases f2 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
      · exact ⟨by omega, by omega, by omega⟩
      · omega
    · have := S.low i hi; rw [hlo1] at this; rw [hlo2]; exact ⟨this.1, by omega⟩
  | @move g x y x1 RL g' a hnb hs hj _ ih =>
    have c := I.ctx hnb hs
    have I' := I.micro (Micro.move hnb hs hj)
    have S := ih I'
    simp only at S ⊢
    have hxy := I.offd; have hyn := I.yn; have hxn := I.hxn
    simp only at hxy hyn hxn
    have hxx1 := hs.hxx1; have hx1n := hs.hx1n
    have hne := c.x1_ne
    have hlo : lowRow x y ≤ x := by unfold lowRow; split_ifs <;> omega
    have hlo1 : x ≤ lowRow x1 (y + 1) := by unfold lowRow; split_ifs <;> omega
    -- cells of the new run survive the rest of the step
    have keep : ∀ z, x ≤ z → z ≤ x1 → g' z y = symShift g x y x1 z y := by
      intro z h1 h2
      refine S.frame z y (Or.inl (by omega)) ?_
      unfold lowRow; split_ifs <;> omega
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := S.pos
      obtain ⟨m, hm⟩ : ∃ m, RL.length = m + 1 := ⟨RL.length - 1, by omega⟩
      have := S.last_cl; rw [hm] at this; simp only [List.length_cons, hm]; simpa using this
    · have := S.pos
      obtain ⟨m, hm⟩ : ∃ m, RL.length = m + 1 := ⟨RL.length - 1, by omega⟩
      have := S.last_bt; rw [hm] at this; simp only [List.length_cons, hm]; simpa using this
    · have := S.pos
      obtain ⟨m, hm⟩ : ∃ m, RL.length = m + 1 := ⟨RL.length - 1, by omega⟩
      have := S.last_tp; rw [hm] at this; simp only [List.length_cons, hm]; simpa using this
    · intro i hi
      rcases i with _ | i
      · simp only [tp_zero, bt_zero, cl_zero]; exact ⟨hxx1, hx1n, hne.1, hne.2⟩
      · simp only [tp_succ, bt_succ, cl_succ]; exact S.run i (by simpa using hi)
    · intro i hi
      rcases i with _ | i
      · simp only [bt_zero, cl_zero, tp_succ, cl_succ, zero_add]
        obtain ⟨f1, f2⟩ := S.first
        refine ⟨by omega, ?_⟩
        rcases f2 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, by omega⟩
        · exact Or.inr ⟨a1, by omega, a3⟩
      · simp only [tp_succ, bt_succ, cl_succ]; exact S.next i (by simpa using hi)
    · show y ≤ y ∧ ((x = x ∧ (x < y ∨ y < x)) ∨ (x + 1 = x ∧ y + 1 ≤ x ∧ x ≤ y))
      exact ⟨le_rfl, Or.inl ⟨rfl, by omega⟩⟩
    · intro i hi
      rcases i with _ | i
      · simp only [tp_zero, cl_zero]; exact ⟨hlo, le_rfl⟩
      · simp only [tp_succ, cl_succ]
        have := S.low i (by simpa using hi); exact ⟨by omega, by omega⟩
    · intro i hi
      rcases i with _ | i
      · simp only [tp_zero, cl_zero]; rw [keep x le_rfl hxx1.le]; exact c.run_top
      · simp only [tp_succ, cl_succ]; exact S.top i (by simpa using hi)
    · intro i hi z h1 h2
      rcases i with _ | i
      · simp only [tp_zero, bt_zero, cl_zero] at h1 h2 ⊢
        rw [keep z h1 h2]
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [c.run_top]; simp
        rcases Nat.eq_or_lt_of_le h2 with rfl | h2
        · exact c.run_bot_j hj
        · exact (c.run_mid h1 h2).ne_blank
      · simp only [tp_succ, bt_succ, cl_succ] at h1 h2 ⊢; exact S.nb i (by simpa using hi) z h1 h2
    · intro i hi z h1 h2
      rcases i with _ | i
      · simp only [tp_zero, bt_zero, cl_zero, List.length_cons] at h1 h2 ⊢
        have hz : z < x1 := by have := S.pos; omega
        rw [keep z h1.le hz.le]
        exact c.run_mid h1 hz
      · simp only [tp_succ, bt_succ, cl_succ, List.length_cons] at h1 h2 ⊢
        exact S.vc i (by simpa using hi) z h1 (by omega)
    · intro z k h1 h2
      rw [S.frame z k (by omega) (by omega), c.frame1 hlo h1 h2]

end

end SymplecticBPD
