import LeanProofs.SymplecticBPD.Sync
import Mathlib.Logic.Relation

/-!
# One step of Pang's `∇^fpf`

Pang's Definition 5.2.2 as a transition system on states `(B, x, y)` (grid and mark). From a mark `(x, y)`:

* if `(x, y+1)` is blank and off the diagonal, slide to `(x, y+1)`;
* if `(x, y+1)` is blank and on the diagonal (`x = y + 1`), hop to `(y, y+1)`;
* otherwise apply `SymmetricShift(B, x, y)` with stop row `x1`: if `(x1, y+1)` held a `j` (the pipe `p` is not
  `y+1`), continue from `(x1, y+1)`; if it held the cross of pipes `y`, `y+1`, the step ends with pop `y`.

The step starts at the rightmost off-diagonal blank of the first row that has one (`Start`).

Main results: along a step every state is a reduced symmetric BPD of a fixed-point-free involution with an
off-diagonal blank mark (`MarkInv`, using Lemma C and the sync lemma); a step always ends (`exists_final`); it is
deterministic (`nabla_unique`); and it lowers the inversion count by two (`final_spec`).
-/

open Relation

namespace SymplecticBPD

/-- A state: grid and mark. -/
abbrev St := Grid × ℕ × ℕ

/-- The non-final moves of the loop. -/
inductive Micro (n : ℕ) : St → St → Prop
  | slide {g : Grid} {x y : ℕ} : g x (y + 1) = .blank → x ≠ y + 1 → Micro n (g, x, y) (g, x, y + 1)
  | hop {g : Grid} {x y : ℕ} : g x (y + 1) = .blank → x = y + 1 → Micro n (g, x, y) (g, y, y + 1)
  | move {g : Grid} {x y x1 : ℕ} : g x (y + 1) ≠ .blank → GoodSetup n g x y x1 → g x1 (y + 1) = .j →
      Micro n (g, x, y) (symShift g x y x1, x1, y + 1)

/-- The final shift, with its pop column. -/
inductive Final (n : ℕ) : St → Grid → ℕ → Prop
  | fin {g : Grid} {x y x1 : ℕ} : g x (y + 1) ≠ .blank → GoodSetup n g x y x1 → g x1 (y + 1) = .cross →
      Final n (g, x, y) (symShift g x y x1) y

/-- A reduced symmetric BPD of a fixed-point-free involution. -/
structure FBPD (n : ℕ) (g : Grid) : Prop where
  hg : IsBPD n g
  hsym : Symm g
  hf : FPF n g
  hred : Reduced n g

/-- `g` has an off-diagonal blank in row `i`. -/
def RowBlank (n : ℕ) (g : Grid) (i : ℕ) : Prop := ∃ j, 1 ≤ j ∧ j ≤ n ∧ j ≠ i ∧ g i j = .blank

/-- The start of a step: `x0` is the first row with an off-diagonal blank, `y0` the rightmost one in it. -/
structure Start (n : ℕ) (g : Grid) (x0 y0 : ℕ) : Prop where
  hx0 : 1 ≤ x0
  hx0n : x0 ≤ n
  hy0 : 1 ≤ y0
  hy0n : y0 ≤ n
  offd : y0 ≠ x0
  blank : g x0 y0 = .blank
  first : ∀ i, 1 ≤ i → i < x0 → ¬ RowBlank n g i
  right : ∀ j, y0 < j → j ≤ n → j ≠ x0 → g x0 j ≠ .blank

/-- One step: `B ↦ ∇B` with pop column `a`, started in row `x0`. -/
def Nabla (n : ℕ) (g g' : Grid) (a x0 : ℕ) : Prop :=
  ∃ y0 s, Start n g x0 y0 ∧ ReflTransGen (Micro n) (g, x0, y0) s ∧ Final n s g' a

/-- The invariant along a step started in row `x0`. -/
structure MarkInv (n x0 : ℕ) (s : St) : Prop where
  fb : FBPD n s.1
  blank : s.1 s.2.1 s.2.2 = .blank
  hx0 : 1 ≤ x0
  hx : x0 ≤ s.2.1
  hxn : s.2.1 ≤ n
  hy : x0 + 1 ≤ s.2.2
  hyn : s.2.2 ≤ n
  offd : s.2.1 ≠ s.2.2

section
variable {n : ℕ}

theorem blank_lt_n {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hjn : j ≤ n)
    (hb : g i j = .blank) : j < n := by
  rcases Nat.lt_or_ge j n with h | h
  · exact h
  · obtain rfl : j = n := by omega
    have := hg.rightn i hi hin; rw [hb] at this; cases this

/-- **Lemma C.** A shift is never applied just below the diagonal: if `(x, y+1)` is not blank then `x ≠ y + 1`. -/
theorem lemmaC {g : Grid} (fb : FBPD n g) {x y : ℕ} (hy : 1 ≤ y) (hyn : y < n) (hb : g x y = .blank)
    (hnb : g x (y + 1) ≠ .blank) : x ≠ y + 1 := by
  rintro rfl
  have hl : (g (y + 1) (y + 1)).lft = false := by
    rw [← fb.hg.hmatch (y + 1) y (by omega) (by omega) hy hyn, hb]; rfl
  rcases lemmaB fb.hg fb.hsym fb.hf (i := y + 1) (by omega) (by omega) with h | ⟨h, _⟩
  · exact hnb h
  · rw [h] at hl; cases hl

theorem MarkInv.yn {x0 : ℕ} {s : St} (I : MarkInv n x0 s) : s.2.2 < n :=
  blank_lt_n I.fb.hg (by have := I.hx0; have := I.hx; omega) I.hxn I.hyn I.blank

/-- The sync context of a shift applied at an invariant state. -/
theorem MarkInv.ctx {x0 : ℕ} {g : Grid} {x y x1 : ℕ} (I : MarkInv n x0 (g, x, y))
    (hnb : g x (y + 1) ≠ .blank) (hs : GoodSetup n g x y x1) : ShiftCtx n g x y x1 :=
  ⟨I.fb.hg, I.fb.hsym, I.fb.hf, I.fb.hred, hs, I.offd,
    lemmaC I.fb (by have h1 := I.hy; have h2 := I.hx0; dsimp only at h1 h2; omega) I.yn I.blank hnb⟩

/-- The invariant is preserved by every non-final move. -/
theorem MarkInv.micro {x0 : ℕ} {s t : St} (I : MarkInv n x0 s) (h : Micro n s t) : MarkInv n x0 t := by
  have hyn := I.yn
  cases h with
  | @slide g x y hb hne =>
    obtain ⟨fb, hb0, hx0, hx, hxn, hy, hyn', hoff⟩ := I
    dsimp only at *
    have hlt := blank_lt_n fb.hg (by omega) hxn (by omega) hb
    refine ⟨fb, hb, hx0, ?_, ?_, ?_, ?_, hne⟩ <;> dsimp only <;> omega
  | @hop g x y hb hxy =>
    obtain ⟨fb, hb0, hx0, hx, hxn, hy, hyn', hoff⟩ := I
    dsimp only at *
    subst hxy
    have hb' : g y (y + 1) = .blank := by rw [fb.hsym.val, hb0]; rfl
    have hlt := blank_lt_n fb.hg (i := y) (by omega) (by omega) (by omega) hb'
    refine ⟨fb, hb', hx0, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  | @move g x y x1 hnb hs hj =>
    have c := I.ctx hnb hs
    obtain ⟨fb, hb0, hx0, hx, hxn, hy, hyn', hoff⟩ := I
    dsimp only at *
    obtain ⟨hr, hw⟩ := c.nonfinal hj
    have hb := c.nonfinal_blank hj
    have hx1 := hs.hxx1; have hx1n := hs.hx1n
    have hlt := blank_lt_n c.bpd (by omega) hx1n (by omega) hb
    refine ⟨⟨c.bpd, c.symm, c.fpf_of_w hw, hr⟩, hb, hx0, ?_, ?_, ?_, ?_, c.x1_ne.2⟩ <;> dsimp only <;> omega

theorem Micro.y_lt {s t : St} (h : Micro n s t) : s.2.2 < t.2.2 := by
  cases h <;> simp

theorem MarkInv.star {x0 : ℕ} {s t : St} (I : MarkInv n x0 s) (h : ReflTransGen (Micro n) s t) :
    MarkInv n x0 t := by
  induction h with
  | refl => exact I
  | tail _ hst ih => exact ih.micro hst

/-- From an invariant state the loop can always continue or end. -/
theorem MarkInv.progress {x0 : ℕ} {s : St} (I : MarkInv n x0 s) :
    (∃ t, Micro n s t) ∨ ∃ g' a, Final n s g' a := by
  obtain ⟨g, x, y⟩ := s
  by_cases hb : g x (y + 1) = .blank
  · left
    by_cases hxy : x = y + 1
    · exact ⟨_, Micro.hop hb hxy⟩
    · exact ⟨_, Micro.slide hb hxy⟩
  · have h1 := I.hx0; have h2 := I.hx; have h3 := I.hy; have h4 := I.hxn; have h5 := I.yn
    dsimp only at h1 h2 h3 h4 h5
    obtain ⟨x1, hs⟩ := exists_goodSetup I.fb.hg I.fb.hred (by omega) h4 (by omega) h5 I.blank hb
    rcases hs.j_or_cross with hj | hc
    · exact Or.inl ⟨_, Micro.move hb hs hj⟩
    · exact Or.inr ⟨_, _, Final.fin hb hs hc⟩

/-- **Termination.** Every invariant state leads to a final shift. -/
theorem exists_final {x0 : ℕ} : ∀ m (s : St), n - s.2.2 = m → MarkInv n x0 s →
    ∃ t g' a, ReflTransGen (Micro n) s t ∧ Final n t g' a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hm I
  rcases I.progress with ⟨t, ht⟩ | ⟨g', a, hf⟩
  · have hlt := ht.y_lt
    have := I.yn
    obtain ⟨u, g', a, hu, hf⟩ := ih (n - t.2.2) (by omega) t rfl (I.micro ht)
    exact ⟨u, g', a, ReflTransGen.head ht hu, hf⟩
  · exact ⟨s, g', a, ReflTransGen.refl, hf⟩

/-! ## Determinism -/

theorem micro_rightUnique : Relator.RightUnique (Micro n) := by
  intro s t t' h1 h2
  cases h1 with
  | slide hb hne => cases h2 with
    | slide => rfl
    | hop _ h => exact absurd h hne
    | move hnb => exact absurd hb hnb
  | hop hb hxy => cases h2 with
    | slide _ h => exact absurd hxy h
    | hop => rfl
    | move hnb => exact absurd hb hnb
  | move hnb hs hj => cases h2 with
    | slide hb => exact absurd hb hnb
    | hop hb => exact absurd hb hnb
    | move _ hs' _ => rw [hs.unique hs']

theorem final_not_micro {s t : St} {g' : Grid} {a : ℕ} (hf : Final n s g' a) (h : Micro n s t) : False := by
  cases hf with
  | fin hnb hs hc => cases h with
    | slide hb => exact hnb hb
    | hop hb => exact hnb hb
    | move _ hs' hj => rw [hs.unique hs', hj] at hc; cases hc

theorem final_unique {s : St} {g1 g2 : Grid} {a1 a2 : ℕ} (h1 : Final n s g1 a1) (h2 : Final n s g2 a2) :
    g1 = g2 ∧ a1 = a2 := by
  cases h1 with
  | fin _ hs _ => cases h2 with
    | fin _ hs' _ => rw [hs.unique hs']; exact ⟨rfl, rfl⟩

/-- Two final states reachable from the same state coincide. -/
theorem final_reach_unique {s t1 t2 : St} {g1 g2 : Grid} {a1 a2 : ℕ}
    (h1 : ReflTransGen (Micro n) s t1) (f1 : Final n t1 g1 a1)
    (h2 : ReflTransGen (Micro n) s t2) (f2 : Final n t2 g2 a2) : g1 = g2 ∧ a1 = a2 := by
  have key : ∀ {u v : St} {g : Grid} {a : ℕ}, ReflTransGen (Micro n) u v → Final n u g a → u = v := by
    intro u v g a h f
    rcases ReflTransGen.cases_head h with rfl | ⟨w, hw, _⟩
    · rfl
    · exact (final_not_micro f hw).elim
  rcases ReflTransGen.total_of_right_unique micro_rightUnique h1 h2 with h | h
  · obtain rfl := key h f1; exact final_unique f1 f2
  · obtain rfl := key h f2; exact final_unique f1 f2

theorem Start.unique {g : Grid} {x0 y0 x0' y0' : ℕ} (h1 : Start n g x0 y0) (h2 : Start n g x0' y0') :
    x0 = x0' ∧ y0 = y0' := by
  have hx : x0 = x0' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact h2.first x0 h1.hx0 h ⟨y0, h1.hy0, h1.hy0n, h1.offd, h1.blank⟩
    · exact h1.first x0' h2.hx0 h ⟨y0', h2.hy0, h2.hy0n, h2.offd, h2.blank⟩
  subst hx
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact h1.right y0' h h2.hy0n h2.offd h2.blank
  · exact h2.right y0 h h1.hy0n h1.offd h1.blank

/-- `∇^fpf` is a function: the result, pop column and start row are determined. -/
theorem nabla_unique {g g1 g2 : Grid} {a1 a2 x1 x2 : ℕ} (h1 : Nabla n g g1 a1 x1) (h2 : Nabla n g g2 a2 x2) :
    g1 = g2 ∧ a1 = a2 ∧ x1 = x2 := by
  obtain ⟨y1, s1, st1, r1, f1⟩ := h1
  obtain ⟨y2, s2, st2, r2, f2⟩ := h2
  obtain ⟨rfl, rfl⟩ := st1.unique st2
  obtain ⟨h, h'⟩ := final_reach_unique r1 f1 r2 f2
  exact ⟨h, h', rfl⟩

/-! ## The start state -/

theorem Start.inv {g : Grid} {x0 y0 : ℕ} (fb : FBPD n g) (h : Start n g x0 y0) : MarkInv n x0 (g, x0, y0) := by
  have hy : x0 < y0 := by
    by_contra hc
    have hlt : y0 < x0 := by have := h.offd; omega
    refine h.first y0 h.hy0 hlt ⟨x0, h.hx0, h.hx0n, by omega, ?_⟩
    rw [fb.hsym.val, h.blank]; rfl
  have := h.hx0n; have := h.hy0n
  refine ⟨fb, h.blank, h.hx0, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- A grid with an off-diagonal blank has a start. -/
theorem exists_start {g : Grid} (hex : ∃ i, 1 ≤ i ∧ i ≤ n ∧ RowBlank n g i) : ∃ x0 y0, Start n g x0 y0 := by
  classical
  let P : ℕ → Prop := fun i => 1 ≤ i ∧ i ≤ n ∧ RowBlank n g i
  have hP : ∃ i, P i := hex
  let x0 := Nat.find hP
  have hx0 : P x0 := Nat.find_spec hP
  have hmin : ∀ i, i < x0 → ¬ P i := fun i hi => Nat.find_min hP hi
  obtain ⟨hx1, hxn, j, hj1, hjn, hjx, hjb⟩ := hx0
  let Q : ℕ → Prop := fun j => 1 ≤ j ∧ j ≠ x0 ∧ g x0 j = .blank
  have hQ : Q j := ⟨hj1, hjx, hjb⟩
  let y0 := Nat.findGreatest Q n
  have hy0 : Q y0 := Nat.findGreatest_spec (P := Q) hjn hQ
  have hy0n : y0 ≤ n := Nat.findGreatest_le n
  refine ⟨x0, y0, hx1, hxn, hy0.1, hy0n, hy0.2.1, hy0.2.2, ?_, ?_⟩
  · intro i hi1 hi hb
    exact hmin i hi ⟨hi1, by omega, hb⟩
  · intro k hk hkn hkx hkb
    have := Nat.findGreatest_is_greatest (P := Q) hk hkn
    exact this ⟨by omega, hkx, hkb⟩

/-- What a final shift does: a reduced symmetric BPD of `s_a z s_a`, with two inversions fewer. -/
theorem final_spec {x0 : ℕ} {s : St} {g' : Grid} {a : ℕ} (I : MarkInv n x0 s) (hf : Final n s g' a) :
    FBPD n g' ∧ a = s.2.2 ∧ 1 ≤ a ∧ a < n ∧
      (∀ i, 1 ≤ i → i ≤ n → w n g' i = Equiv.swap a (a + 1) (w n s.1 (Equiv.swap a (a + 1) i))) ∧
      w n s.1 (a + 1) < w n s.1 a ∧ inv n g' + 2 = inv n s.1 := by
  cases hf with
  | fin hnb hs hc =>
    rename_i g x x1
    dsimp only
    have c := I.ctx hnb hs
    obtain ⟨hr, hw, hlt, hinv⟩ := c.final hc
    have hfpf : FPF n (symShift g x a x1) := by
      intro i h1 h2 he
      have hy1 := hs.hy
      have hyn := hs.hyn
      have hsi : 1 ≤ Equiv.swap a (a + 1) i ∧ Equiv.swap a (a + 1) i ≤ n := by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      rw [hw i h1 h2] at he
      have he' := congrArg (Equiv.swap a (a + 1)) he
      rw [Equiv.swap_apply_self] at he'
      exact c.hf _ hsi.1 hsi.2 he'
    exact ⟨⟨c.bpd, c.symm, hfpf, hr⟩, rfl, hs.hy, hs.hyn, hw, hlt, hinv⟩

end

end SymplecticBPD
