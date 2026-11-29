import LeanProofs.Prism.PropL

/-!
# Stanley EC1 supplement 4.7(b): the prism digraph and its lift (towards Lemma 1, "which cycles matter")

Vertices of the prism are `(i, b)` with `b = false` the top vertex `u_i` and `b = true` the bottom vertex `v_i`. Rung `i`
is `U` (`r i = true`, `v_i → u_i`) or `D`; the edge of gap `i` on level `b` is forward iff `lev (g i) b`.

Unrolling the cycle of columns gives the infinite ladder on `ℤ × Bool`, oriented periodically (`larc`). A closed walk
in the prism lifts to a walk in the ladder ending `k` periods to the right of its start (`lift_closed`).

`no_lifted_cycle` is the paper's "a directed cycle that does not wind forces a directed square": if the ladder had a
closed walk, look at its leftmost column. Both of its vertices lie on the walk, the rung there is (say) `U`, and the
walk leaves the top to the right and enters the bottom from the right, so the gap is `FB`. A square-free orientation
then forces the next rung to be `U` as well, and the same picture repeats one column further right, for ever: but the
walk is finite.
-/

namespace Prism

open Relation

variable {n : ℕ}

/-- Is the edge of gap `gp` on level `b` forward? -/
def lev (gp : Bool × Bool) : Bool → Bool
  | false => gp.1
  | true => gp.2

/-- The arcs of the prism. -/
def parc (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (x y : Fin n × Bool) : Prop :=
  (x.1 = y.1 ∧ ((r x.1 = true ∧ x.2 = true ∧ y.2 = false) ∨ (r x.1 = false ∧ x.2 = false ∧ y.2 = true))) ∨
  (y.1 = nxt hn x.1 ∧ x.2 = y.2 ∧ lev (g x.1) x.2 = true) ∨
  (x.1 = nxt hn y.1 ∧ x.2 = y.2 ∧ lev (g y.1) y.2 = false)

/-- An acyclic orientation: no directed closed walk. -/
def Acyclic (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) : Prop :=
  ∀ v, ¬ TransGen (parc hn r g) v v

/-! ### Columns of the lift -/

/-- The prism column under ladder column `c`. -/
def toFin (hn : 0 < n) (c : ℤ) : Fin n :=
  ⟨(c % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg c (show (n : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos c (show (0 : ℤ) < n by omega)
    omega⟩

lemma toFin_val (hn : 0 < n) (c : ℤ) : ((toFin hn c).val : ℤ) = c % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma toFin_eq_iff (hn : 0 < n) (c d : ℤ) : toFin hn c = toFin hn d ↔ c % n = d % n := by
  rw [Fin.ext_iff, ← toFin_val hn c, ← toFin_val hn d]; exact Nat.cast_inj.symm

lemma toFin_succ (hn : 0 < n) (c : ℤ) : toFin hn (c + 1) = nxt hn (toFin hn c) := by
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  rw [toFin_val]
  simp only [nxt]
  push_cast
  rw [toFin_val, Int.emod_add_emod]

lemma toFin_add_mul (hn : 0 < n) (c k : ℤ) : toFin hn (c + k * n) = toFin hn c := by
  rw [toFin_eq_iff, Int.add_mul_emod_self_right]

lemma toFin_coe (hn : 0 < n) (i : Fin n) : toFin hn (i.val : ℤ) = i := by
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  rw [toFin_val]
  exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)

lemma nxt_inj (hn : 0 < n) {a b : Fin n} (h : nxt hn a = nxt hn b) : a = b := by
  rw [← prv_nxt hn a, h, prv_nxt]

/-! ### The ladder -/

/-- The arcs of the ladder, oriented periodically. -/
def larc (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (x y : ℤ × Bool) : Prop :=
  (x.1 = y.1 ∧ ((r (toFin hn x.1) = true ∧ x.2 = true ∧ y.2 = false) ∨
      (r (toFin hn x.1) = false ∧ x.2 = false ∧ y.2 = true))) ∨
  (y.1 = x.1 + 1 ∧ x.2 = y.2 ∧ lev (g (toFin hn x.1)) x.2 = true) ∨
  (x.1 = y.1 + 1 ∧ x.2 = y.2 ∧ lev (g (toFin hn y.1)) y.2 = false)

/-- The prism vertex under a ladder vertex. -/
def proj (hn : 0 < n) (x : ℤ × Bool) : Fin n × Bool := (toFin hn x.1, x.2)

variable {hn : 0 < n} {r : Fin n → Bool} {g : Fin n → Bool × Bool}

lemma lift_step {x : ℤ × Bool} {w : Fin n × Bool} (h : parc hn r g (proj hn x) w) :
    ∃ y, larc hn r g x y ∧ proj hn y = w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨(x.1, w.2), Or.inl ⟨rfl, h2⟩, Prod.ext h1 rfl⟩
  · refine ⟨(x.1 + 1, w.2), Or.inr (Or.inl ⟨rfl, h2, h3⟩), Prod.ext ?_ rfl⟩
    simp only [proj]; rw [toFin_succ]; exact h1.symm
  · refine ⟨(x.1 - 1, w.2), Or.inr (Or.inr ⟨by ring, h2, ?_⟩), Prod.ext ?_ rfl⟩
    · have : toFin hn (x.1 - 1) = w.1 := by
        apply nxt_inj hn; rw [← toFin_succ, sub_add_cancel]; exact h1
      simp only; rw [this]; exact h3
    · simp only [proj]; apply nxt_inj hn; rw [← toFin_succ, sub_add_cancel]; exact h1

lemma lift_path {v w : Fin n × Bool} (h : TransGen (parc hn r g) v w) :
    ∀ x, proj hn x = v → ∃ y, TransGen (larc hn r g) x y ∧ proj hn y = w := by
  induction h with
  | single h =>
    intro x hx; rw [← hx] at h
    obtain ⟨y, hy, e⟩ := lift_step h
    exact ⟨y, TransGen.single hy, e⟩
  | tail _ h ih =>
    intro x hx
    obtain ⟨y, hy, e⟩ := ih x hx
    rw [← e] at h
    obtain ⟨y', hy', e'⟩ := lift_step h
    exact ⟨y', hy.tail hy', e'⟩

/-- **A closed walk in the prism lifts to a ladder walk ending a whole number of periods away.** -/
lemma lift_closed {v : Fin n × Bool} (h : TransGen (parc hn r g) v v) :
    ∃ x : ℤ × Bool, ∃ k : ℤ, TransGen (larc hn r g) x (x.1 + k * n, x.2) := by
  obtain ⟨y, hy, e⟩ := lift_path h ((v.1.val : ℤ), v.2) (Prod.ext (toFin_coe hn _) rfl)
  refine ⟨((v.1.val : ℤ), v.2), (y.1 - v.1.val) / n, ?_⟩
  have e1 : toFin hn y.1 = toFin hn (v.1.val : ℤ) := by rw [toFin_coe]; exact congrArg Prod.fst e
  rw [toFin_eq_iff] at e1
  have hd : (n : ℤ) ∣ y.1 - v.1.val := Int.ModEq.dvd e1.symm
  have : (v.1.val : ℤ) + (y.1 - v.1.val) / n * n = y.1 := by
    rw [Int.ediv_mul_cancel hd]; ring
  have e2 : y.2 = v.2 := congrArg Prod.snd e
  have hy' : (((v.1.val : ℤ) + (y.1 - v.1.val) / n * n, v.2) : ℤ × Bool) = y := Prod.ext this e2.symm
  simp only
  rw [hy']; exact hy

/-! ### Reversal -/

lemma lev_rev (gp : Bool × Bool) (b : Bool) : lev (!gp.1, !gp.2) b = !lev gp b := by cases b <;> rfl

lemma larc_rev (x y : ℤ × Bool) : larc hn (revR r) (revG g) x y ↔ larc hn r g y x := by
  unfold larc revR revG
  simp only [lev_rev, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left; refine ⟨h1.symm, ?_⟩; rw [← h1]; tauto
    · right; right; exact ⟨h1, h2.symm, h3⟩
    · right; left; exact ⟨h1, h2.symm, h3⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left; refine ⟨h1.symm, ?_⟩; rw [h1] at h2; tauto
    · right; right; exact ⟨h1, h2.symm, h3⟩
    · right; left; exact ⟨h1, h2.symm, h3⟩

/-! ### No closed walk in a square-free ladder -/

/-- A walk as a sequence. -/
lemma exists_walk {α : Type*} {R : α → α → Prop} {a b : α} (h : TransGen R a b) :
    ∃ L : ℕ, ∃ w : ℕ → α, w 0 = a ∧ w (L + 1) = b ∧ ∀ i ≤ L, R (w i) (w (i + 1)) := by
  induction h with
  | @single b' h => exact ⟨0, fun i => if i = 0 then a else b', by simp, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h⟩
  | @tail c d _ hcd ih =>
    obtain ⟨L, w, h0, hL, hw⟩ := ih
    refine ⟨L + 1, fun i => if i ≤ L + 1 then w i else d, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases hi' : i ≤ L
    · simp only [show i ≤ L + 1 by omega, ite_true, show i + 1 ≤ L + 1 by omega]; exact hw i hi'
    · obtain rfl : i = L + 1 := by omega
      simp only [le_refl, ite_true, show ¬ (L + 1 + 1 ≤ L + 1) by omega, ite_false]
      rw [hL]; exact hcd

/-- The pattern that propagates: both vertices of column `c` on the walk, rung `U`, and the gap on the left `FB`
(or `c` the leftmost column). -/
def Pat (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (S : ℤ × Bool → Prop) (m c : ℤ) : Prop :=
  S (c, false) ∧ S (c, true) ∧ r (toFin hn c) = true ∧
    (c = m ∨ (lev (g (toFin hn (c - 1))) false = true ∧ lev (g (toFin hn (c - 1))) true = false))

/-- One step of the propagation. -/
lemma pat_step (hsf : ∀ i, ¬ dirSquare hn r g i) {S : ℤ × Bool → Prop}
    (hout : ∀ v, S v → ∃ w, S w ∧ larc hn r g v w) (hin : ∀ v, S v → ∃ u, S u ∧ larc hn r g u v)
    {m : ℤ} (hm : ∀ v, S v → m ≤ v.1) {c : ℤ} (hc : m ≤ c) (h : Pat hn r g S m c) : Pat hn r g S m (c + 1) := by
  obtain ⟨hT, hB, hr, hl⟩ := h
  -- the top vertex leaves to the right
  obtain ⟨w, hw, hTw⟩ := hout _ hT
  have hgT : lev (g (toFin hn c)) false = true ∧ S (c + 1, false) := by
    rcases hTw with ⟨e1, h2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · simp only at e1 h2; rw [hr] at h2; simp at h2
    · simp only at e1 e2 e3
      refine ⟨e3, ?_⟩
      have : w = (c + 1, false) := Prod.ext e1 e2.symm
      rw [← this]; exact hw
    · simp only at e1 e2 e3
      exfalso
      rcases hl with rfl | ⟨hl1, _⟩
      · have := hm w hw; omega
      · have e4 : w.1 = c - 1 := by omega
        rw [e4, ← e2] at e3; rw [hl1] at e3; exact absurd e3 (by decide)
  -- the bottom vertex is entered from the right
  obtain ⟨u, hu, huB⟩ := hin _ hB
  have hgB : lev (g (toFin hn c)) true = false ∧ S (c + 1, true) := by
    rcases huB with ⟨e1, h2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · simp only at e1 h2; rw [e1, hr] at h2; simp at h2
    · simp only at e1 e2 e3
      exfalso
      rcases hl with rfl | ⟨_, hl2⟩
      · have := hm u hu; omega
      · have e4 : u.1 = c - 1 := by omega
        rw [e4, e2] at e3; rw [hl2] at e3; exact absurd e3 (by decide)
    · simp only at e1 e2 e3
      refine ⟨e3, ?_⟩
      have : u = (c + 1, true) := Prod.ext (by omega) e2
      rw [← this]; exact hu
  refine ⟨hgT.2, hgB.2, ?_, Or.inr ⟨by rw [add_sub_cancel_right]; exact hgT.1, by
    rw [add_sub_cancel_right]; exact hgB.1⟩⟩
  -- the next rung is `U`, or square `c` is directed
  by_contra hr'
  simp only [Bool.not_eq_true] at hr'
  apply hsf (toFin hn c)
  left
  refine ⟨hr, hgT.1, ?_, hgB.1⟩
  rw [← toFin_succ]; exact hr'

/-- The pattern at the leftmost column, up to reversing every arrow. -/
lemma pat_base {S : ℤ × Bool → Prop}
    (hout : ∀ v, S v → ∃ w, S w ∧ larc hn r g v w) (hin : ∀ v, S v → ∃ u, S u ∧ larc hn r g u v)
    {m : ℤ} (hm : ∀ v, S v → m ≤ v.1) {b : Bool} (hb : S (m, b)) :
    Pat hn r g S m m ∨ Pat hn (revR r) (revG g) S m m := by
  -- both vertices of the column lie on the walk
  have hboth : S (m, !b) := by
    obtain ⟨w, hw, hbw⟩ := hout _ hb
    obtain ⟨u, hu, hub⟩ := hin _ hb
    by_contra hnb
    have hw' : w = (m + 1, b) := by
      rcases hbw with ⟨e1, h2⟩ | ⟨e1, e2, _⟩ | ⟨e1, _, _⟩
      · exfalso; apply hnb
        have e3 : w.2 = !b := by
          simp only at h2; rcases h2 with ⟨_, hb1, hw2⟩ | ⟨_, hb1, hw2⟩ <;> rw [hb1, hw2] <;> rfl
        have : w = (m, !b) := Prod.ext e1.symm e3
        rw [← this]; exact hw
      · exact Prod.ext e1 e2.symm
      · have := hm w hw; simp only at e1; omega
    have hu' : u = (m + 1, b) := by
      rcases hub with ⟨e1, h2⟩ | ⟨e1, _, _⟩ | ⟨e1, e2, _⟩
      · exfalso; apply hnb
        have e3 : u.2 = !b := by
          simp only at h2; rcases h2 with ⟨_, hu2, hb1⟩ | ⟨_, hu2, hb1⟩ <;> rw [hb1, hu2] <;> rfl
        have : u = (m, !b) := Prod.ext e1 e3
        rw [← this]; exact hu
      · have := hm u hu; simp only at e1; omega
      · exact Prod.ext (by simp only at e1; omega) e2
    rw [hw'] at hbw; rw [hu'] at hub
    rcases hbw with ⟨e1, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩
    · simp only at e1; omega
    · rcases hub with ⟨e1', _⟩ | ⟨e1', _, _⟩ | ⟨_, _, e3'⟩
      · simp only at e1'; omega
      · simp only at e1'; omega
      · simp only at e3 e3'; rw [e3] at e3'; exact absurd e3' (by decide)
    · simp only at e1; omega
  have hT : S (m, false) := by cases b; exact hb; exact hboth
  have hB : S (m, true) := by cases b; exact hboth; exact hb
  cases hr : r (toFin hn m)
  · right; exact ⟨hT, hB, by simp [revR, hr], Or.inl rfl⟩
  · left; exact ⟨hT, hB, hr, Or.inl rfl⟩

/-- **Lemma (the paper's argument for non-winding cycles).** A square-free orientation has no closed walk in the
ladder. -/
theorem no_lifted_cycle (hsf : ∀ i, ¬ dirSquare hn r g i) (x : ℤ × Bool) : ¬ TransGen (larc hn r g) x x := by
  intro hx
  obtain ⟨L, w, h0, hL, hw⟩ := exists_walk hx
  -- the vertices of the walk
  set S : ℤ × Bool → Prop := fun v => ∃ i ≤ L + 1, w i = v with hS
  have hout : ∀ v, S v → ∃ u, S u ∧ larc hn r g v u := by
    rintro v ⟨i, hi, rfl⟩
    by_cases hi' : i ≤ L
    · exact ⟨w (i + 1), ⟨i + 1, by omega, rfl⟩, hw i hi'⟩
    · obtain rfl : i = L + 1 := by omega
      rw [hL, ← h0]; exact ⟨w 1, ⟨1, by omega, rfl⟩, hw 0 (by omega)⟩
  have hin : ∀ v, S v → ∃ u, S u ∧ larc hn r g u v := by
    rintro v ⟨i, hi, rfl⟩
    rcases i with _ | i
    · refine ⟨w L, ⟨L, by omega, rfl⟩, ?_⟩; rw [h0, ← hL]; exact hw L le_rfl
    · exact ⟨w i, ⟨i, by omega, rfl⟩, hw i (by omega)⟩
  -- the leftmost and rightmost columns
  obtain ⟨i0, hi0, hmin⟩ := (Finset.range (L + 2)).exists_min_image (fun i => (w i).1) ⟨0, by simp⟩
  obtain ⟨i1, _, hmax⟩ := (Finset.range (L + 2)).exists_max_image (fun i => (w i).1) ⟨0, by simp⟩
  set m := (w i0).1
  have hm : ∀ v, S v → m ≤ v.1 := by
    rintro v ⟨i, hi, rfl⟩; exact hmin i (Finset.mem_range.2 (by omega))
  have hM : ∀ v, S v → v.1 ≤ (w i1).1 := by
    rintro v ⟨i, hi, rfl⟩; exact hmax i (Finset.mem_range.2 (by omega))
  have hb : S (m, (w i0).2) := ⟨i0, by simp at hi0; omega, rfl⟩
  -- the pattern runs to the right for ever, in the orientation or its reverse
  have hsf' : ∀ i, ¬ dirSquare hn (revR r) (revG g) i := fun i => by rw [dirSquare_rev hn r g]; exact hsf i
  have hout' : ∀ v, S v → ∃ u, S u ∧ larc hn (revR r) (revG g) v u := fun v hv => by
    obtain ⟨u, hu, h⟩ := hin v hv; exact ⟨u, hu, (larc_rev _ _).2 h⟩
  have hin' : ∀ v, S v → ∃ u, S u ∧ larc hn (revR r) (revG g) u v := fun v hv => by
    obtain ⟨u, hu, h⟩ := hout v hv; exact ⟨u, hu, (larc_rev _ _).2 h⟩
  have far : ∀ t : ℕ, S (m + t, false) := by
    rcases pat_base hout hin hm hb with h | h
    · have : ∀ t : ℕ, Pat hn r g S m (m + t) := by
        intro t; induction t with
        | zero => simpa using h
        | succ t ih => have := pat_step hsf hout hin hm (by omega) ih; push_cast; rwa [← add_assoc]
      exact fun t => (this t).1
    · have : ∀ t : ℕ, Pat hn (revR r) (revG g) S m (m + t) := by
        intro t; induction t with
        | zero => simpa using h
        | succ t ih => have := pat_step hsf' hout' hin' hm (by omega) ih; push_cast; rwa [← add_assoc]
      exact fun t => (this t).1
  have := hM _ (far ((w i1).1 - m + 1).toNat)
  simp only at this
  omega

end Prism
