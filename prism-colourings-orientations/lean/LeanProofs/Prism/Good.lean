import LeanProofs.Prism.Ring

/-!
# Stanley EC1 supplement 4.7(b): three colours on a good ring (Lemma 5 of the note, "arcs")

In a good ring colour a vertex red if it can be reached from an `H`, blue if an `L` can be reached from it, grey
otherwise. Ring vertex `j` has the column-`j` edge on its left (`r j = U` points into `j`) and the column-`nxt j`
edge on its right (`r (nxt j) = U` points out of `j`).

`LocalR κ r lab` is the list of local rules of the note's Lemma on arcs: every edge between two colour classes runs
downhill (blue > grey > red); a red vertex is `H` or `N`, is `H` when no red neighbour points into it, and an `H`
has an arrow out; blue is the mirror image; grey vertices are `N`.

`good_colour_iff`: for a non-constant colouring `κ`, a ring is good with colours `κ` iff it satisfies `LocalR κ`.
The hard direction is the note's backward chain: a red vertex can be traced back along arrows inside its arc to an
`H` (`red_reach`, by the two inductions `chainL` and `chainR`), and dually for blue.
-/

namespace Prism

open Relation

variable {n : ℕ}

/-- Previous index, cyclically. -/
def prv (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

lemma nxt_prv (hn : 0 < n) (i : Fin n) : nxt hn (prv hn i) = i := by
  ext; simp only [nxt, prv]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · rw [h, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (show n - 1 < n by omega),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < n by omega), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

lemma prv_nxt (hn : 0 < n) (i : Fin n) : prv hn (nxt hn i) = i := by
  ext; simp only [nxt, prv]
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · have e : i.val + 1 = n := by have := i.isLt; omega
    rw [e, Nat.mod_self, show 0 + n - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- Colours, ranked `red < grey < blue`. -/
inductive Col
  | red
  | grey
  | blue
  deriving DecidableEq

instance : Fintype Col := ⟨{.red, .grey, .blue}, fun x => by cases x <;> simp⟩

def rank : Col → ℕ
  | .red => 0
  | .grey => 1
  | .blue => 2

/-- Direction of an edge between colour classes: `U` (left to right) iff it runs downhill from `c` to `c'`. -/
def forced (c c' : Col) : Bool := decide (rank c' < rank c)

variable (hn : 0 < n) (r : Fin n → Bool) (lab : Fin n → Lab)

def isRed (v : Fin n) : Prop := ∃ a, lab a = .H ∧ ReflTransGen (rarc hn r) a v
def isBlue (v : Fin n) : Prop := ∃ b, lab b = .L ∧ ReflTransGen (rarc hn r) v b

open Classical in
noncomputable def colour (v : Fin n) : Col :=
  if isRed hn r lab v then .red else if isBlue hn r lab v then .blue else .grey

variable (κ : Fin n → Col)

/-- Some red neighbour points into `j`. -/
def inRed (j : Fin n) : Prop :=
  (r j = true ∧ κ (prv hn j) = .red) ∨ (r (nxt hn j) = false ∧ κ (nxt hn j) = .red)

/-- `j` points into some blue neighbour. -/
def outBlue (j : Fin n) : Prop :=
  (r j = false ∧ κ (prv hn j) = .blue) ∨ (r (nxt hn j) = true ∧ κ (nxt hn j) = .blue)

/-- The local rules of the arc lemma. -/
def LocalR : Prop := ∀ j,
  (κ (prv hn j) ≠ κ j → r j = forced (κ (prv hn j)) (κ j)) ∧
  (κ j = .red → lab j ≠ .L ∧ (¬ inRed hn r κ j → lab j = .H) ∧ (lab j = .H → r j = false ∨ r (nxt hn j) = true)) ∧
  (κ j = .blue → lab j ≠ .H ∧ (¬ outBlue hn r κ j → lab j = .L) ∧
    (lab j = .L → r j = true ∨ r (nxt hn j) = false)) ∧
  (κ j = .grey → lab j = .N)

section Iff

variable {hn r lab κ}

lemma isRed_step {a b : Fin n} (h : rarc hn r a b) (ha : isRed hn r lab a) : isRed hn r lab b := by
  obtain ⟨c, hc, hca⟩ := ha; exact ⟨c, hc, hca.tail h⟩

lemma isBlue_step {a b : Fin n} (h : rarc hn r a b) (hb : isBlue hn r lab b) : isBlue hn r lab a := by
  obtain ⟨c, hc, hbc⟩ := hb; exact ⟨c, hc, hbc.head h⟩

lemma rarc_left (j : Fin n) (h : r j = true) : rarc hn r (prv hn j) j :=
  Or.inl ⟨(nxt_prv hn j).symm, h⟩

lemma rarc_left' (j : Fin n) (h : r j = false) : rarc hn r j (prv hn j) :=
  Or.inr ⟨(nxt_prv hn j).symm, h⟩

lemma rarc_right (j : Fin n) (h : r (nxt hn j) = true) : rarc hn r j (nxt hn j) := Or.inl ⟨rfl, h⟩

lemma rarc_right' (j : Fin n) (h : r (nxt hn j) = false) : rarc hn r (nxt hn j) j := Or.inr ⟨rfl, h⟩

lemma not_red_blue (hg : Good hn r lab) {v : Fin n} (h1 : isRed hn r lab v) (h2 : isBlue hn r lab v) : False := by
  obtain ⟨a, ha, hav⟩ := h1; obtain ⟨b, hb, hvb⟩ := h2
  exact hg.2.2.2 ⟨a, b, ha, hb, hav.trans hvb⟩

lemma colour_red_iff {v : Fin n} : colour hn r lab v = .red ↔ isRed hn r lab v := by
  unfold colour; split_ifs <;> simp_all

lemma colour_blue_iff (hg : Good hn r lab) {v : Fin n} : colour hn r lab v = .blue ↔ isBlue hn r lab v := by
  unfold colour; split_ifs with h1 h2 <;> simp_all
  exact not_red_blue hg h1

lemma colour_grey_iff {v : Fin n} :
    colour hn r lab v = .grey ↔ ¬ isRed hn r lab v ∧ ¬ isBlue hn r lab v := by
  unfold colour; split_ifs <;> simp_all

/-- **Good rings satisfy the local rules of their own colouring.** -/
theorem local_of_good (hg : Good hn r lab) (hc : ∀ v, colour hn r lab v = κ v) : LocalR hn r lab κ := by
  have hR := fun v => (colour_red_iff (hn := hn) (r := r) (lab := lab) (v := v))
  have hB := fun v => colour_blue_iff hg (v := v)
  have hG := fun v => (colour_grey_iff (hn := hn) (r := r) (lab := lab) (v := v))
  have hκ : κ = colour hn r lab := funext fun v => (hc v).symm
  subst hκ
  intro j
  refine ⟨fun hne => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · cases hr : r j
    · have e := rarc_left' (hn := hn) (r := r) j hr
      have f1 : colour hn r lab j = .red → colour hn r lab (prv hn j) = .red := fun h =>
        (hR _).2 (isRed_step e ((hR _).1 h))
      have f2 : colour hn r lab (prv hn j) = .blue → colour hn r lab j = .blue := fun h =>
        (hB _).2 (isBlue_step e ((hB _).1 h))
      clear hR hB hG hg
      revert hne f1 f2
      generalize colour hn r lab j = c2
      generalize colour hn r lab (prv hn j) = c1
      intro hne f1 f2
      cases c1 <;> cases c2 <;>
        first | exact absurd rfl hne | rfl | exact absurd (f1 rfl) (by decide) | exact absurd (f2 rfl) (by decide)
    · have e := rarc_left (hn := hn) (r := r) j hr
      have f1 : colour hn r lab (prv hn j) = .red → colour hn r lab j = .red := fun h =>
        (hR _).2 (isRed_step e ((hR _).1 h))
      have f2 : colour hn r lab j = .blue → colour hn r lab (prv hn j) = .blue := fun h =>
        (hB _).2 (isBlue_step e ((hB _).1 h))
      clear hR hB hG hg
      revert hne f1 f2
      generalize colour hn r lab j = c2
      generalize colour hn r lab (prv hn j) = c1
      intro hne f1 f2
      cases c1 <;> cases c2 <;>
        first | exact absurd rfl hne | rfl | exact absurd (f1 rfl) (by decide) | exact absurd (f2 rfl) (by decide)
  · have hj' := (hR j).1 hj
    refine ⟨fun hl => not_red_blue hg hj' ⟨j, hl, .refl⟩, fun hin => ?_, fun hl => ?_⟩
    · obtain ⟨a, ha, haj⟩ := hj'
      rcases (ReflTransGen.cases_tail_iff _ _ _).1 haj with rfl | ⟨c, hac, hcj⟩
      · exact ha
      · have hcr : colour hn r lab c = .red := (hR c).2 ⟨a, ha, hac⟩
        exfalso; apply hin
        rcases hcj with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; rw [prv_nxt]; exact ⟨h, hcr⟩
        · right; exact ⟨h, hcr⟩
    · have := hg.1 j
      cases h1 : r j <;> cases h2 : r (nxt hn j) <;> simp_all
  · have hj' := (hB j).1 hj
    refine ⟨fun hl => not_red_blue hg ⟨j, hl, .refl⟩ hj', fun hout => ?_, fun hl => ?_⟩
    · obtain ⟨b, hb, hjb⟩ := hj'
      rcases ReflTransGen.cases_head_iff.1 hjb with rfl | ⟨c, hjc, hcb⟩
      · exact hb
      · have hcb' : colour hn r lab c = .blue := (hB c).2 ⟨b, hb, hcb⟩
        exfalso; apply hout
        rcases hjc with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · right; exact ⟨h, hcb'⟩
        · left; rw [prv_nxt]; exact ⟨h, hcb'⟩
    · have := hg.2.1 j
      cases h1 : r j <;> cases h2 : r (nxt hn j) <;> simp_all
  · obtain ⟨h1, h2⟩ := (hG j).1 hj
    cases hl : lab j
    · exact absurd ⟨j, hl, .refl⟩ h1
    · rfl
    · exact absurd ⟨j, hl, .refl⟩ h2

/-! ### The converse: local rules give a good ring with exactly these colours -/

section Converse

variable (hL : LocalR hn r lab κ)
include hL

lemma red_closed {a b : Fin n} (h : rarc hn r a b) (ha : κ a = .red) : κ b = .red := by
  rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · by_contra hb
    have := (hL (nxt hn a)).1; rw [prv_nxt] at this
    have e := this (by rw [ha]; exact Ne.symm hb)
    rw [hr, ha] at e; simp [forced, rank] at e
  · by_contra hb
    have := (hL (nxt hn b)).1; rw [prv_nxt] at this
    have e := this (by rw [ha]; exact hb)
    rw [hr, ha] at e
    revert hb e; cases κ b <;> simp [forced, rank]

lemma blue_closed {a b : Fin n} (h : rarc hn r a b) (hb : κ b = .blue) : κ a = .blue := by
  rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · by_contra ha
    have := (hL (nxt hn a)).1; rw [prv_nxt] at this
    have e := this (by rw [hb]; exact ha)
    rw [hr, hb] at e
    revert ha e; cases κ a <;> simp [forced, rank]
  · by_contra ha
    have := (hL (nxt hn b)).1; rw [prv_nxt] at this
    have e := this (by rw [hb]; exact Ne.symm ha)
    rw [hr, hb] at e
    revert ha e; cases κ (nxt hn b) <;> simp [forced, rank]

lemma red_of_H {a : Fin n} (ha : lab a = .H) : κ a = .red := by
  have := hL a
  cases h : κ a
  · rfl
  · exact absurd (this.2.2.2 h) (by rw [ha]; decide)
  · exact absurd ha (this.2.2.1 h).1

lemma blue_of_L {a : Fin n} (ha : lab a = .L) : κ a = .blue := by
  have := hL a
  cases h : κ a
  · exact absurd ha (this.2.1 h).1
  · exact absurd (this.2.2.2 h) (by rw [ha]; decide)
  · rfl

lemma red_of_isRed {v : Fin n} (h : isRed hn r lab v) : κ v = .red := by
  obtain ⟨a, ha, hav⟩ := h
  induction hav with
  | refl => exact red_of_H hL ha
  | tail _ hst ih => exact red_closed hL hst ih

lemma blue_of_isBlue {v : Fin n} (h : isBlue hn r lab v) : κ v = .blue := by
  obtain ⟨b, hb, hvb⟩ := h
  induction hvb using ReflTransGen.head_induction_on with
  | refl => exact blue_of_L hL hb
  | head hst _ ih => exact blue_closed hL hst ih

/-- Backward chain, leftwards: a red vertex pointing right is reachable from an `H`. -/
lemma chainL {w : Fin n} (hw : κ w ≠ .red) : ∀ k (u : Fin n), (nxt hn)^[k] w = u → κ u = .red →
    r (nxt hn u) = true → isRed hn r lab u := by
  intro k
  induction k with
  | zero => intro u hu h; simp at hu; subst hu; exact absurd h hw
  | succ k ih =>
      intro u hu hred hout
      rw [Function.iterate_succ_apply'] at hu
      set x := (nxt hn)^[k] w
      by_cases hH : lab u = .H
      · exact ⟨u, hH, .refl⟩
      · have hin : inRed hn r κ u := by
          by_contra h; exact hH (((hL u).2.1 hred).2.1 h)
        rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hu, prv_nxt] at h2
          have hx := ih x rfl h2 (by rw [hu]; exact h1)
          rw [← hu] at h1 ⊢
          exact isRed_step (rarc_right (hn := hn) (r := r) x h1) hx
        · rw [hout] at h1; exact absurd h1 (by decide)

/-- Backward chain, rightwards: a red vertex pointing left is reachable from an `H`. -/
lemma chainR {w : Fin n} (hw : κ w ≠ .red) : ∀ k (u : Fin n), (nxt hn)^[k] u = w → κ u = .red →
    r u = false → isRed hn r lab u := by
  intro k
  induction k with
  | zero => intro u hu h; simp at hu; subst hu; exact absurd h hw
  | succ k ih =>
      intro u hu hred hout
      rw [Function.iterate_succ_apply] at hu
      by_cases hH : lab u = .H
      · exact ⟨u, hH, .refl⟩
      · have hin : inRed hn r κ u := by
          by_contra h; exact hH (((hL u).2.1 hred).2.1 h)
        rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hout] at h1; exact absurd h1 (by decide)
        · have hx := ih (nxt hn u) hu h2 h1
          exact isRed_step (rarc_right' (hn := hn) (r := r) u h1) hx

lemma isRed_of_red (hne : ∃ w, κ w ≠ .red) {v : Fin n} (hv : κ v = .red) : isRed hn r lab v := by
  obtain ⟨w, hw⟩ := hne
  by_cases hH : lab v = .H
  · exact ⟨v, hH, .refl⟩
  · have hin : inRed hn r κ v := by by_contra h; exact hH (((hL v).2.1 hv).2.1 h)
    rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, hk⟩ := exists_iter hn (prv hn v) w
      have := chainL hL hw k _ hk h2 (by rw [nxt_prv]; exact h1)
      have e := isRed_step (rarc_left (hn := hn) (r := r) v h1) this
      exact e
    · obtain ⟨k, hk⟩ := exists_iter hn w (nxt hn v)
      exact isRed_step (rarc_right' (hn := hn) (r := r) v h1) (chainR hL hw k _ hk h2 h1)

/-- Forward chain, rightwards: a blue vertex entered from the left reaches an `L`. -/
lemma chainR' {w : Fin n} (hw : κ w ≠ .blue) : ∀ k (u : Fin n), (nxt hn)^[k] u = w → κ u = .blue →
    r u = true → isBlue hn r lab u := by
  intro k
  induction k with
  | zero => intro u hu h; simp at hu; subst hu; exact absurd h hw
  | succ k ih =>
      intro u hu hbl hin
      rw [Function.iterate_succ_apply] at hu
      by_cases hL' : lab u = .L
      · exact ⟨u, hL', .refl⟩
      · have hout : outBlue hn r κ u := by
          by_contra h; exact hL' (((hL u).2.2.1 hbl).2.1 h)
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hin] at h1; exact absurd h1 (by decide)
        · exact isBlue_step (rarc_right (hn := hn) (r := r) u h1) (ih (nxt hn u) hu h2 h1)

/-- Forward chain, leftwards: a blue vertex entered from the right reaches an `L`. -/
lemma chainL' {w : Fin n} (hw : κ w ≠ .blue) : ∀ k (u : Fin n), (nxt hn)^[k] w = u → κ u = .blue →
    r (nxt hn u) = false → isBlue hn r lab u := by
  intro k
  induction k with
  | zero => intro u hu h; simp at hu; subst hu; exact absurd h hw
  | succ k ih =>
      intro u hu hbl hin
      rw [Function.iterate_succ_apply'] at hu
      set x := (nxt hn)^[k] w
      by_cases hL' : lab u = .L
      · exact ⟨u, hL', .refl⟩
      · have hout : outBlue hn r κ u := by
          by_contra h; exact hL' (((hL u).2.2.1 hbl).2.1 h)
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hu, prv_nxt] at h2
          have hx := ih x rfl h2 (by rw [hu]; exact h1)
          rw [← hu] at h1 ⊢
          exact isBlue_step (Or.inr ⟨rfl, h1⟩) hx
        · rw [hin] at h1; exact absurd h1 (by decide)

lemma isBlue_of_blue (hne : ∃ w, κ w ≠ .blue) {v : Fin n} (hv : κ v = .blue) : isBlue hn r lab v := by
  obtain ⟨w, hw⟩ := hne
  by_cases hl : lab v = .L
  · exact ⟨v, hl, .refl⟩
  · have hout : outBlue hn r κ v := by by_contra h; exact hl (((hL v).2.2.1 hv).2.1 h)
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, hk⟩ := exists_iter hn (prv hn v) w
      have := chainL' hL hw k _ hk h2 (by rw [nxt_prv]; exact h1)
      exact isBlue_step (rarc_left' (hn := hn) (r := r) v h1) this
    · obtain ⟨k, hk⟩ := exists_iter hn w (nxt hn v)
      exact isBlue_step (rarc_right (hn := hn) (r := r) v h1) (chainR' hL hw k _ hk h2 h1)

/-- **The local rules give a good ring whose colours are `κ`.** -/
theorem good_of_local (hκ : ∃ i j, κ i ≠ κ j) : Good hn r lab ∧ ∀ v, colour hn r lab v = κ v := by
  have nr : ∀ c, ∃ w, κ w ≠ c := fun c => by
    obtain ⟨i, j, hij⟩ := hκ
    by_cases h : κ i = c
    · exact ⟨j, fun h' => hij (h.trans h'.symm)⟩
    · exact ⟨i, h⟩
  have hcol : ∀ v, colour hn r lab v = κ v := fun v => by
    unfold colour
    split_ifs with h1 h2
    · exact (red_of_isRed hL h1).symm
    · exact (blue_of_isBlue hL h2).symm
    · cases hv : κ v
      · exact absurd (isRed_of_red hL (nr .red) hv) h1
      · rfl
      · exact absurd (isBlue_of_blue hL (nr .blue) hv) h2
  refine ⟨⟨fun i ⟨h1, h2, h3⟩ => ?_, fun i ⟨h1, h2, h3⟩ => ?_, ?_, ?_⟩, hcol⟩
  · have := ((hL i).2.1 (red_of_H hL h1)).2.2 h1; rw [h2, h3] at this; simp at this
  · have := ((hL i).2.2.1 (blue_of_L hL h1)).2.2 h1; rw [h2, h3] at this; simp at this
  · obtain ⟨v, hv⟩ := nr .grey
    cases hc : κ v
    · obtain ⟨a, ha, -⟩ := isRed_of_red hL (nr .red) hc; exact ⟨a, by rw [ha]; decide⟩
    · exact absurd hc hv
    · obtain ⟨b, hb, -⟩ := isBlue_of_blue hL (nr .blue) hc; exact ⟨b, by rw [hb]; decide⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have h1 := red_of_isRed hL ⟨a, ha, hab⟩
    rw [blue_of_L hL hb] at h1; exact absurd h1 (by decide)

end Converse

/-- **Lemma (arcs), parts 1-3.** For a non-constant colouring `κ`, the good rings with colours `κ` are exactly the
rings satisfying the local rules. -/
theorem good_colour_iff (hκ : ∃ i j, κ i ≠ κ j) :
    (Good hn r lab ∧ ∀ v, colour hn r lab v = κ v) ↔ LocalR hn r lab κ :=
  ⟨fun h => local_of_good h.1 h.2, fun h => good_of_local h hκ⟩

end Iff

end Prism
