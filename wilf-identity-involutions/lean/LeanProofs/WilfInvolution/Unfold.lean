import LeanProofs.WilfInvolution.Sides

/-!
# Wilf's identity, Section 5: unfolding a fixed history

Fold `ℤ` by `x ↔ -x-1`; `pos z b` is the point over the folded site `z` on side `b` (`false`: `z`, `true`: `-z-1`).
A fixed history is unfolded by placing, at every doubly occupied site, particles at both points, and at every single
site one particle on the side `sdH` (colour plus `δ`). `U_step`: each event becomes a legal move of one particle by
one unit to an empty point, and the configurations are the unfolded states.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

/-! ## Walkers on `ℤ` -/

/-- Occupied points of `ℤ`. -/
abbrev UState := ℤ → Bool

/-- A particle moves from `p` to `q`. -/
structure UEv where
  p : ℤ
  q : ℤ

def UEv.legal (Q : UState) (e : UEv) : Prop := Q e.p = true ∧ (e.q = e.p + 1 ∨ e.p = e.q + 1) ∧ Q e.q = false

def UEv.next (Q : UState) (e : UEv) : UState := fun r => if r = e.q then true else if r = e.p then false else Q r

def ustates (Q0 : UState) (u : List UEv) (t : ℕ) : UState := (u.take t).foldl UEv.next Q0

lemma ustates_succ (Q0 : UState) (u : List UEv) (t : ℕ) (ht : t < u.length) :
    ustates Q0 u (t + 1) = UEv.next (ustates Q0 u t) u[t] := by
  unfold ustates; rw [List.take_add_one, List.getElem?_eq_getElem ht, List.foldl_append]; rfl

def ULegal (Q0 : UState) (u : List UEv) : Prop := ∀ t (ht : t < u.length), (u[t]).legal (ustates Q0 u t)

/-! ## Folding -/

def pos (z : ℕ) (b : Bool) : ℤ := if b then -(z : ℤ) - 1 else z

lemma pos_inj {z z' : ℕ} {b b' : Bool} : pos z b = pos z' b' ↔ z = z' ∧ b = b' := by
  cases b <;> cases b' <;> simp [pos] <;> omega

lemma exists_pos (p : ℤ) : ∃ z b, p = pos z b := by
  rcases le_or_gt 0 p with h | h
  · exact ⟨p.toNat, false, by simp [pos]; omega⟩
  · exact ⟨(-p - 1).toNat, true, by simp [pos]; omega⟩

/-- The folded site and side of a point. -/
def fold (p : ℤ) : ℕ × Bool := if 0 ≤ p then (p.toNat, false) else ((-p - 1).toNat, true)

lemma fold_pos (z : ℕ) (b : Bool) : fold (pos z b) = (z, b) := by
  cases b <;> simp [fold, pos] <;> omega

/-- Unfold a coloured state with sides. -/
def unf (st : State) (sd : ℕ → Bool) : UState := fun p =>
  (st.1 (fold p).1 && st.2 (fold p).1) || ((st.1 (fold p).1 != st.2 (fold p).1) && (sd (fold p).1 == (fold p).2))

lemma unf_pos (st : State) (sd : ℕ → Bool) (z : ℕ) (b : Bool) :
    unf st sd (pos z b) = ((st.1 z && st.2 z) || ((st.1 z != st.2 z) && (sd z == b))) := by
  simp [unf, fold_pos]

lemma unf_mo (st : State) (ev : Event) (sd : ℕ → Bool) (z : ℕ) (b : Bool) :
    unf st sd (pos z b) =
      ((mover st ev z && other st ev z) || ((mover st ev z != other st ev z) && (sd z == b))) := by
  rw [unf_pos]; unfold mover other; split_ifs
  · cases st.1 z <;> cases st.2 z <;> rfl
  · rfl

lemma pos_adj {x y : ℕ} (hadj : adj x y) (σ : Bool) : pos y σ = pos x σ + 1 ∨ pos x σ = pos y σ + 1 := by
  rcases hadj with h | h <;> subst h <;> cases σ <;> simp [pos] <;> omega

/-! ## Sides of a fixed history -/

variable {start : State} {h : List Event} {m : ℕ} (G : Good start h m)

/-- The side of the single site `z` at time `t`: blue plus `δ`. -/
noncomputable def sdH (t z : ℕ) : Bool := xor ((states start h t).2 z) (δV G (t, z))

variable {G}

lemma at01_states (t : ℕ) (ht : t < h.length) (i : ℕ) (hi : i = 0 ∨ i = 1) :
    at01 (states start h t) h[t] i = states start h (t + i) := by
  rcases hi with rfl | rfl
  · simp [at01]
  · simp [at01, states_succ start h t ht]

/-- **Side rules.** Through edges keep the side except across a mark; arches join opposite sides. -/
theorem side_edge (hfix : invol start h = h) (t : ℕ) (ht : t < h.length) {u v : ℕ × ℕ}
    (he : StepEdge (states start h t) h[t] u v) :
    (u.1 ≠ v.1 → sdH G (t + v.1) v.2 = xor (sdH G (t + u.1) u.2) (decide (u.2 = 0) && lp h t)) ∧
      (u.1 = v.1 → sdH G (t + v.1) v.2 = !(sdH G (t + u.1) u.2)) := by
  have hc := colour_step (G.legal t ht) he
  have hδ := δV_edge (G := G) hfix t ht he
  obtain ⟨hu, hv⟩ := he.offsets
  rw [at01_states t ht _ hu, at01_states t ht _ hv] at hc
  have hlp : u.1 = v.1 → lp h t = false := by
    intro hsame
    cases he with
    | vert => simp at hsame
    | e10 => simp at hsame
    | e21 => simp at hsame
    | e11 hne => rw [lp_eq h t ht]; simp [hne]
    | e20 hne => rw [lp_eq h t ht]; simp [hne]
  refine ⟨fun hne => ?_, fun hsame => ?_⟩
  · unfold sdH; rw [hc.1 hne, hδ]
    cases (states start h (t + u.1)).2 u.2 <;> cases δV G (t + u.1, u.2) <;>
      cases (decide (u.2 = 0) && lp h t) <;> rfl
  · unfold sdH; rw [hc.2 hsame, hδ, hlp hsame]
    cases (states start h (t + u.1)).2 u.2 <;> cases δV G (t + u.1, u.2) <;> simp

/-! ## The unfolded events -/

variable (G)

/-- The unfolded event of step `t`. -/
noncomputable def uev (t : ℕ) : UEv :=
  if (h.getD t default).x = (h.getD t default).y then ⟨pos 0 (sdH G t 0), pos 0 (!sdH G t 0)⟩
  else
    let st := states start h t
    let ev := h.getD t default
    let σ := if other st ev ev.x = false then sdH G t ev.x
      else if other st ev ev.y = true then !sdH G t ev.y else sdH G (t + 1) ev.y
    ⟨pos ev.x σ, pos ev.y σ⟩

/-- The unfolded history. -/
noncomputable def Uh : List UEv := (List.range h.length).map (uev G)

variable {G}

lemma next_pos (Q : UState) (e : UEv) (r : ℤ) :
    UEv.next Q e r = if r = e.q then true else if r = e.p then false else Q r := rfl

/-- **One step of the unfolding.** -/
theorem U_step (hfix : invol start h = h) (t : ℕ) (ht : t < h.length) :
    (uev G t).legal (unf (states start h t) (sdH G t)) ∧
      UEv.next (unf (states start h t) (sdH G t)) (uev G t) = unf (states start h (t + 1)) (sdH G (t + 1)) := by
  have hg := getD_eq_get h t ht
  have hn := states_succ start h t ht
  have hl := G.legal t ht
  set st := states start h t with hst
  set ev := h[t] with hev
  have hside := fun {u v : ℕ × ℕ} (he : StepEdge st ev u v) => side_edge (G := G) hfix t ht he
  by_cases hxy : ev.x = ev.y
  · -- a wall loop at a single site 0
    have hx0 : ev.x = 0 := by
      obtain ⟨_, hloop | ⟨hadj, _⟩⟩ := hl
      · exact hloop.1
      · exact absurd hxy (adj_ne hadj)
    have hs0 : single st.1 st.2 0 := by
      by_contra hns
      have hdl := (fixed_props G.legal G.h0 hfix).1
      have : t ∈ doubleLoops start h := by
        simp only [doubleLoops, Finset.mem_filter, Finset.mem_range, hg]; exact ⟨ht, hxy, hns⟩
      rw [hdl] at this; simp at this
    have hlp : lp h t = true := by rw [lp_eq h t ht]; simpa using hxy
    have hst' : states start h (t + 1) = st := by rw [hn, next_loop' hxy]
    have h0 := (hside (StepEdge.vert 0 hs0 (Or.inl hxy))).1 (by simp)
    simp only [hlp, decide_true, Bool.true_and, add_zero] at h0
    have hz : ∀ z, z ≠ 0 → single st.1 st.2 z → sdH G (t + 1) z = sdH G t z := by
      intro z hz hsz
      have := (hside (StepEdge.vert z hsz (Or.inl hxy))).1 (by simp)
      simpa [hz] using this
    have hu : uev G t = ⟨pos 0 (sdH G t 0), pos 0 (!sdH G t 0)⟩ := by unfold uev; rw [hg, if_pos hxy]
    rw [hu]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 : st.1 0 = !st.2 0 := by unfold single at hs0; revert hs0; cases st.1 0 <;> cases st.2 0 <;> simp
      rw [unf_pos, h1]; cases st.2 0 <;> simp
    · cases sdH G t 0 <;> simp [pos]
    · have h1 : st.1 0 = !st.2 0 := by unfold single at hs0; revert hs0; cases st.1 0 <;> cases st.2 0 <;> simp
      rw [unf_pos, h1]; cases st.2 0 <;> cases sdH G t 0 <;> simp
    · funext p
      obtain ⟨z, b, rfl⟩ := exists_pos p
      rw [next_pos, hst', unf_pos, unf_pos]
      simp only [pos_inj]
      by_cases hz0 : z = 0
      · subst hz0
        have h1 : st.1 0 = !st.2 0 := by unfold single at hs0; revert hs0; cases st.1 0 <;> cases st.2 0 <;> simp
        rw [h0, h1]; cases st.2 0 <;> cases sdH G t 0 <;> cases b <;> simp
      · simp only [hz0, false_and, if_false]
        by_cases hsz : single st.1 st.2 z
        · rw [hz z hz0 hsz]
        · have h1 : st.1 z = st.2 z := by unfold single at hsz; exact not_not.1 hsz
          rw [h1]; cases st.2 z <;> simp
  · -- a move
    obtain ⟨sx, sy, sx', sy', soth⟩ := singles_move hl hxy
    obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
    · exact absurd (hloop.1.trans hloop.2.symm) hxy
    have hlp : lp h t = false := by rw [lp_eq h t ht]; simpa using hxy
    have hmn := mover_next st ev hxy
    have hon := other_next st ev
    rw [← hn] at hmn hon
    -- side facts
    have FV : ∀ z, z ≠ ev.x → z ≠ ev.y → single st.1 st.2 z → sdH G (t + 1) z = sdH G t z := by
      intro z h1 h2 hsz
      have := (hside (StepEdge.vert z hsz (Or.inr ⟨h1, h2⟩))).1 (by simp)
      simpa [hlp] using this
    have hu : uev G t = ⟨pos ev.x (if other st ev ev.x = false then sdH G t ev.x
        else if other st ev ev.y = true then !sdH G t ev.y else sdH G (t + 1) ev.y),
        pos ev.y (if other st ev ev.x = false then sdH G t ev.x
        else if other st ev ev.y = true then !sdH G t ev.y else sdH G (t + 1) ev.y)⟩ := by
      unfold uev; rw [hg, if_neg hxy]
    rw [hu]
    have hsxz : ∀ z, single st.1 st.2 z ↔ mover st ev z ≠ other st ev z := single_iff_mo st ev
    cases hox : other st ev ev.x <;> cases hoy : other st ev ev.y
    · -- (1,0): e10
      have F := (hside (StepEdge.e10 hxy hox hoy)).1 (by simp)
      simp only [hlp, Bool.and_false, Bool.xor_false] at F
      simp only [Bool.false_eq_true, if_true, if_false]
      refine ⟨⟨by rw [unf_mo st ev, hmx, hox]; simp, pos_adj hadj _, by rw [unf_mo st ev, hmy, hoy]; simp⟩, ?_⟩
      funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
      rw [next_pos, unf_mo st ev, unf_mo (states start h (t + 1)) ev, hmn, hon]
      simp only [pos_inj]
      by_cases hzy : z = ev.y
      · subst hzy; simp only [true_and, moveR_y, hoy, hmy]
        rw [F]; cases b <;> cases sdH G t ev.x <;> simp
      by_cases hzx : z = ev.x
      · subst hzx; simp only [hzy, false_and, if_false, true_and, moveR_x hxy, hmx, hox]
        cases b <;> cases sdH G t ev.x <;> simp
      · simp only [hzy, hzx, false_and, if_false, moveR_apply_ne hzx hzy]
        by_cases hsz : mover st ev z ≠ other st ev z
        · rw [FV z hzx hzy ((hsxz z).2 hsz)]
        · have h1 := not_not.1 hsz; rw [h1]; cases other st ev z <;> simp
    · -- (1,1): e11
      have F := (hside (StepEdge.e11 hxy hox hoy)).2 (by simp)
      simp only [add_zero] at F
      simp only [Bool.false_eq_true, if_true, if_false]
      refine ⟨⟨by rw [unf_mo st ev, hmx, hox]; simp, pos_adj hadj _, by
        rw [unf_mo st ev, hmy, hoy, F]; cases sdH G t ev.x <;> simp⟩, ?_⟩
      funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
      rw [next_pos, unf_mo st ev, unf_mo (states start h (t + 1)) ev, hmn, hon]
      simp only [pos_inj]
      by_cases hzy : z = ev.y
      · subst hzy; simp only [true_and, moveR_y, hoy, hmy]
        rw [F]; cases b <;> cases sdH G t ev.x <;> simp
      by_cases hzx : z = ev.x
      · subst hzx; simp only [hzy, false_and, if_false, true_and, moveR_x hxy, hmx, hox]
        cases b <;> cases sdH G t ev.x <;> simp
      · simp only [hzy, hzx, false_and, if_false, moveR_apply_ne hzx hzy]
        by_cases hsz : mover st ev z ≠ other st ev z
        · rw [FV z hzx hzy ((hsxz z).2 hsz)]
        · have h1 := not_not.1 hsz; rw [h1]; cases other st ev z <;> simp
    · -- (2,0): e20
      have F := (hside (StepEdge.e20 hxy hox hoy)).2 (by simp)
      simp only at F
      simp only [Bool.true_eq_false, if_false, if_true]
      refine ⟨⟨by rw [unf_mo st ev, hmx, hox]; simp, pos_adj hadj _, by rw [unf_mo st ev, hmy, hoy]; simp⟩, ?_⟩
      funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
      rw [next_pos, unf_mo st ev, unf_mo (states start h (t + 1)) ev, hmn, hon]
      simp only [pos_inj]
      by_cases hzy : z = ev.y
      · subst hzy; simp only [true_and, moveR_y, hoy, hmy]
        cases b <;> cases sdH G (t + 1) ev.y <;> simp
      by_cases hzx : z = ev.x
      · subst hzx; simp only [hzy, false_and, if_false, true_and, moveR_x hxy, hmx, hox]
        rw [F]; cases b <;> cases sdH G (t + 1) ev.y <;> simp
      · simp only [hzy, hzx, false_and, if_false, moveR_apply_ne hzx hzy]
        by_cases hsz : mover st ev z ≠ other st ev z
        · rw [FV z hzx hzy ((hsxz z).2 hsz)]
        · have h1 := not_not.1 hsz; rw [h1]; cases other st ev z <;> simp
    · -- (2,1): e21
      have F := (hside (StepEdge.e21 hxy hox hoy)).1 (by simp)
      simp only [hlp, Bool.and_false, Bool.xor_false, add_zero] at F
      simp only [Bool.true_eq_false, if_false, if_true]
      refine ⟨⟨by rw [unf_mo st ev, hmx, hox]; simp, pos_adj hadj _, by
        rw [unf_mo st ev, hmy, hoy]; cases sdH G t ev.y <;> simp⟩, ?_⟩
      funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
      rw [next_pos, unf_mo st ev, unf_mo (states start h (t + 1)) ev, hmn, hon]
      simp only [pos_inj]
      by_cases hzy : z = ev.y
      · subst hzy; simp only [true_and, moveR_y, hoy, hmy]
        cases b <;> cases sdH G t ev.y <;> simp
      by_cases hzx : z = ev.x
      · subst hzx; simp only [hzy, false_and, if_false, true_and, moveR_x hxy, hmx, hox]
        rw [F]; cases b <;> cases sdH G t ev.y <;> simp
      · simp only [hzy, hzx, false_and, if_false, moveR_apply_ne hzx hzy]
        by_cases hsz : mover st ev z ≠ other st ev z
        · rw [FV z hzx hzy ((hsxz z).2 hsz)]
        · have h1 := not_not.1 hsz; rw [h1]; cases other st ev z <;> simp

/-! ## The colourless picture depends only on occupancy and moves -/

/-- Same single sites and same double sites. -/
def sameOcc (st st' : State) : Prop :=
  ∀ z, (single st.1 st.2 z ↔ single st'.1 st'.2 z) ∧ (st.1 z && st.2 z) = (st'.1 z && st'.2 z)

lemma other_x_iff {st : State} {ev : Event} (hmx : mover st ev ev.x = true) :
    other st ev ev.x = (st.1 ev.x && st.2 ev.x) := by
  unfold mover at hmx; unfold other; split_ifs at hmx ⊢ <;> simp [hmx]

lemma other_y_iff {st : State} {ev : Event} (hmy : mover st ev ev.y = false) :
    other st ev ev.y = decide (single st.1 st.2 ev.y) := by
  unfold mover at hmy; unfold other single; split_ifs at hmy ⊢ <;> simp [hmy]

/-- **The edges of a step depend only on occupancy and the move.** -/
theorem stepEdge_iff {st st' : State} {ev ev' : Event} (hl : ev.legal st) (hl' : ev'.legal st')
    (hx : ev.x = ev'.x) (hy : ev.y = ev'.y) (hocc : sameOcc st st') {u v : ℕ × ℕ} :
    StepEdge st ev u v → StepEdge st' ev' u v := by
  obtain ⟨hmx, hmy0⟩ := hl
  obtain ⟨hmx', hmy0'⟩ := hl'
  intro he
  cases he with
  | vert z hz hne => exact StepEdge.vert z ((hocc z).1.1 hz) (by rw [← hx, ← hy]; exact hne)
  | e10 hne ho ho' =>
    have hmy : mover st ev ev.y = false := by rcases hmy0 with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) hne, h1.2]
    have hmy' : mover st' ev' ev'.y = false := by
      rcases hmy0' with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) (hx ▸ hy ▸ hne), h1.2]
    rw [other_x_iff hmx] at ho; rw [other_y_iff hmy] at ho'
    rw [hx, hy]
    refine StepEdge.e10 (hx ▸ hy ▸ hne) ?_ ?_
    · rw [other_x_iff hmx', ← hx, ← (hocc ev.x).2, ho]
    · rw [other_y_iff hmy', ← hy]; simpa [(hocc ev.y).1] using ho'
  | e21 hne ho ho' =>
    have hmy : mover st ev ev.y = false := by rcases hmy0 with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) hne, h1.2]
    have hmy' : mover st' ev' ev'.y = false := by
      rcases hmy0' with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) (hx ▸ hy ▸ hne), h1.2]
    rw [other_x_iff hmx] at ho; rw [other_y_iff hmy] at ho'
    rw [hx, hy]
    refine StepEdge.e21 (hx ▸ hy ▸ hne) ?_ ?_
    · rw [other_x_iff hmx', ← hx, ← (hocc ev.x).2, ho]
    · rw [other_y_iff hmy', ← hy]; simpa [(hocc ev.y).1] using ho'
  | e11 hne ho ho' =>
    have hmy : mover st ev ev.y = false := by rcases hmy0 with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) hne, h1.2]
    have hmy' : mover st' ev' ev'.y = false := by
      rcases hmy0' with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) (hx ▸ hy ▸ hne), h1.2]
    rw [other_x_iff hmx] at ho; rw [other_y_iff hmy] at ho'
    rw [hx, hy]
    refine StepEdge.e11 (hx ▸ hy ▸ hne) ?_ ?_
    · rw [other_x_iff hmx', ← hx, ← (hocc ev.x).2, ho]
    · rw [other_y_iff hmy', ← hy]; simpa [(hocc ev.y).1] using ho'
  | e20 hne ho ho' =>
    have hmy : mover st ev ev.y = false := by rcases hmy0 with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) hne, h1.2]
    have hmy' : mover st' ev' ev'.y = false := by
      rcases hmy0' with h1 | h1; exacts [absurd (h1.1.trans h1.2.symm) (hx ▸ hy ▸ hne), h1.2]
    rw [other_x_iff hmx] at ho; rw [other_y_iff hmy] at ho'
    rw [hx, hy]
    refine StepEdge.e20 (hx ▸ hy ▸ hne) ?_ ?_
    · rw [other_x_iff hmx', ← hx, ← (hocc ev.x).2, ho]
    · rw [other_y_iff hmy', ← hy]; simpa [(hocc ev.y).1] using ho'

/-- **An event is determined by the states before and after and its move**, unless it is a loop at a double
site. -/
theorem event_determined {st : State} {ev ev' : Event} (hl : ev.legal st) (hl' : ev'.legal st)
    (hx : ev.x = ev'.x) (hy : ev.y = ev'.y) (hnext : Event.next st ev = Event.next st ev')
    (hloop : ev.x = ev.y → single st.1 st.2 0) : ev = ev' := by
  obtain ⟨b, x, y⟩ := ev
  obtain ⟨b', x', y'⟩ := ev'
  simp only at hx hy; subst hx hy
  congr
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨hmx, -⟩ := hl; obtain ⟨hmx', h0⟩ := hl'
    have h0x : x = 0 := by rcases h0 with h1 | h1; exacts [h1.1, absurd rfl (adj_ne h1.1)]
    subst h0x
    have hs := hloop rfl
    unfold single at hs; unfold mover at hmx hmx'
    cases b <;> cases b' <;> simp_all
  · obtain ⟨hmx, -⟩ := hl
    simp only [Event.next, hxy, if_false] at hnext
    cases b <;> cases b'
    · rfl
    · simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hnext
      have := congrFun hnext.1 x; rw [moveR_x hxy] at this
      unfold mover at hmx; simp at hmx; rw [hmx] at this; exact absurd this (by simp)
    · simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hnext
      have := congrFun hnext.2 x; rw [moveR_x hxy] at this
      unfold mover at hmx; simp at hmx; rw [hmx] at this; exact absurd this (by simp)
    · rfl

/-! ## The whole unfolded history -/

/-- Both colours on `0, …, m-1`. -/
def stdStart (m : ℕ) : State := (fun z => decide (z < m), fun z => decide (z < m))

/-- The `2m` walkers on `-m, …, m-1`. -/
def Qm (m : ℕ) : UState := fun p => decide (-(m : ℤ) ≤ p ∧ p < m)

lemma unf_std (m : ℕ) (sd : ℕ → Bool) : unf (stdStart m) sd = Qm m := by
  funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
  rw [unf_pos]; cases b <;> simp [stdStart, Qm, pos] <;> omega

lemma unf_nosingle {st : State} (hs : ∀ z, ¬ single st.1 st.2 z) (sd sd' : ℕ → Bool) : unf st sd = unf st sd' := by
  funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
  rw [unf_pos, unf_pos]
  have := hs z; unfold single at this; rw [not_not.1 this]; simp

lemma stdStart_nosingle (m : ℕ) : ∀ z, ¬ single (stdStart m).1 (stdStart m).2 z := by
  intro z; simp [single, stdStart]

lemma Uh_length : (Uh G).length = h.length := by simp [Uh]

lemma Uh_get (t : ℕ) (ht : t < (Uh G).length) : (Uh G)[t] = uev G t := by simp [Uh]

/-- **The unfolding of a fixed closed history** is a legal walk of the unfolded particles, from the unfolded start
back to it, whose configurations are the unfolded states. -/
theorem U_hist (hfix : invol start h = h) (hret : states start h h.length = start) :
    (∀ t ≤ h.length, ustates (unf start (sdH G 0)) (Uh G) t = unf (states start h t) (sdH G t)) ∧
      ULegal (unf start (sdH G 0)) (Uh G) ∧
      ustates (unf start (sdH G 0)) (Uh G) (Uh G).length = unf start (sdH G 0) := by
  have hst : ∀ t ≤ h.length, ustates (unf start (sdH G 0)) (Uh G) t = unf (states start h t) (sdH G t) := by
    intro t
    induction t with
    | zero => intro _; simp [ustates, states_zero]
    | succ t ih =>
      intro ht
      have ht' : t < (Uh G).length := by rw [Uh_length]; omega
      rw [ustates_succ _ _ t ht', ih (by omega), Uh_get t ht', (U_step hfix t (by omega)).2]
  refine ⟨hst, fun t ht => ?_, ?_⟩
  · have ht' : t < h.length := by rw [Uh_length] at ht; exact ht
    rw [Uh_get t ht, hst t (by omega)]; exact (U_step hfix t ht').1
  · rw [Uh_length, hst _ le_rfl, hret]
    exact unf_nosingle G.h0 _ _

end WilfInvolution
