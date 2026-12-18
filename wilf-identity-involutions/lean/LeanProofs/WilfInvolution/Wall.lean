import Mathlib

/-!
# Wilf's identity for even `k`: the wall lemma, by parity

A state of the coloured folded walkers is a pair of predicates `r b : ℕ → Bool` (red and blue occupancy). A site is
*single* if exactly one colour occupies it. For a single site `z`, `N z` counts single sites `< z`, and
`φ z = colour z + N z (mod 2)`. The note's Lemma 3 says `φ` is constant along every edge of the colourless picture;
since a marked wall loop sits at `0` (where `N = 0`), all marks on one cycle have the same colour.

Here: every local edge rule of a single step preserves `φ` (`vert_step`, `edge10`, `edge21`, `edge11`, `edge20`),
for a red mover; a blue mover is the same statement with `r` and `b` exchanged (`single` and `N` are symmetric).
-/

namespace WilfInvolution

/-- Exactly one colour at `z`. -/
def single (r b : ℕ → Bool) (z : ℕ) : Prop := r z ≠ b z

instance (r b : ℕ → Bool) (z : ℕ) : Decidable (single r b z) := by unfold single; infer_instance

/-- Number of single sites strictly left of `z`. -/
def N (r b : ℕ → Bool) (z : ℕ) : ℕ := ((Finset.range z).filter fun w => single r b w).card

lemma single_comm (r b : ℕ → Bool) (z : ℕ) : single r b z ↔ single b r z := by
  unfold single; exact ne_comm

lemma N_comm (r b : ℕ → Bool) (z : ℕ) : N r b z = N b r z := by
  unfold N; congr 1; ext w; simp [single_comm]

/-- `N` at `z + 1` adds `z` if `z` is single. -/
lemma N_succ (r b : ℕ → Bool) (z : ℕ) : N r b (z + 1) = N r b z + if single r b z then 1 else 0 := by
  unfold N; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- `N` only sees sites below `z`. -/
lemma N_congr {r b r' b' : ℕ → Bool} {z : ℕ} (h : ∀ w < z, single r b w ↔ single r' b' w) :
    N r b z = N r' b' z := by
  unfold N; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hw, hs⟩ <;> exact ⟨hw, by first | exact (h w hw).1 hs | exact (h w hw).2 hs⟩


/-- If two states have the same single sites except at `a` and `a + 1`, where single status flips, then `N` has the
same parity at every `z ≥ a + 2`, and the same value at every `z ≤ a`. -/
lemma N_parity_flip2 {r b r' b' : ℕ → Bool} {a : ℕ}
    (hoth : ∀ w, w ≠ a → w ≠ a + 1 → (single r' b' w ↔ single r b w))
    (hfa : single r' b' a ↔ ¬ single r b a) (hfa1 : single r' b' (a + 1) ↔ ¬ single r b (a + 1)) :
    ∀ z, a + 2 ≤ z → N r' b' z % 2 = N r b z % 2 := by
  intro z hz
  induction z with
  | zero => omega
  | succ z ih =>
    rcases Nat.eq_or_lt_of_le hz with h | h
    · -- z + 1 = a + 2, i.e. z = a + 1
      have hz' : z = a + 1 := by omega
      subst hz'
      rw [N_succ, N_succ, N_succ r b (a + 1), N_succ r b a]
      have hlow : N r' b' a = N r b a := N_congr (fun w hw => hoth w (by omega) (by omega))
      rw [hlow]
      by_cases h1 : single r b a <;> by_cases h2 : single r b (a + 1) <;>
        simp [h1, h2, hfa, hfa1] <;> omega
    · have ih' := ih (by omega)
      have hzz := hoth z (by omega) (by omega)
      rw [N_succ, N_succ]
      by_cases hs : single r b z
      · rw [if_pos (hzz.2 hs), if_pos hs]; omega
      · rw [if_neg (fun h => hs (hzz.1 h)), if_neg hs]; omega

/-- The state after a red walker moves from `x` to `y`. -/
def moveR (r : ℕ → Bool) (x y : ℕ) : ℕ → Bool := Function.update (Function.update r x false) y true

variable {r b : ℕ → Bool} {x y : ℕ}

lemma moveR_apply_ne {z : ℕ} (hx : z ≠ x) (hy : z ≠ y) : moveR r x y z = r z := by
  simp [moveR, Function.update_apply, hx, hy]

lemma moveR_x (hxy : x ≠ y) : moveR r x y x = false := by simp [moveR, Function.update_apply, hxy]
lemma moveR_y : moveR r x y y = true := by simp [moveR]

/-- Adjacent sites. -/
def adj (x y : ℕ) : Prop := y = x + 1 ∨ x = y + 1

lemma adj_ne (h : adj x y) : x ≠ y := by rcases h with h | h <;> omega

/-- Vertical edge at a single site `z ∉ {x, y}`: colour kept, parity of `N` kept. -/
theorem vert_step (hadj : adj x y) (hrx : r x = true) (hry : r y = false) {z : ℕ} (hzx : z ≠ x)
    (hzy : z ≠ y) : moveR r x y z = r z ∧ N (moveR r x y) b z % 2 = N r b z % 2 := by
  refine ⟨moveR_apply_ne hzx hzy, ?_⟩
  have hxy := adj_ne hadj
  -- single status flips exactly at x and y
  have hfx : single (moveR r x y) b x ↔ ¬ single r b x := by
    simp only [single, moveR_x hxy, hrx]; cases b x <;> simp
  have hfy : single (moveR r x y) b y ↔ ¬ single r b y := by
    simp only [single, moveR_y, hry]; cases b y <;> simp
  have hoth : ∀ w, w ≠ x → w ≠ y → (single (moveR r x y) b w ↔ single r b w) := by
    intro w h1 h2; simp only [single, moveR_apply_ne h1 h2]
  rcases Nat.lt_or_ge z (min x y) with hz | hz
  · rw [N_congr (r' := r) (b' := b) (fun w hw => hoth w (by omega) (by omega))]
  · -- both x, y below z (they are adjacent and z is neither)
    have hxz : x < z := by rcases hadj with h | h <;> omega
    have hyz : y < z := by rcases hadj with h | h <;> omega
    rcases hadj with h | h
    · subst h
      exact N_parity_flip2 (fun w h1 h2 => hoth w h1 h2) hfx hfy z (by omega)
    · subst h
      exact N_parity_flip2 (fun w h1 h2 => hoth w h2 h1) hfy hfx z (by omega)

lemma N_eq_of_below {r' : ℕ → Bool} {z : ℕ} (h : ∀ w < z, r' w = r w) : N r' b z = N r b z :=
  N_congr (fun w hw => by simp only [single, h w hw])

/-- Adjacent single sites have `N` of opposite parity. -/
lemma adjacent_singles (hadj : adj x y) (hx : single r b x) (hy : single r b y) :
    (N r b x + N r b y) % 2 = 1 := by
  rcases hadj with h | h
  · subst h; rw [N_succ, if_pos hx]; omega
  · subst h; rw [N_succ, if_pos hy]; omega

/-- Edge of type (1,0): the mover alone leaves a single site for an empty one. -/
theorem edge10 (hadj : adj x y) (hrx : r x = true) (hbx : b x = false) (hry : r y = false)
    (hby : b y = false) : moveR r x y y = r x ∧ N (moveR r x y) b y = N r b x := by
  have hxy := adj_ne hadj
  refine ⟨by rw [moveR_y, hrx], ?_⟩
  rcases hadj with h | h
  · subst h
    rw [N_succ, N_eq_of_below (fun w hw => moveR_apply_ne (by omega) (by omega))]
    have : ¬ single (moveR r x (x + 1)) b x := by simp [single, moveR_x hxy, hbx]
    rw [if_neg this]; rfl
  · subst h
    rw [N_eq_of_below (fun w hw => moveR_apply_ne (by omega) (by omega)), N_succ]
    have : ¬ single r b y := by simp [single, hry, hby]
    rw [if_neg this]; rfl

/-- Edge of type (2,1): the mover leaves a double site for a single site of the other colour; the remaining
singles at `x` (after) and `y` (before) have the same colour and the same `N`. -/
theorem edge21 (hadj : adj x y) (hrx : r x = true) (hbx : b x = true) (hry : r y = false)
    (hby : b y = true) : moveR r x y x = r y ∧ N (moveR r x y) b x = N r b y := by
  have hxy := adj_ne hadj
  refine ⟨by rw [moveR_x hxy, hry], ?_⟩
  rcases hadj with h | h
  · subst h
    rw [N_eq_of_below (fun w hw => moveR_apply_ne (by omega) (by omega)), N_succ]
    have : ¬ single r b x := by simp [single, hrx, hbx]
    rw [if_neg this]; rfl
  · subst h
    rw [N_succ, N_eq_of_below (fun w hw => moveR_apply_ne (by omega) (by omega))]
    have : ¬ single (moveR r (y + 1) y) b y := by simp [single, moveR_y, hby]
    rw [if_neg this]; rfl

/-- Edge of type (1,1): two adjacent singles of opposite colour merge (both ends before the move). -/
theorem edge11 (hadj : adj x y) (hrx : r x = true) (hbx : b x = false) (hry : r y = false)
    (hby : b y = true) : r x ≠ r y ∧ (N r b x + N r b y) % 2 = 1 :=
  ⟨by rw [hrx, hry]; decide,
   adjacent_singles hadj (by simp [single, hrx, hbx]) (by simp [single, hry, hby])⟩

/-- Edge of type (2,0): a double site splits into two adjacent singles of opposite colour (both ends after). -/
theorem edge20 (hadj : adj x y) (hrx : r x = true) (hbx : b x = true) (hry : r y = false)
    (hby : b y = false) :
    moveR r x y x ≠ moveR r x y y ∧ (N (moveR r x y) b x + N (moveR r x y) b y) % 2 = 1 := by
  have hxy := adj_ne hadj
  refine ⟨by rw [moveR_x hxy, moveR_y]; decide, adjacent_singles hadj ?_ ?_⟩
  · simp [single, moveR_x hxy, hbx]
  · simp [single, moveR_y, hby]

lemma eqvGen_const {V α : Type*} {E : V → V → Prop} (f : V → α) (hE : ∀ u v, E u v → f u = f v)
    {u v : V} (h : Relation.EqvGen E u v) : f u = f v := by
  induction h with
  | rel a c h => exact hE a c h
  | refl => rfl
  | symm a c _ ih => exact ih.symm
  | trans a c d _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Wall lemma, abstract form.** Let `φ v = colour v + N v (mod 2)` be preserved along every edge of a relation `E`
(the five lemmas above, and their colour-swapped versions, show this for the colourless picture). Then any two
`E`-connected vertices at which `N = 0` (wall marks) have the same colour. -/
theorem marks_same_colour {V : Type*} (E : V → V → Prop) (colour : V → Bool) (Nv : V → ℕ)
    (hE : ∀ u v, E u v → ((if colour u then 1 else 0) + Nv u) % 2 = ((if colour v then 1 else 0) + Nv v) % 2)
    {u v : V} (huv : Relation.EqvGen E u v) (hu : Nv u = 0) (hv : Nv v = 0) : colour u = colour v := by
  have key := eqvGen_const (fun w => ((if colour w then 1 else 0) + Nv w) % 2) hE huv
  rw [hu, hv] at key
  cases hcu : colour u <;> cases hcv : colour v <;> simp_all

/-! ## Histories and the colourless picture -/

/-- A state: red and blue occupancy. -/
abbrev State := (ℕ → Bool) × (ℕ → Bool)

/-- An event: the mover's colour (`blue = true` for blue), and its move `x → y` (`x = y = 0` is a wall loop). -/
structure Event where
  blue : Bool
  x : ℕ
  y : ℕ

/-- The mover's and the other colour's occupancy. -/
def mover (st : State) (ev : Event) : ℕ → Bool := if ev.blue then st.2 else st.1
def other (st : State) (ev : Event) : ℕ → Bool := if ev.blue then st.1 else st.2

/-- Legal events: the mover is at `x`; a wall loop at `0`, or a move to an adjacent site free of its colour. -/
def Event.legal (st : State) (ev : Event) : Prop :=
  mover st ev ev.x = true ∧ ((ev.x = 0 ∧ ev.y = 0) ∨ (adj ev.x ev.y ∧ mover st ev ev.y = false))

def Event.next (st : State) (ev : Event) : State :=
  if ev.x = ev.y then st
  else if ev.blue then (st.1, moveR st.2 ev.x ev.y) else (moveR st.1 ev.x ev.y, st.2)

/-- `φ` at site `z` of a state: colour (red = 1) plus `N`, mod 2. -/
def phi (st : State) (z : ℕ) : ℕ := ((if st.1 z then 1 else 0) + N st.1 st.2 z) % 2

lemma phi_swap {r b : ℕ → Bool} {z : ℕ} (h : single r b z) :
    ((if r z then 1 else 0) + N r b z) % 2 = (1 + (if b z then 1 else 0) + N b r z) % 2 := by
  rw [N_comm r b z]; unfold single at h
  cases hr : r z <;> cases hb : b z <;> simp_all <;> omega

/-- The edges contributed by one legal event from `st` to `Event.next st ev`, as pairs of (time offset, site):
offset `0` is before the event and `1` after. -/
inductive StepEdge (st : State) (ev : Event) : ℕ × ℕ → ℕ × ℕ → Prop
  | vert (z : ℕ) (hz : single st.1 st.2 z) (hne : ev.x = ev.y ∨ (z ≠ ev.x ∧ z ≠ ev.y)) :
      StepEdge st ev (0, z) (1, z)
  | e10 (hne : ev.x ≠ ev.y) (ho : other st ev ev.x = false) (ho' : other st ev ev.y = false) :
      StepEdge st ev (0, ev.x) (1, ev.y)
  | e21 (hne : ev.x ≠ ev.y) (ho : other st ev ev.x = true) (ho' : other st ev ev.y = true) :
      StepEdge st ev (0, ev.y) (1, ev.x)
  | e11 (hne : ev.x ≠ ev.y) (ho : other st ev ev.x = false) (ho' : other st ev ev.y = true) :
      StepEdge st ev (0, ev.x) (0, ev.y)
  | e20 (hne : ev.x ≠ ev.y) (ho : other st ev ev.x = true) (ho' : other st ev ev.y = false) :
      StepEdge st ev (1, ev.x) (1, ev.y)

/-- The state at offset `0` or `1`. -/
def at01 (st : State) (ev : Event) (i : ℕ) : State := if i = 0 then st else Event.next st ev

/-- **`φ` is preserved along every edge of one legal event** (both colours of mover). -/
theorem phi_step (st : State) (ev : Event) (hl : ev.legal st) {u v : ℕ × ℕ} (he : StepEdge st ev u v) :
    phi (at01 st ev u.1) u.2 = phi (at01 st ev v.1) v.2 := by
  obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
  · -- wall loop: the state does not change; only vertical edges exist
    have hxy : ev.x = ev.y := by omega
    cases he with
    | vert z hz hne => simp [at01, Event.next, hxy]
    | e10 hne => exact absurd hxy hne
    | e21 hne => exact absurd hxy hne
    | e11 hne => exact absurd hxy hne
    | e20 hne => exact absurd hxy hne
  have hxy := adj_ne hadj
  cases hb : ev.blue
  · -- red mover
    have hm : mover st ev = st.1 := by simp [mover, hb]
    have ho : other st ev = st.2 := by simp [other, hb]
    have hnext : Event.next st ev = (moveR st.1 ev.x ev.y, st.2) := by simp [Event.next, hxy, hb]
    rw [hm] at hmx hmy
    cases he with
    | vert z hz hne =>
      simp only [at01, if_pos, hnext, phi]
      rcases hne with h | ⟨h1, h2⟩
      · exact absurd h hxy
      · obtain ⟨hc, hN⟩ := vert_step (b := st.2) hadj hmx hmy h1 h2
        simp only [show (1 : ℕ) ≠ 0 by decide, if_false, hnext, hc]; omega
    | e10 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨hc, hN⟩ := edge10 hadj hmx h1 hmy h2
      simp [at01, hnext, phi, hc, hN]
    | e21 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨hc, hN⟩ := edge21 hadj hmx h1 hmy h2
      simp [at01, hnext, phi, hc, hN]
    | e11 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨hc, hN⟩ := edge11 hadj hmx h1 hmy h2
      simp only [at01, phi, if_pos]
      rw [hmx, hmy] at hc ⊢; simp; omega
    | e20 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨hc, hN⟩ := edge20 hadj hmx h1 hmy h2
      simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false, hnext, phi]
      rw [moveR_x hxy, moveR_y] at hc ⊢; simp; omega
  · -- blue mover: apply the red lemmas with the colours exchanged
    have hm : mover st ev = st.2 := by simp [mover, hb]
    have ho : other st ev = st.1 := by simp [other, hb]
    have hnext : Event.next st ev = (st.1, moveR st.2 ev.x ev.y) := by simp [Event.next, hxy, hb]
    rw [hm] at hmx hmy
    cases he with
    | vert z hz hne =>
      rcases hne with h | ⟨h1, h2⟩
      · exact absurd h hxy
      · obtain ⟨-, hN⟩ := vert_step (b := st.1) hadj hmx hmy h1 h2
        simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false, if_pos, hnext, phi]
        rw [N_comm st.1 st.2, N_comm st.1 (moveR st.2 ev.x ev.y)]; omega
    | e10 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨-, hN⟩ := edge10 (b := st.1) hadj hmx h1 hmy h2
      simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false, if_pos, hnext, phi, h1, h2]
      rw [N_comm st.1 st.2, N_comm st.1 (moveR st.2 ev.x ev.y), hN]
    | e21 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨-, hN⟩ := edge21 (b := st.1) hadj hmx h1 hmy h2
      simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false, if_pos, hnext, phi, h1, h2]
      rw [N_comm st.1 st.2, N_comm st.1 (moveR st.2 ev.x ev.y), hN]
    | e11 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨-, hN⟩ := edge11 (b := st.1) hadj hmx h1 hmy h2
      simp only [at01, if_pos, phi, h1, h2]
      rw [N_comm st.1 st.2 ev.x, N_comm st.1 st.2 ev.y]; simp; omega
    | e20 hne h1 h2 =>
      rw [ho] at h1 h2
      obtain ⟨-, hN⟩ := edge20 (b := st.1) hadj hmx h1 hmy h2
      simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false, hnext, phi, h1, h2]
      rw [N_comm st.1 (moveR st.2 ev.x ev.y) ev.x, N_comm st.1 (moveR st.2 ev.x ev.y) ev.y]; simp; omega

/-! ## The wall lemma for a history -/

/-- The state after the first `t` events. -/
def states (start : State) (h : List Event) (t : ℕ) : State := (h.take t).foldl Event.next start

lemma states_succ (start : State) (h : List Event) (t : ℕ) (ht : t < h.length) :
    states start h (t + 1) = Event.next (states start h t) h[t] := by
  unfold states
  rw [List.take_add_one, List.getElem?_eq_getElem ht, List.foldl_append]
  rfl

/-- A history is legal if every event is legal in the state before it. -/
def Legal (start : State) (h : List Event) : Prop :=
  ∀ t (ht : t < h.length), (h[t]).legal (states start h t)

/-- The edges of the colourless picture of a history, on vertices `(time, site)`. -/
def HEdge (start : State) (h : List Event) (a c : ℕ × ℕ) : Prop :=
  ∃ t, ∃ ht : t < h.length, ∃ u v, StepEdge (states start h t) h[t] u v ∧
    a = (t + u.1, u.2) ∧ c = (t + v.1, v.2)

lemma at01_eq (start : State) (h : List Event) (t : ℕ) (ht : t < h.length) (i : ℕ) (hi : i = 0 ∨ i = 1) :
    at01 (states start h t) h[t] i = states start h (t + i) := by
  rcases hi with rfl | rfl
  · simp [at01]
  · simp [at01, states_succ start h t ht]

lemma StepEdge.offsets {st : State} {ev : Event} {u v : ℕ × ℕ} (he : StepEdge st ev u v) :
    (u.1 = 0 ∨ u.1 = 1) ∧ (v.1 = 0 ∨ v.1 = 1) := by
  cases he <;> simp

/-- `φ` is constant along the edges of a legal history. -/
theorem phi_hedge {start : State} {h : List Event} (hl : Legal start h) {a c : ℕ × ℕ}
    (he : HEdge start h a c) : phi (states start h a.1) a.2 = phi (states start h c.1) c.2 := by
  obtain ⟨t, ht, u, v, hs, rfl, rfl⟩ := he
  have := phi_step _ _ (hl t ht) hs
  obtain ⟨hu, hv⟩ := hs.offsets
  rw [at01_eq start h t ht u.1 hu, at01_eq start h t ht v.1 hv] at this
  exact this

/-- **Wall lemma (Lemma 3 of the note).** In a legal history, any two vertices at the wall site `0` that lie in one
component of the colourless picture carry the same colour. In particular all marked wall loops on one cycle have
the same colour. -/
theorem wall_lemma {start : State} {h : List Event} (hl : Legal start h) {t t' : ℕ}
    (hconn : Relation.EqvGen (HEdge start h) (t, 0) (t', 0)) :
    (states start h t).1 0 = (states start h t').1 0 := by
  have key := eqvGen_const (fun w : ℕ × ℕ => phi (states start h w.1) w.2)
    (fun a c he => phi_hedge hl he) hconn
  simp only [phi, N, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero] at key
  revert key
  cases (states start h t).1 0 <;> cases (states start h t').1 0 <;> simp

end WilfInvolution
