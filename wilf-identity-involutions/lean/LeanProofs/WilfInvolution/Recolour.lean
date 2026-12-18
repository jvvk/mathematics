import LeanProofs.WilfInvolution.Wall

/-!
# Wilf's identity for even `k`: recolouring along curves (the involution's legality)

`swapAt f st` exchanges red and blue at every single site `z` with `f z = true`. If the flags `f0` (before an event)
and `f1` (after it) agree along every edge of the colourless picture of that event, then the recoloured states are
again joined by a legal event at the same sites (`recolour_step`). Its colour is the old colour, flipped exactly when
the event's own curve is recoloured; in particular a wall loop at a single site changes colour iff that site is
flagged, and a wall loop at a double site keeps its colour.
-/

namespace WilfInvolution

/-- Swap the colours at the flagged single sites. -/
def swapAt (f : ℕ → Bool) (st : State) : State :=
  (fun z => if f z && (st.1 z != st.2 z) then st.2 z else st.1 z,
   fun z => if f z && (st.1 z != st.2 z) then st.1 z else st.2 z)

/-- Flags at offset `0` / `1`. -/
def flagAt (f0 f1 : ℕ → Bool) (u : ℕ × ℕ) : Bool := if u.1 = 0 then f0 u.2 else f1 u.2

/-- The flag deciding whether the event's mover changes colour. -/
def pivot (st : State) (ev : Event) (f0 f1 : ℕ → Bool) : Bool :=
  if ev.x = ev.y then (f0 0 && (st.1 0 != st.2 0))
  else match other st ev ev.x, other st ev ev.y with
    | false, false => f0 ev.x
    | true, true => f0 ev.y
    | false, true => f0 ev.x
    | true, false => f1 ev.y

/-- The recoloured event. -/
def recolourEv (st : State) (ev : Event) (f0 f1 : ℕ → Bool) : Event :=
  { blue := xor ev.blue (pivot st ev f0 f1), x := ev.x, y := ev.y }

lemma moveR_apply (r : ℕ → Bool) (x y z : ℕ) :
    moveR r x y z = if z = y then true else if z = x then false else r z := by
  simp only [moveR, Function.update_apply]

/-- **One event, red mover, ordinary move.** -/
theorem recolour_step_red_move (r b : ℕ → Bool) (x y : ℕ) (hadj : adj x y) (hrx : r x = true)
    (hry : r y = false) (f0 f1 : ℕ → Bool)
    (hvert : ∀ z, z ≠ x → z ≠ y → r z ≠ b z → f0 z = f1 z)
    (hcons : ∀ u v, StepEdge (r, b) ⟨false, x, y⟩ u v → flagAt f0 f1 u = flagAt f0 f1 v) :
    let ev' := recolourEv (r, b) ⟨false, x, y⟩ f0 f1
    ev'.legal (swapAt f0 (r, b)) ∧
      Event.next (swapAt f0 (r, b)) ev' = swapAt f1 (moveR r x y, b) := by
  intro ev'
  have hxy := adj_ne hadj
  -- the special edge of this move
  have hsp : (b x = false → b y = false → f0 x = f1 y) ∧ (b x = true → b y = true → f0 y = f1 x) ∧
      (b x = false → b y = true → f0 x = f0 y) ∧ (b x = true → b y = false → f1 x = f1 y) := by
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have := hcons _ _ (StepEdge.e10 (st := (r, b)) (ev := ⟨false, x, y⟩) hxy (by simp [other, h1]) (by simp [other, h2]))
      simpa [flagAt] using this
    · have := hcons _ _ (StepEdge.e21 (st := (r, b)) (ev := ⟨false, x, y⟩) hxy (by simp [other, h1]) (by simp [other, h2]))
      simpa [flagAt] using this
    · have := hcons _ _ (StepEdge.e11 (st := (r, b)) (ev := ⟨false, x, y⟩) hxy (by simp [other, h1]) (by simp [other, h2]))
      simpa [flagAt] using this
    · have := hcons _ _ (StepEdge.e20 (st := (r, b)) (ev := ⟨false, x, y⟩) hxy (by simp [other, h1]) (by simp [other, h2]))
      simpa [flagAt] using this
  have hpiv : pivot (r, b) ⟨false, x, y⟩ f0 f1 =
      (match b x, b y with | false, false => f0 x | true, true => f0 y | false, true => f0 x | true, false => f1 y) := by
    simp [pivot, hxy, other]
  obtain ⟨h10, h21, h11, h20⟩ := hsp
  refine ⟨?_, ?_⟩
  · -- legality
    refine ⟨?_, Or.inr ⟨hadj, ?_⟩⟩ <;>
    · simp only [ev', recolourEv, hpiv, mover, swapAt]
      cases hbx : b x <;> cases hby : b y <;> cases h0x : f0 x <;> cases h0y : f0 y <;>
        cases h1x : f1 x <;> cases h1y : f1 y <;> simp_all
  · -- next state
    have hne : ev'.x ≠ ev'.y := by simp [ev', recolourEv, hxy]
    simp only [Event.next, if_neg hne]
    have hoff : ∀ z, z ≠ x → z ≠ y →
        (swapAt f0 (r, b)).1 z = (swapAt f1 (moveR r x y, b)).1 z ∧
        (swapAt f0 (r, b)).2 z = (swapAt f1 (moveR r x y, b)).2 z := by
      intro z hzx hzy
      simp only [swapAt, moveR_apply, if_neg hzx, if_neg hzy]
      by_cases hs : r z = b z
      · simp [hs]
      · rw [hvert z hzx hzy hs]; exact ⟨rfl, rfl⟩
    -- the pivot, as a function of the six relevant flags
    set c := pivot (r, b) ⟨false, x, y⟩ f0 f1 with hc
    have hcv : c = (match b x, b y with
        | false, false => f0 x | true, true => f0 y | false, true => f0 x | true, false => f1 y) := hpiv
    have hblue : ev'.blue = c := by simp [ev', recolourEv, hc]
    rw [hblue]
    -- values at x and at y, by a finite check over the six flags
    have bool_x : ∀ bx by_ a0 a0' a1 a1' : Bool,
        (bx = false → by_ = false → a0 = a1') → (bx = true → by_ = true → a0' = a1) →
        (bx = false → by_ = true → a0 = a0') → (bx = true → by_ = false → a1 = a1') →
        let cc := (match bx, by_ with | false, false => a0 | true, true => a0' | false, true => a0 | true, false => a1')
        ((if cc then (if a0 && (true != bx) then bx else true) else false) =
            (if a1 && (false != bx) then bx else false)) ∧
        ((if cc then false else (if a0 && (true != bx) then true else bx)) =
            (if a1 && (false != bx) then false else bx)) ∧
        ((if cc then (if a0' && (false != by_) then by_ else false) else true) =
            (if a1' && (true != by_) then by_ else true)) ∧
        ((if cc then true else (if a0' && (false != by_) then false else by_)) =
            (if a1' && (true != by_) then true else by_)) := by decide
    obtain ⟨ex1, ex2, ey1, ey2⟩ := bool_x (b x) (b y) (f0 x) (f0 y) (f1 x) (f1 y) h10 h21 h11 h20
    rw [← hcv] at ex1 ex2 ey1 ey2
    have hyx : y ≠ x := Ne.symm hxy
    have hevx : ev'.x = x := rfl
    have hevy : ev'.y = y := rfl
    rw [hevx, hevy]
    cases hcb : c
    · simp only [if_false, Bool.false_eq_true]
      ext z
      · by_cases hzy : z = y
        · rw [hzy]; rw [hcb] at ey1; simp only [moveR_apply, if_pos rfl, swapAt, hry]; simpa [hcb] using ey1
        · by_cases hzx : z = x
          · rw [hzx]; rw [hcb] at ex1; simp only [moveR_apply, if_neg hxy, if_pos rfl, swapAt, hrx]
            simpa [hcb] using ex1
          · simp only [moveR_apply, if_neg hzy, if_neg hzx]; exact (hoff z hzx hzy).1
      · by_cases hzy : z = y
        · rw [hzy]; rw [hcb] at ey2; simp only [swapAt, moveR_apply, if_pos rfl, hry]; simpa [hcb] using ey2
        · by_cases hzx : z = x
          · rw [hzx]; rw [hcb] at ex2; simp only [swapAt, moveR_apply, if_neg hxy, if_pos rfl, hrx]
            simpa [hcb] using ex2
          · exact (hoff z hzx hzy).2
    · simp only [if_true]
      ext z
      · by_cases hzy : z = y
        · rw [hzy]; rw [hcb] at ey1; simp only [swapAt, moveR_apply, if_pos rfl, hry]; simpa [hcb] using ey1
        · by_cases hzx : z = x
          · rw [hzx]; rw [hcb] at ex1; simp only [swapAt, moveR_apply, if_neg hxy, if_pos rfl, hrx]
            simpa [hcb] using ex1
          · exact (hoff z hzx hzy).1
      · by_cases hzy : z = y
        · rw [hzy]; rw [hcb] at ey2; simp only [moveR_apply, if_pos rfl, swapAt, hry]; simpa [hcb] using ey2
        · by_cases hzx : z = x
          · rw [hzx]; rw [hcb] at ex2; simp only [moveR_apply, if_neg hxy, if_pos rfl, swapAt, hrx]
            simpa [hcb] using ex2
          · simp only [moveR_apply, if_neg hzy, if_neg hzx]; exact (hoff z hzx hzy).2

/-- **One event, red mover, wall loop.** -/
theorem recolour_step_red_loop (r b : ℕ → Bool) (hr0 : r 0 = true) (f0 f1 : ℕ → Bool)
    (hvert : ∀ z, r z ≠ b z → f0 z = f1 z) :
    let ev' := recolourEv (r, b) ⟨false, 0, 0⟩ f0 f1
    ev'.legal (swapAt f0 (r, b)) ∧ Event.next (swapAt f0 (r, b)) ev' = swapAt f1 (r, b) := by
  intro ev'
  have hpiv : pivot (r, b) ⟨false, 0, 0⟩ f0 f1 = (f0 0 && (r 0 != b 0)) := by simp [pivot]
  refine ⟨⟨?_, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  · simp only [ev', recolourEv, hpiv, mover, swapAt, hr0]
    cases hb : b 0 <;> cases hf : f0 0 <;> simp [hb, hf, hr0]
  · simp only [Event.next, show ev'.x = ev'.y from rfl, if_true]
    ext z
    · simp only [swapAt]; by_cases hs : r z = b z
      · simp [hs]
      · rw [hvert z hs]
    · simp only [swapAt]; by_cases hs : r z = b z
      · simp [hs]
      · rw [hvert z hs]

/-! ## Colour symmetry -/

def Event.flip (ev : Event) : Event := { ev with blue := !ev.blue }

lemma mover_flip (st : State) (ev : Event) : mover st.swap ev.flip = mover st ev := by
  cases h : ev.blue <;> simp [mover, Event.flip, h]

lemma other_flip (st : State) (ev : Event) : other st.swap ev.flip = other st ev := by
  cases h : ev.blue <;> simp [other, Event.flip, h]

lemma legal_flip (st : State) (ev : Event) : ev.flip.legal st.swap ↔ ev.legal st := by
  simp only [Event.legal, mover_flip]; rfl

lemma next_flip (st : State) (ev : Event) : Event.next st.swap ev.flip = (Event.next st ev).swap := by
  unfold Event.next
  by_cases h : ev.x = ev.y
  · simp [Event.flip, h]
  · cases hb : ev.blue <;> simp [Event.flip, h, hb]

lemma swapAt_swap (f : ℕ → Bool) (st : State) : swapAt f st.swap = (swapAt f st).swap := by
  ext z <;> simp only [swapAt, Prod.fst_swap, Prod.snd_swap] <;>
    cases f z <;> cases st.1 z <;> cases st.2 z <;> rfl

lemma single_swap (st : State) (z : ℕ) : single st.swap.1 st.swap.2 z ↔ single st.1 st.2 z :=
  single_comm _ _ _ |>.symm

lemma flip_flip (ev : Event) : ev.flip.flip = ev := by cases ev; simp [Event.flip]

lemma stepEdge_of_flip {st : State} {ev : Event} {u v : ℕ × ℕ} (h : StepEdge st.swap ev.flip u v) :
    StepEdge st ev u v := by
  cases h with
  | vert z hz hne => exact StepEdge.vert z ((single_swap st z).1 hz) hne
  | e10 hne h1 h2 => rw [other_flip] at h1 h2; exact StepEdge.e10 hne h1 h2
  | e21 hne h1 h2 => rw [other_flip] at h1 h2; exact StepEdge.e21 hne h1 h2
  | e11 hne h1 h2 => rw [other_flip] at h1 h2; exact StepEdge.e11 hne h1 h2
  | e20 hne h1 h2 => rw [other_flip] at h1 h2; exact StepEdge.e20 hne h1 h2

lemma stepEdge_flip {st : State} {ev : Event} {u v : ℕ × ℕ} :
    StepEdge st.swap ev.flip u v ↔ StepEdge st ev u v := by
  refine ⟨stepEdge_of_flip, fun h => ?_⟩
  apply stepEdge_of_flip
  rw [Prod.swap_swap, flip_flip]; exact h

lemma pivot_flip (st : State) (ev : Event) (f0 f1 : ℕ → Bool) :
    pivot st.swap ev.flip f0 f1 = pivot st ev f0 f1 := by
  unfold pivot
  have hx : ev.flip.x = ev.x := rfl
  have hy : ev.flip.y = ev.y := rfl
  rw [other_flip, hx, hy]
  by_cases h : ev.x = ev.y
  · simp only [h, if_true, Prod.fst_swap, Prod.snd_swap]; cases st.1 0 <;> cases st.2 0 <;> rfl
  · simp only [h, if_false]

lemma recolourEv_flip (st : State) (ev : Event) (f0 f1 : ℕ → Bool) :
    recolourEv st.swap ev.flip f0 f1 = (recolourEv st ev f0 f1).flip := by
  unfold recolourEv
  rw [pivot_flip]
  simp only [Event.flip]
  cases ev.blue <;> cases pivot st ev f0 f1 <;> rfl

/-- **Recolouring one event.** If the flags agree along every edge of the event's colourless picture, the recoloured
states are joined by the legal event `recolourEv`. -/
theorem recolour_step (st : State) (ev : Event) (hl : ev.legal st) (f0 f1 : ℕ → Bool)
    (hcons : ∀ u v, StepEdge st ev u v → flagAt f0 f1 u = flagAt f0 f1 v) :
    (recolourEv st ev f0 f1).legal (swapAt f0 st) ∧
      Event.next (swapAt f0 st) (recolourEv st ev f0 f1) = swapAt f1 (Event.next st ev) := by
  -- reduce to a red mover
  suffices red : ∀ (st : State) (ev : Event), ev.blue = false → ev.legal st →
      (∀ u v, StepEdge st ev u v → flagAt f0 f1 u = flagAt f0 f1 v) →
      (recolourEv st ev f0 f1).legal (swapAt f0 st) ∧
        Event.next (swapAt f0 st) (recolourEv st ev f0 f1) = swapAt f1 (Event.next st ev) by
    cases hb : ev.blue
    · exact red st ev hb hl hcons
    · have h := red st.swap ev.flip (by simp [Event.flip, hb]) ((legal_flip st ev).2 hl)
        (fun u v he => hcons u v (stepEdge_flip.1 he))
      rw [recolourEv_flip, swapAt_swap, next_flip, next_flip, swapAt_swap, legal_flip] at h
      refine ⟨h.1, ?_⟩
      have h2 := congrArg Prod.swap h.2
      simpa using h2
  intro st ev hb hl hcons
  obtain ⟨r, b⟩ := st
  obtain ⟨blue, x, y⟩ := ev
  simp only at hb; subst hb
  have hm : mover (r, b) ⟨false, x, y⟩ = r := rfl
  obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
  · obtain ⟨hx0, hy0⟩ := hloop
    simp only at hx0 hy0; subst hx0; subst hy0
    rw [hm] at hmx
    have hvert : ∀ z, r z ≠ b z → f0 z = f1 z := fun z hz => by
      have := hcons _ _ (StepEdge.vert (st := (r, b)) (ev := ⟨false, 0, 0⟩) z hz (Or.inl rfl))
      simpa [flagAt] using this
    have h := recolour_step_red_loop r b hmx f0 f1 hvert
    refine ⟨h.1, ?_⟩
    rw [h.2]; simp [Event.next]
  · rw [hm] at hmx hmy
    have hvert : ∀ z, z ≠ x → z ≠ y → r z ≠ b z → f0 z = f1 z := fun z h1 h2 hz => by
      have := hcons _ _ (StepEdge.vert (st := (r, b)) (ev := ⟨false, x, y⟩) z hz (Or.inr ⟨h1, h2⟩))
      simpa [flagAt] using this
    have h := recolour_step_red_move r b x y hadj hmx hmy f0 f1 hvert hcons
    refine ⟨h.1, ?_⟩
    rw [h.2]; simp [Event.next, adj_ne hadj]

/-! ## Recolouring a whole history along a union of curves -/

/-- Recolour every event of `h`, using flags `K (t, z)` at time `t`. -/
def recolourHist (start : State) (h : List Event) (K : ℕ × ℕ → Bool) : List Event :=
  h.mapIdx fun t ev => recolourEv (states start h t) ev (fun z => K (t, z)) (fun z => K (t + 1, z))

lemma recolourHist_length (start : State) (h : List Event) (K : ℕ × ℕ → Bool) :
    (recolourHist start h K).length = h.length := by simp [recolourHist]

lemma recolourHist_get (start : State) (h : List Event) (K : ℕ × ℕ → Bool) (t : ℕ) (ht : t < h.length) :
    (recolourHist start h K)[t]'(by rw [recolourHist_length]; exact ht) =
      recolourEv (states start h t) h[t] (fun z => K (t, z)) (fun z => K (t + 1, z)) := by
  simp [recolourHist]

lemma states_le (start : State) (h : List Event) (t : ℕ) (ht : h.length ≤ t) :
    states start h t = states start h h.length := by
  simp [states, List.take_of_length_le ht]

/-- **Recolouring along curves.** If the flags `K` are constant along every edge of the colourless picture and the
start has no single sites, recolouring gives a legal history whose states are the recoloured states. -/
theorem recolour_hist {start : State} {h : List Event} (hl : Legal start h) (K : ℕ × ℕ → Bool)
    (hK : ∀ a c, HEdge start h a c → K a = K c) (hstart : ∀ z, ¬ single start.1 start.2 z) :
    Legal start (recolourHist start h K) ∧
      ∀ t ≤ h.length, states start (recolourHist start h K) t = swapAt (fun z => K (t, z)) (states start h t) := by
  have hcons : ∀ t (ht : t < h.length) u v, StepEdge (states start h t) h[t] u v →
      flagAt (fun z => K (t, z)) (fun z => K (t + 1, z)) u = flagAt (fun z => K (t, z)) (fun z => K (t + 1, z)) v := by
    intro t ht u v he
    obtain ⟨hu, hv⟩ := he.offsets
    have hE := hK _ _ ⟨t, ht, u, v, he, rfl, rfl⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [flagAt]
  have hst : ∀ t ≤ h.length,
      states start (recolourHist start h K) t = swapAt (fun z => K (t, z)) (states start h t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [states, List.take_zero, List.foldl_nil]
      ext z <;> simp only [swapAt] <;>
        · have := hstart z; unfold single at this
          have he : start.1 z = start.2 z := by simpa using this
          simp [he]
    | succ t ih =>
      intro ht
      have ht' : t < h.length := by omega
      have ht'' : t < (recolourHist start h K).length := by rw [recolourHist_length]; exact ht'
      rw [states_succ _ _ t ht'', ih (by omega), recolourHist_get _ _ _ t ht',
        (recolour_step _ _ (hl t ht') _ _ (hcons t ht')).2, ← states_succ _ _ t ht']
  refine ⟨fun t ht => ?_, hst⟩
  have ht' : t < h.length := by rw [recolourHist_length] at ht; exact ht
  rw [recolourHist_get _ _ _ t ht', hst t (by omega)]
  exact (recolour_step _ _ (hl t ht') _ _ (hcons t ht')).1

/-! ## The colourless picture is unchanged -/

lemma other_x (st : State) (ev : Event) (hm : mover st ev ev.x = true) :
    other st ev ev.x = (st.1 ev.x && st.2 ev.x) := by
  cases hb : ev.blue <;> simp_all [mover, other]

lemma other_y (st : State) (ev : Event) (hm : mover st ev ev.y = false) :
    other st ev ev.y = (st.1 ev.y || st.2 ev.y) := by
  cases hb : ev.blue <;> simp_all [mover, other]

lemma swapAt_and (f : ℕ → Bool) (st : State) (z : ℕ) :
    ((swapAt f st).1 z && (swapAt f st).2 z) = (st.1 z && st.2 z) := by
  simp only [swapAt]; cases f z <;> cases st.1 z <;> cases st.2 z <;> rfl

lemma swapAt_or (f : ℕ → Bool) (st : State) (z : ℕ) :
    ((swapAt f st).1 z || (swapAt f st).2 z) = (st.1 z || st.2 z) := by
  simp only [swapAt]; cases f z <;> cases st.1 z <;> cases st.2 z <;> rfl

lemma single_swapAt (f : ℕ → Bool) (st : State) (z : ℕ) :
    single (swapAt f st).1 (swapAt f st).2 z ↔ single st.1 st.2 z := by
  simp only [single, swapAt]; cases f z <;> cases st.1 z <;> cases st.2 z <;> simp

/-- The recoloured event has the same edges as the original one. -/
theorem stepEdge_recolour (st : State) (ev : Event) (hl : ev.legal st) (f0 f1 : ℕ → Bool)
    (hcons : ∀ u v, StepEdge st ev u v → flagAt f0 f1 u = flagAt f0 f1 v) {u v : ℕ × ℕ} :
    StepEdge (swapAt f0 st) (recolourEv st ev f0 f1) u v ↔ StepEdge st ev u v := by
  have hl' := (recolour_step st ev hl f0 f1 hcons).1
  have hx : (recolourEv st ev f0 f1).x = ev.x := rfl
  have hy : (recolourEv st ev f0 f1).y = ev.y := rfl
  -- occupancy types at x and y agree
  have key : ev.x ≠ ev.y →
      other (swapAt f0 st) (recolourEv st ev f0 f1) ev.x = other st ev ev.x ∧
      other (swapAt f0 st) (recolourEv st ev f0 f1) ev.y = other st ev ev.y := by
    intro hne
    obtain ⟨hmx, hloop | ⟨_, hmy⟩⟩ := hl
    · exact absurd (by omega) hne
    obtain ⟨hmx', hloop' | ⟨_, hmy'⟩⟩ := hl'
    · exact absurd (by rw [hx, hy] at hloop'; omega) hne
    rw [hx] at hmx'; rw [hy] at hmy'
    have a1 := other_x _ _ (by rw [hx]; exact hmx')
    have a2 := other_y _ _ (by rw [hy]; exact hmy')
    rw [hx] at a1; rw [hy] at a2
    rw [a1, a2, other_x st ev hmx, other_y st ev hmy, swapAt_and, swapAt_or]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h
    cases h with
    | vert z hz hne => exact StepEdge.vert z ((single_swapAt f0 st z).1 hz) hne
    | e10 hne h1 h2 => rw [hx, hy] at *; rw [(key hne).1] at h1; rw [(key hne).2] at h2
                       exact StepEdge.e10 hne h1 h2
    | e21 hne h1 h2 => rw [hx, hy] at *; rw [(key hne).1] at h1; rw [(key hne).2] at h2
                       exact StepEdge.e21 hne h1 h2
    | e11 hne h1 h2 => rw [hx, hy] at *; rw [(key hne).1] at h1; rw [(key hne).2] at h2
                       exact StepEdge.e11 hne h1 h2
    | e20 hne h1 h2 => rw [hx, hy] at *; rw [(key hne).1] at h1; rw [(key hne).2] at h2
                       exact StepEdge.e20 hne h1 h2
  · intro h
    cases h with
    | vert z hz hne => exact StepEdge.vert z ((single_swapAt f0 st z).2 hz) hne
    | e10 hne h1 h2 =>
      have := StepEdge.e10 (st := swapAt f0 st) (ev := recolourEv st ev f0 f1) hne
        (by rw [hx, (key hne).1]; exact h1) (by rw [hy, (key hne).2]; exact h2)
      simpa [hx, hy] using this
    | e21 hne h1 h2 =>
      have := StepEdge.e21 (st := swapAt f0 st) (ev := recolourEv st ev f0 f1) hne
        (by rw [hx, (key hne).1]; exact h1) (by rw [hy, (key hne).2]; exact h2)
      simpa [hx, hy] using this
    | e11 hne h1 h2 =>
      have := StepEdge.e11 (st := swapAt f0 st) (ev := recolourEv st ev f0 f1) hne
        (by rw [hx, (key hne).1]; exact h1) (by rw [hy, (key hne).2]; exact h2)
      simpa [hx, hy] using this
    | e20 hne h1 h2 =>
      have := StepEdge.e20 (st := swapAt f0 st) (ev := recolourEv st ev f0 f1) hne
        (by rw [hx, (key hne).1]; exact h1) (by rw [hy, (key hne).2]; exact h2)
      simpa [hx, hy] using this

/-- The colourless picture of the recoloured history is the same. -/
theorem hedge_recolour {start : State} {h : List Event} (hl : Legal start h) (K : ℕ × ℕ → Bool)
    (hK : ∀ a c, HEdge start h a c → K a = K c) (hstart : ∀ z, ¬ single start.1 start.2 z) (a c : ℕ × ℕ) :
    HEdge start (recolourHist start h K) a c ↔ HEdge start h a c := by
  have hst := (recolour_hist hl K hK hstart).2
  have hcons : ∀ t (ht : t < h.length) u v, StepEdge (states start h t) h[t] u v →
      flagAt (fun z => K (t, z)) (fun z => K (t + 1, z)) u = flagAt (fun z => K (t, z)) (fun z => K (t + 1, z)) v := by
    intro t ht u v he
    obtain ⟨hu, hv⟩ := he.offsets
    have hE := hK _ _ ⟨t, ht, u, v, he, rfl, rfl⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [flagAt]
  constructor
  · rintro ⟨t, ht, u, v, he, rfl, rfl⟩
    have ht' : t < h.length := by rw [recolourHist_length] at ht; exact ht
    rw [recolourHist_get _ _ _ t ht', hst t (by omega)] at he
    exact ⟨t, ht', u, v, (stepEdge_recolour _ _ (hl t ht') _ _ (hcons t ht')).1 he, rfl, rfl⟩
  · rintro ⟨t, ht, u, v, he, rfl, rfl⟩
    have ht' : t < (recolourHist start h K).length := by rw [recolourHist_length]; exact ht
    refine ⟨t, ht', u, v, ?_, rfl, rfl⟩
    rw [recolourHist_get _ _ _ t ht, hst t (by omega)]
    exact (stepEdge_recolour _ _ (hl t ht) _ _ (hcons t ht)).2 he

/-! ## Counting red loops -/

instance : Inhabited Event := ⟨⟨false, 0, 0⟩⟩

/-- A red wall loop. -/
def redLoop (ev : Event) : Bool := decide (ev.x = ev.y) && !ev.blue

/-- Number of red wall loops of a history. -/
def redLoops (h : List Event) : ℕ := ((Finset.range h.length).filter fun t => redLoop (h.getD t default) = true).card

/-- Wall marks: loops at a single site `0`. -/
def marks (start : State) (h : List Event) : Finset ℕ :=
  (Finset.range h.length).filter fun t => (h.getD t default).x = (h.getD t default).y ∧
    single (states start h t).1 (states start h t).2 0

/-- Double loops: loops at a doubly occupied site `0`. -/
def doubleLoops (start : State) (h : List Event) : Finset ℕ :=
  (Finset.range h.length).filter fun t => (h.getD t default).x = (h.getD t default).y ∧
    ¬ single (states start h t).1 (states start h t).2 0

/-- A finite set closed under an equivalence whose classes (inside a bigger set) are even is even. -/
lemma even_card_of_closed {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (hr : Equivalence r) (M : Finset α) (hclass : ∀ a ∈ M, Even (M.filter (r a)).card) :
    ∀ R : Finset α, R ⊆ M → (∀ a ∈ R, ∀ b ∈ M, r a b → b ∈ R) → Even R.card := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hRM hcl
    rcases R.eq_empty_or_nonempty with hR | ⟨a, ha⟩
    · rw [hR]; simp
    · set C := M.filter (r a) with hC
      have hCR : C ⊆ R := fun b hb => by
        rw [hC, Finset.mem_filter] at hb; exact hcl a ha b hb.1 hb.2
      have haC : a ∈ C := by rw [hC, Finset.mem_filter]; exact ⟨hRM ha, hr.refl a⟩
      have hlt : R \ C ⊂ R := Finset.sdiff_ssubset hCR ⟨a, haC⟩
      have hrest := ih (R \ C) hlt (fun b hb => hRM (Finset.mem_sdiff.1 hb).1) (by
        intro b hb c hc hbc
        rw [Finset.mem_sdiff] at hb ⊢
        refine ⟨hcl b hb.1 c hc hbc, fun hcC => hb.2 ?_⟩
        rw [hC, Finset.mem_filter] at hcC ⊢
        exact ⟨hRM hb.1, hr.trans hcC.2 (hr.symm hbc)⟩)
      have := Finset.card_sdiff_add_card_eq_card hCR
      rw [← this]
      exact Even.add hrest (hclass a (hRM ha))

lemma getD_eq_get (h : List Event) (t : ℕ) (ht : t < h.length) : h.getD t default = h[t] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

open Classical in
/-- **Fixed points are positive.** In a legal history from a start without single sites, with no double loops and
an even number of marks on every component of the colourless picture, the number of red wall loops is even. -/
theorem redLoops_even {start : State} {h : List Event} (hl : Legal start h)
    (hnd : doubleLoops start h = ∅)
    (heven : ∀ t ∈ marks start h,
      Even ((marks start h).filter fun t' => Relation.EqvGen (HEdge start h) (t, 0) (t', 0)).card) :
    Even (redLoops h) := by
  classical
  set M := marks start h
  set R := M.filter fun t => (states start h t).1 0 = true
  -- red loops are exactly the marks whose single walker at 0 is red
  have hR : (Finset.range h.length).filter (fun t => redLoop (h.getD t default) = true) = R := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, R, M, marks]
    constructor
    · rintro ⟨ht, hred⟩
      rw [getD_eq_get h t ht] at hred ⊢
      simp only [redLoop, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hred
      obtain ⟨hloop, hblue⟩ := hred
      obtain ⟨hmx, hl0 | ⟨hadj, _⟩⟩ := hl t ht
      · have hx0 := hl0.1
        have hsingle : single (states start h t).1 (states start h t).2 0 := by
          by_contra hns
          have : t ∈ doubleLoops start h := by
            simp only [doubleLoops, Finset.mem_filter, Finset.mem_range, getD_eq_get h t ht]
            exact ⟨ht, hloop, hns⟩
          rw [hnd] at this; simp at this
        simp only [mover, hblue] at hmx
        rw [hx0] at hmx
        exact ⟨⟨ht, hloop, hsingle⟩, by simpa using hmx⟩
      · exact absurd hloop (adj_ne hadj)
    · rintro ⟨⟨ht, hloop, hsingle⟩, hred0⟩
      refine ⟨ht, ?_⟩
      rw [getD_eq_get h t ht] at hloop ⊢
      obtain ⟨hmx, hl0 | ⟨hadj, _⟩⟩ := hl t ht
      · simp only [redLoop, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨hloop, ?_⟩
        rw [hl0.1] at hmx
        cases hb : h[t].blue
        · rfl
        · simp only [mover, hb, if_true] at hmx
          exact absurd (by unfold single at hsingle; rw [hred0, hmx] at hsingle; exact hsingle) (by simp)
      · exact absurd hloop (adj_ne hadj)
  have hcard : redLoops h = R.card := by unfold redLoops; rw [hR]
  rw [hcard]
  have heq : Equivalence fun t t' : ℕ => Relation.EqvGen (HEdge start h) (t, 0) (t', 0) :=
    ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩
  exact even_card_of_closed _ heq M (fun a ha => by convert heven a ha) R (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    simp only [R, Finset.mem_filter] at ha ⊢
    refine ⟨hb, ?_⟩
    rw [← wall_lemma hl hab]; exact ha.2)

/-- Recolouring changes the red-loop count by the number of flagged marks, mod 2. -/
theorem redLoops_recolour {start : State} {h : List Event} (hl : Legal start h) (K : ℕ × ℕ → Bool)
    (hK : ∀ a c, HEdge start h a c → K a = K c) (hstart : ∀ z, ¬ single start.1 start.2 z) :
    (redLoops (recolourHist start h K)) % 2 =
      (redLoops h + ((marks start h).filter fun t => K (t, 0) = true).card) % 2 := by
  classical
  -- pointwise: the new red-loop indicator is the old one xor (mark and flagged)
  have hpt : ∀ t (ht : t < h.length),
      redLoop ((recolourHist start h K).getD t default) =
        xor (redLoop (h.getD t default))
          (decide ((h.getD t default).x = (h.getD t default).y ∧
            single (states start h t).1 (states start h t).2 0) && K (t, 0)) := by
    intro t ht
    have ht' : t < (recolourHist start h K).length := by rw [recolourHist_length]; exact ht
    rw [getD_eq_get _ t ht', recolourHist_get _ _ _ t ht, getD_eq_get h t ht]
    simp only [redLoop, recolourEv, pivot]
    by_cases hxy : h[t].x = h[t].y
    · have hx0 : h[t].x = 0 := by
        obtain ⟨_, hl0 | ⟨hadj, _⟩⟩ := hl t ht
        · exact hl0.1
        · exact absurd hxy (adj_ne hadj)
      simp only [hxy, if_true, decide_true, Bool.true_and, true_and]
      unfold single
      cases h[t].blue <;> cases K (t, 0) <;>
        rcases Bool.eq_false_or_eq_true ((states start h t).1 0) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true ((states start h t).2 0) with h2 | h2 <;> simp [h1, h2]
    · simp [hxy]
  -- sum the indicators mod 2
  have cfi : ∀ (P : ℕ → Prop) [DecidablePred P] (a : ℕ) (S : Finset ℕ), a ∉ S →
      ((insert a S).filter P).card = (S.filter P).card + if P a then 1 else 0 := by
    intro P _ a S haS
    rw [Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (fun h => haS (Finset.mem_filter.1 h).1)]
    · simp
  have hsum : ∀ (S : Finset ℕ), (∀ t ∈ S, t < h.length) →
      ((S.filter fun t => redLoop ((recolourHist start h K).getD t default) = true).card) % 2 =
        ((S.filter fun t => redLoop (h.getD t default) = true).card +
          (S.filter fun t => t ∈ marks start h ∧ K (t, 0) = true).card) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S haS ih =>
      intro hS
      have ha := hS a (Finset.mem_insert_self _ _)
      have ih' := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
      rw [cfi _ a S haS, cfi _ a S haS, cfi _ a S haS]
      have hm : a ∈ marks start h ↔ ((h.getD a default).x = (h.getD a default).y ∧
          single (states start h a).1 (states start h a).2 0) := by
        simp [marks, Finset.mem_filter, Finset.mem_range, ha]
      have hp := hpt a ha
      generalize redLoop ((recolourHist start h K).getD a default) = p' at hp ⊢
      generalize hr : redLoop (h.getD a default) = r1 at hp ⊢
      generalize hk : K (a, 0) = k1 at hp ⊢
      by_cases m1 : ((h.getD a default).x = (h.getD a default).y ∧
          single (states start h a).1 (states start h a).2 0)
      · have hma : a ∈ marks start h := hm.2 m1
        simp only [m1, decide_true, Bool.true_and] at hp
        rw [hp]
        cases r1 <;> cases k1 <;> split_ifs <;> first | omega | (exfalso; simp_all)
      · have hma : a ∉ marks start h := fun h => m1 (hm.1 h)
        simp only [m1, decide_false, Bool.false_and, Bool.xor_false] at hp
        rw [hp]
        cases r1 <;> split_ifs <;> first | omega | (exfalso; simp_all)
  unfold redLoops
  rw [recolourHist_length, hsum (Finset.range h.length) (fun t ht => Finset.mem_range.1 ht)]
  have hset : ((Finset.range h.length).filter fun t => t ∈ marks start h ∧ K (t, 0) = true) =
      (marks start h).filter fun t => K (t, 0) = true := by
    ext t; simp only [Finset.mem_filter, marks, Finset.mem_range]
    constructor
    · rintro ⟨_, hm, hk⟩; exact ⟨hm, hk⟩
    · rintro ⟨hm, hk⟩; exact ⟨hm.1, hm, hk⟩
  rw [hset]

end WilfInvolution
