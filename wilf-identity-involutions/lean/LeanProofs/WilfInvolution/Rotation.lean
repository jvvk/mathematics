import LeanProofs.WilfInvolution.Involution
import LeanProofs.WilfInvolution.Cycle

/-!
# Wilf's identity, Section 5: the colourless picture as a degree-two graph

Every single vertex `(t, x)` of the colourless picture meets exactly one edge of step `t` (its *forward dart*) and
exactly one edge of step `t - 1` (its *backward dart*). `fwdP` and `bwdP` give the dart at the other end of that edge.
They pair the darts by a fixed-point-free involution; with the involution swapping the two darts at a vertex, this is
the dart structure of `Cycle.lean`. For a closed history from a start with no single sites, every component is
therefore a cycle.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

/-! ## One step -/

section Step

variable (st : State) (ev : Event)

/-- Other end of the step-`t` edge at `(t, x)`; `true` marks a backward dart (time `t + 1`). -/
def fwdP (t x : ℕ) : (ℕ × ℕ) × Bool :=
  if ev.x = ev.y then ((t + 1, x), true)
  else if x = ev.x then (if other st ev ev.y = false then ((t + 1, ev.y), true) else ((t, ev.y), false))
  else if x = ev.y then (if other st ev ev.x = true then ((t + 1, ev.x), true) else ((t, ev.x), false))
  else ((t + 1, x), true)

/-- Other end of the step-`t` edge at `(t + 1, x)`. -/
def bwdP (t x : ℕ) : (ℕ × ℕ) × Bool :=
  if ev.x = ev.y then ((t, x), false)
  else if x = ev.y then (if other st ev ev.x = false then ((t, ev.x), false) else ((t + 1, ev.x), true))
  else if x = ev.x then (if other st ev ev.y = true then ((t, ev.y), false) else ((t + 1, ev.y), true))
  else ((t, x), false)

lemma other_next : other (Event.next st ev) ev = other st ev := by
  unfold other Event.next; split_ifs <;> simp_all

lemma mover_next (h : ev.x ≠ ev.y) : mover (Event.next st ev) ev = moveR (mover st ev) ev.x ev.y := by
  unfold mover Event.next; split_ifs <;> simp_all

lemma single_iff_mo (z : ℕ) : single st.1 st.2 z ↔ mover st ev z ≠ other st ev z := by
  unfold single mover other; split_ifs
  · exact ne_comm
  · exact Iff.rfl

lemma single_next_iff (z : ℕ) :
    single (Event.next st ev).1 (Event.next st ev).2 z ↔ mover (Event.next st ev) ev z ≠ other st ev z := by
  rw [single_iff_mo (Event.next st ev) ev, other_next]

variable {st ev}

/-- Single sites around a legal move. -/
lemma singles_move (hl : ev.legal st) (hxy : ev.x ≠ ev.y) :
    (single st.1 st.2 ev.x ↔ other st ev ev.x = false) ∧ (single st.1 st.2 ev.y ↔ other st ev ev.y = true) ∧
    (single (Event.next st ev).1 (Event.next st ev).2 ev.x ↔ other st ev ev.x = true) ∧
    (single (Event.next st ev).1 (Event.next st ev).2 ev.y ↔ other st ev ev.y = false) ∧
    (∀ z, z ≠ ev.x → z ≠ ev.y →
      (single (Event.next st ev).1 (Event.next st ev).2 z ↔ single st.1 st.2 z)) := by
  obtain ⟨hmx, hloop | ⟨_, hmy⟩⟩ := hl
  · exact absurd (hloop.1.trans hloop.2.symm) hxy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [single_iff_mo st ev, hmx]; cases other st ev ev.x <;> simp
  · rw [single_iff_mo st ev, hmy]; cases other st ev ev.y <;> simp
  · rw [single_next_iff, mover_next st ev hxy, moveR_x hxy]; cases other st ev ev.x <;> simp
  · rw [single_next_iff, mover_next st ev hxy, moveR_y]; cases other st ev ev.y <;> simp
  · intro z h1 h2
    rw [single_next_iff, mover_next st ev hxy, moveR_apply_ne h1 h2, single_iff_mo st ev]

lemma next_loop' (hxy : ev.x = ev.y) : Event.next st ev = st := by simp [Event.next, hxy]

/-- **Forward darts pair with darts of the same step.** -/
theorem fwdP_spec (hl : ev.legal st) (t x : ℕ) (hx : single st.1 st.2 x) :
    ((fwdP st ev t x).2 = true → (fwdP st ev t x).1.1 = t + 1 ∧
        single (Event.next st ev).1 (Event.next st ev).2 (fwdP st ev t x).1.2 ∧
        bwdP st ev t (fwdP st ev t x).1.2 = ((t, x), false)) ∧
    ((fwdP st ev t x).2 = false → (fwdP st ev t x).1.1 = t ∧ single st.1 st.2 (fwdP st ev t x).1.2 ∧
        fwdP st ev t (fwdP st ev t x).1.2 = ((t, x), false) ∧ (fwdP st ev t x).1.2 ≠ x) := by
  by_cases hxy : ev.x = ev.y
  · simp only [fwdP, bwdP, if_pos hxy, next_loop' hxy]; simp [hx]
  obtain ⟨sx, sy, sx', sy', soth⟩ := singles_move hl hxy
  by_cases h1 : x = ev.x
  · subst h1
    have hox : other st ev ev.x = false := sx.1 hx
    by_cases hoy : other st ev ev.y = false
    · simp [fwdP, bwdP, hxy, hoy, hox, Ne.symm hxy, sy'.2 hoy]
    · have hoy' : other st ev ev.y = true := by simpa using hoy
      simp [fwdP, hxy, hoy', hox, Ne.symm hxy, sy.2 hoy']
  by_cases h2 : x = ev.y
  · subst h2
    have hoy : other st ev ev.y = true := sy.1 hx
    by_cases hox : other st ev ev.x = true
    · simp [fwdP, bwdP, hxy, hoy, hox, Ne.symm hxy, sx'.2 hox]
    · have hox' : other st ev ev.x = false := by simpa using hox
      simp [fwdP, hxy, hoy, hox', Ne.symm hxy, sx.2 hox']
  · simp [fwdP, bwdP, hxy, h1, h2, (soth x h1 h2).2 hx]

/-- **Backward darts pair with darts of the same step.** -/
theorem bwdP_spec (hl : ev.legal st) (t x : ℕ) (hx : single (Event.next st ev).1 (Event.next st ev).2 x) :
    ((bwdP st ev t x).2 = false → (bwdP st ev t x).1.1 = t ∧ single st.1 st.2 (bwdP st ev t x).1.2 ∧
        fwdP st ev t (bwdP st ev t x).1.2 = ((t + 1, x), true)) ∧
    ((bwdP st ev t x).2 = true → (bwdP st ev t x).1.1 = t + 1 ∧
        single (Event.next st ev).1 (Event.next st ev).2 (bwdP st ev t x).1.2 ∧
        bwdP st ev t (bwdP st ev t x).1.2 = ((t + 1, x), true) ∧ (bwdP st ev t x).1.2 ≠ x) := by
  by_cases hxy : ev.x = ev.y
  · rw [next_loop' hxy] at hx
    simp only [fwdP, bwdP, if_pos hxy]; simp [hx]
  obtain ⟨sx, sy, sx', sy', soth⟩ := singles_move hl hxy
  by_cases h2 : x = ev.y
  · subst h2
    have hoy : other st ev ev.y = false := sy'.1 hx
    by_cases hox : other st ev ev.x = false
    · simp [fwdP, bwdP, hxy, hoy, hox, Ne.symm hxy, sx.2 hox]
    · have hox' : other st ev ev.x = true := by simpa using hox
      simp [bwdP, hxy, hoy, hox', Ne.symm hxy, sx'.2 hox']
  by_cases h1 : x = ev.x
  · subst h1
    have hox : other st ev ev.x = true := sx'.1 hx
    by_cases hoy : other st ev ev.y = true
    · simp [fwdP, bwdP, hxy, hoy, hox, Ne.symm hxy, sy.2 hoy]
    · have hoy' : other st ev ev.y = false := by simpa using hoy
      simp [bwdP, hxy, hoy', hox, Ne.symm hxy, sy'.2 hoy']
  · simp [fwdP, bwdP, hxy, h1, h2, (soth x h1 h2).1 hx]

/-- Offset form of a dart: `(0, y)` for time `t`, `(1, y)` for time `t + 1`. -/
def off (r : (ℕ × ℕ) × Bool) : ℕ × ℕ := (if r.2 then 1 else 0, r.1.2)

/-- Every edge of a step is a pair of partner darts. -/
theorem stepEdge_dart (t : ℕ) {u v : ℕ × ℕ} (he : StepEdge st ev u v) :
    (if u.1 = 0 then fwdP st ev t u.2 else bwdP st ev t u.2) = ((t + v.1, v.2), decide (v.1 = 1)) := by
  cases he with
  | vert z hz hne =>
    simp only [fwdP, if_true]
    rcases hne with h | ⟨h1, h2⟩
    · simp [h]
    · by_cases hxy : ev.x = ev.y
      · simp [hxy]
      · simp [hxy, h1, h2]
  | e10 hne ho ho' => simp [fwdP, hne, ho']
  | e21 hne ho ho' => simp [fwdP, hne, Ne.symm hne, ho]
  | e11 hne ho ho' => simp [fwdP, hne, ho']
  | e20 hne ho ho' => simp [bwdP, hne, ho']

/-- Conversely the forward dart of a single vertex lies on an edge of the step. -/
theorem fwdP_edge (hl : ev.legal st) (t x : ℕ) (hx : single st.1 st.2 x) :
    StepEdge st ev (0, x) (off (fwdP st ev t x)) ∨ StepEdge st ev (off (fwdP st ev t x)) (0, x) := by
  by_cases hxy : ev.x = ev.y
  · left; simp only [fwdP, if_pos hxy, off, if_true]; exact StepEdge.vert x hx (Or.inl hxy)
  obtain ⟨sx, sy, -, -, -⟩ := singles_move hl hxy
  by_cases h1 : x = ev.x
  · subst h1
    have hox := sx.1 hx
    by_cases hoy : other st ev ev.y = false
    · left; simp only [fwdP, if_neg hxy, if_true, hoy, off]; exact StepEdge.e10 hxy hox hoy
    · have hoy' : other st ev ev.y = true := by simpa using hoy
      left; simp only [fwdP, if_neg hxy, if_true, hoy', off]; simp; exact StepEdge.e11 hxy hox hoy'
  by_cases h2 : x = ev.y
  · subst h2
    have hoy := sy.1 hx
    by_cases hox : other st ev ev.x = true
    · left; simp only [fwdP, if_neg hxy, if_neg h1, if_true, hox, off]; exact StepEdge.e21 hxy hox hoy
    · have hox' : other st ev ev.x = false := by simpa using hox
      right; simp only [fwdP, if_neg hxy, if_neg h1, if_true, hox', off]; simp; exact StepEdge.e11 hxy hox' hoy
  · left; simp only [fwdP, if_neg hxy, if_neg h1, if_neg h2, off, if_true]
    exact StepEdge.vert x hx (Or.inr ⟨h1, h2⟩)

theorem bwdP_edge (hl : ev.legal st) (t x : ℕ) (hx : single (Event.next st ev).1 (Event.next st ev).2 x) :
    StepEdge st ev (1, x) (off (bwdP st ev t x)) ∨ StepEdge st ev (off (bwdP st ev t x)) (1, x) := by
  by_cases hxy : ev.x = ev.y
  · rw [next_loop' hxy] at hx
    right; simp only [bwdP, if_pos hxy, off]; simp; exact StepEdge.vert x hx (Or.inl hxy)
  obtain ⟨-, -, sx', sy', soth⟩ := singles_move hl hxy
  by_cases h2 : x = ev.y
  · subst h2
    have hoy := sy'.1 hx
    by_cases hox : other st ev ev.x = false
    · right; simp only [bwdP, if_neg hxy, if_true, hox, off]; simp; exact StepEdge.e10 hxy hox hoy
    · have hox' : other st ev ev.x = true := by simpa using hox
      right; simp only [bwdP, if_neg hxy, if_true, hox', off]; simp; exact StepEdge.e20 hxy hox' hoy
  by_cases h1 : x = ev.x
  · subst h1
    have hox := sx'.1 hx
    by_cases hoy : other st ev ev.y = true
    · right; simp only [bwdP, if_neg hxy, if_neg h2, if_true, hoy, off]; simp; exact StepEdge.e21 hxy hox hoy
    · have hoy' : other st ev ev.y = false := by simpa using hoy
      left; simp only [bwdP, if_neg hxy, if_neg h2, if_true, hoy', off]; simp; exact StepEdge.e20 hxy hox hoy'
  · right; simp only [bwdP, if_neg hxy, if_neg h1, if_neg h2, off]; simp
    exact StepEdge.vert x ((soth x h1 h2).1 hx) (Or.inr ⟨h1, h2⟩)

/-- Both ends of a step edge are single. -/
lemma stepEdge_single (hl : ev.legal st) {u v : ℕ × ℕ} (he : StepEdge st ev u v) :
    single (at01 st ev u.1).1 (at01 st ev u.1).2 u.2 ∧ single (at01 st ev v.1).1 (at01 st ev v.1).2 v.2 := by
  cases he with
  | vert z hz hne =>
    simp only [at01, if_true, show (1 : ℕ) ≠ 0 by decide, if_false]
    refine ⟨hz, ?_⟩
    rcases hne with h | ⟨h1, h2⟩
    · rw [next_loop' h]; exact hz
    · by_cases hxy : ev.x = ev.y
      · rw [next_loop' hxy]; exact hz
      · exact ((singles_move hl hxy).2.2.2.2 z h1 h2).2 hz
  | e10 hne ho ho' =>
    obtain ⟨sx, -, -, sy', -⟩ := singles_move hl hne
    simp only [at01, if_true, show (1 : ℕ) ≠ 0 by decide, if_false]; exact ⟨sx.2 ho, sy'.2 ho'⟩
  | e21 hne ho ho' =>
    obtain ⟨-, sy, sx', -, -⟩ := singles_move hl hne
    simp only [at01, if_true, show (1 : ℕ) ≠ 0 by decide, if_false]; exact ⟨sy.2 ho', sx'.2 ho⟩
  | e11 hne ho ho' =>
    obtain ⟨sx, sy, -, -, -⟩ := singles_move hl hne
    simp only [at01, if_true]; exact ⟨sx.2 ho, sy.2 ho'⟩
  | e20 hne ho ho' =>
    obtain ⟨-, -, sx', sy', -⟩ := singles_move hl hne
    simp only [at01, show (1 : ℕ) ≠ 0 by decide, if_false]; exact ⟨sx'.2 ho, sy'.2 ho'⟩

end Step

/-! ## A whole history -/

section History

variable {start : State} {h : List Event}

/-- Sites stay below `m + t`. -/
lemma occ_bound (hl : Legal start h) {m : ℕ} (hfin : ∀ z, m ≤ z → start.1 z = false ∧ start.2 z = false) :
    ∀ t ≤ h.length, ∀ z, m + t ≤ z → (states start h t).1 z = false ∧ (states start h t).2 z = false := by
  intro t
  induction t with
  | zero => intro _ z hz; simpa [states] using hfin z (by omega)
  | succ t ih =>
    intro ht z hz
    have ht' : t < h.length := by omega
    rw [states_succ _ _ t ht']
    obtain ⟨hmx, hl0 | ⟨hadj, -⟩⟩ := hl t ht'
    · rw [next_loop _ _ (by omega)]; exact ih (by omega) z (by omega)
    · have hxy := adj_ne hadj
      have hxlt : h[t].x < m + t := by
        by_contra hge
        have := ih (by omega) _ (by omega : m + t ≤ h[t].x)
        unfold mover at hmx; split_ifs at hmx <;> simp_all
      have hzx : z ≠ h[t].x := by omega
      have hzy : z ≠ h[t].y := by rcases hadj with h1 | h1 <;> omega
      simp only [Event.next, if_neg hxy]
      split_ifs
      · exact ⟨(ih (by omega) z (by omega)).1, by dsimp only; rw [moveR_apply_ne hzx hzy]; exact (ih (by omega) z (by omega)).2⟩
      · exact ⟨by dsimp only; rw [moveR_apply_ne hzx hzy]; exact (ih (by omega) z (by omega)).1, (ih (by omega) z (by omega)).2⟩

/-- The partner dart. -/
noncomputable def ιH (start : State) (h : List Event) : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool
  | ((t, x), false) => fwdP (states start h t) (h.getD t default) t x
  | ((0, x), true) => ((0, x), true)
  | ((t + 1, x), true) => bwdP (states start h t) (h.getD t default) t x

/-- The other dart at the same vertex. -/
def τH (d : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := (d.1, !d.2)

/-- Darts of single vertices. -/
def Pd (start : State) (h : List Event) (d : (ℕ × ℕ) × Bool) : Prop :=
  d.1.1 ≤ h.length ∧ single (states start h d.1.1).1 (states start h d.1.1).2 d.1.2

lemma states_zero (start : State) (h : List Event) : states start h 0 = start := by simp [states]

/-- **The partner map is a fixed-point-free involution on the darts of single vertices**, for a legal history that
starts and ends with no single sites. -/
theorem ιH_spec (hl : Legal start h) (h0 : ∀ z, ¬ single start.1 start.2 z)
    (hL : ∀ z, ¬ single (states start h h.length).1 (states start h h.length).2 z)
    (d : (ℕ × ℕ) × Bool) (hd : Pd start h d) :
    Pd start h (ιH start h d) ∧ ιH start h (ιH start h d) = d ∧ ιH start h d ≠ d := by
  obtain ⟨⟨t, x⟩, b⟩ := d
  obtain ⟨htL, hs⟩ := hd
  simp only at htL hs
  cases b with
  | false =>
    have ht : t < h.length := by
      rcases Nat.lt_or_ge t h.length with h1 | h1
      · exact h1
      · exact absurd (show t = h.length by omega ▸ hs) (hL x)
    have hn := states_succ start h t ht
    have hg := getD_eq_get h t ht
    have spec := fwdP_spec (hl t ht) t x hs
    simp only [ιH, hg]
    rcases hr : fwdP (states start h t) h[t] t x with ⟨⟨t', y⟩, _ | _⟩ <;> rw [hr] at spec <;> simp only at spec
    · obtain ⟨rfl, hsy, hback, hne⟩ := spec.2 (by simp)
      refine ⟨⟨by simp; omega, hsy⟩, ?_, by simp [hne]⟩
      simp only [ιH, hg]; exact hback
    · obtain ⟨rfl, hsy, hback⟩ := spec.1 (by simp)
      refine ⟨⟨by simp; omega, by simpa [hn] using hsy⟩, ?_, by simp⟩
      simp only [ιH, hg]; exact hback
  | true =>
    rcases t with _ | t
    · rw [states_zero] at hs; exact absurd hs (h0 x)
    have ht : t < h.length := by omega
    have hn := states_succ start h t ht
    have hg := getD_eq_get h t ht
    rw [hn] at hs
    have spec := bwdP_spec (hl t ht) t x hs
    simp only [ιH, hg]
    rcases hr : bwdP (states start h t) h[t] t x with ⟨⟨t', y⟩, _ | _⟩ <;> rw [hr] at spec <;> simp only at spec
    · obtain ⟨rfl, hsy, hback⟩ := spec.1 (by simp)
      refine ⟨⟨by simp; omega, hsy⟩, ?_, by simp⟩
      simp only [ιH, hg]; exact hback
    · obtain ⟨rfl, hsy, hback, hne⟩ := spec.2 (by simp)
      refine ⟨⟨by simp; omega, by simpa [hn] using hsy⟩, ?_, by simp [hne]⟩
      simp only [ιH, hg]; exact hback

/-- An edge of the colourless picture is a pair of partner darts. -/
theorem hedge_dart (hl : Legal start h) {a c : ℕ × ℕ} (he : HEdge start h a c) :
    ∃ da dc, Pd start h (a, da) ∧ Pd start h (c, dc) ∧ ιH start h (a, da) = (c, dc) := by
  obtain ⟨t, ht, u, v, hs, rfl, rfl⟩ := he
  have hd := stepEdge_dart (t := t) hs
  obtain ⟨hu, hv⟩ := hs.offsets
  obtain ⟨su, sv⟩ := stepEdge_single (hl t ht) hs
  have hg := getD_eq_get h t ht
  have hat : ∀ i, i = 0 ∨ i = 1 → at01 (states start h t) h[t] i = states start h (t + i) := by
    intro i hi; rcases hi with rfl | rfl
    · simp [at01]
    · simp [at01, states_succ start h t ht]
  refine ⟨decide (u.1 = 1), decide (v.1 = 1), ⟨by simp; omega, by rw [← hat _ hu]; exact su⟩,
    ⟨by simp; omega, by rw [← hat _ hv]; exact sv⟩, ?_⟩
  obtain ⟨u1, u2⟩ := u
  simp only at hu hd ⊢
  rcases hu with rfl | rfl
  · simp only [if_true] at hd
    show fwdP (states start h t) (h.getD t default) t u2 = _
    rw [hg, hd]
  · simp only [show (1 : ℕ) ≠ 0 by decide, if_false] at hd
    show bwdP (states start h t) (h.getD t default) t u2 = _
    rw [hg, hd]

/-- Conversely partner darts span an edge. -/
theorem dart_hedge (hl : Legal start h) (hL : ∀ z, ¬ single (states start h h.length).1 (states start h h.length).2 z)
    (h0 : ∀ z, ¬ single start.1 start.2 z) {d : (ℕ × ℕ) × Bool} (hd : Pd start h d) :
    HEdge start h d.1 (ιH start h d).1 ∨ HEdge start h (ιH start h d).1 d.1 := by
  obtain ⟨⟨t, x⟩, b⟩ := d
  obtain ⟨htL, hs⟩ := hd
  simp only at htL hs
  cases b with
  | false =>
    have ht : t < h.length := by
      rcases Nat.lt_or_ge t h.length with h1 | h1
      · exact h1
      · exact absurd (show t = h.length by omega ▸ hs) (hL x)
    have hg := getD_eq_get h t ht
    have spec := fwdP_spec (hl t ht) t x hs
    have he := fwdP_edge (hl t ht) t x hs
    simp only [ιH, hg]
    rcases hr : fwdP (states start h t) h[t] t x with ⟨⟨t', y⟩, _ | _⟩ <;> rw [hr] at spec he <;>
      simp only [off] at spec he
    · obtain ⟨rfl, -⟩ := spec.2 (by simp)
      simp only [Bool.false_eq_true, if_false] at he
      rcases he with he | he
      · exact Or.inl ⟨_, ht, _, _, he, by simp, by simp⟩
      · exact Or.inr ⟨_, ht, _, _, he, by simp, by simp⟩
    · obtain ⟨rfl, -⟩ := spec.1 (by simp)
      simp only [if_true] at he
      rcases he with he | he
      · exact Or.inl ⟨_, ht, _, _, he, by simp, by simp⟩
      · exact Or.inr ⟨_, ht, _, _, he, by simp, by simp⟩
  | true =>
    rcases t with _ | t
    · rw [states_zero] at hs; exact absurd hs (h0 x)
    have ht : t < h.length := by omega
    have hg := getD_eq_get h t ht
    rw [states_succ start h t ht] at hs
    have spec := bwdP_spec (hl t ht) t x hs
    have he := bwdP_edge (hl t ht) t x hs
    simp only [ιH, hg]
    rcases hr : bwdP (states start h t) h[t] t x with ⟨⟨t', y⟩, _ | _⟩ <;> rw [hr] at spec he <;>
      simp only [off] at spec he
    · obtain ⟨rfl, -⟩ := spec.1 (by simp)
      simp only [Bool.false_eq_true, if_false] at he
      rcases he with he | he
      · exact Or.inl ⟨_, ht, _, _, he, by simp, by simp⟩
      · exact Or.inr ⟨_, ht, _, _, he, by simp, by simp⟩
    · obtain ⟨rfl, -⟩ := spec.2 (by simp)
      simp only [if_true] at he
      rcases he with he | he
      · exact Or.inl ⟨_, ht, _, _, he, by simp, by simp⟩
      · exact Or.inr ⟨_, ht, _, _, he, by simp, by simp⟩

end History

/-! ## Fixed points have no double loops and only even components -/

open Classical in
/-- A history moved by none of the rules is fixed; conversely a fixed history has no double loop and no component
with an odd number of marks. -/
theorem fixed_props {start : State} {h : List Event} (hl : Legal start h)
    (hstart : ∀ z, ¬ single start.1 start.2 z) (hfix : invol start h = h) :
    doubleLoops start h = ∅ ∧ oddMarks start h = ∅ := by
  by_cases hd : (doubleLoops start h).Nonempty
  · exfalso
    set t := (doubleLoops start h).min' hd
    obtain ⟨-, -, -, -, hpar, -⟩ := toggle_props hl (Finset.min'_mem _ hd)
    have hI : invol start h = toggle h t := by simp [invol, hd, t]
    rw [hI] at hfix; rw [hfix] at hpar; exact hpar rfl
  by_cases ho : (oddMarks start h).Nonempty
  · exfalso
    set t0 := (oddMarks start h).min' ho
    set K := classK start h t0
    have hK := classK_closed start h t0
    have hI : invol start h = recolourHist start h K := by simp [invol, hd, ho, t0, K]
    have ht0 : t0 ∈ oddMarks start h := Finset.min'_mem _ _
    have hclass : ((marks start h).filter fun t => K (t, 0) = true) =
        (marks start h).filter fun t' => Relation.EqvGen (HEdge start h) (t0, 0) (t', 0) := by
      ext t; simp only [Finset.mem_filter, K, classK, decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun h1 => Relation.EqvGen.symm _ _ h1, fun h1 => Relation.EqvGen.symm _ _ h1⟩
    have hoddc : Odd ((marks start h).filter fun t => K (t, 0) = true).card := by
      rw [hclass]; simp only [oddMarks, Finset.mem_filter] at ht0; exact ht0.2
    have hpar := redLoops_recolour hl K hK hstart
    rw [← hI, hfix] at hpar
    obtain ⟨k, hk⟩ := hoddc; rw [hk] at hpar; omega
  exact ⟨Finset.not_nonempty_iff_eq_empty.1 hd, Finset.not_nonempty_iff_eq_empty.1 ho⟩

end WilfInvolution
