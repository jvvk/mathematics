import LeanProofs.WilfInvolution.Recolour

/-!
# Wilf's identity for even `k`: the sign-reversing involution (Theorem 5 of the note)

Rule (A): if there is a double loop, recolour the earliest one. Rule (B): otherwise, if some component of the
colourless picture carries an odd number of marks, recolour that component (the one through the earliest such
mark). Otherwise fix the history. We prove: the result is a legal history, applying the rule twice gives back the
history, and every non-fixed history changes the parity of its red wall loops; fixed histories have an even number
of red wall loops.
-/

namespace WilfInvolution

/-! ## Recolouring twice -/

lemma pivot_recolour (st : State) (ev : Event) (hl : ev.legal st) (f0 f1 : ℕ → Bool)
    (hcons : ∀ u v, StepEdge st ev u v → flagAt f0 f1 u = flagAt f0 f1 v) :
    pivot (swapAt f0 st) (recolourEv st ev f0 f1) f0 f1 = pivot st ev f0 f1 := by
  have hl' := (recolour_step st ev hl f0 f1 hcons).1
  have hx : (recolourEv st ev f0 f1).x = ev.x := rfl
  have hy : (recolourEv st ev f0 f1).y = ev.y := rfl
  unfold pivot
  rw [hx, hy]
  by_cases hxy : ev.x = ev.y
  · simp only [hxy, if_true]
    simp only [swapAt]; cases f0 0 <;> cases st.1 0 <;> cases st.2 0 <;> rfl
  · simp only [hxy, if_false]
    obtain ⟨hmx, hloop | ⟨_, hmy⟩⟩ := hl
    · exact absurd (by omega) hxy
    obtain ⟨hmx', hloop' | ⟨_, hmy'⟩⟩ := hl'
    · exact absurd (by rw [hx, hy] at hloop'; omega) hxy
    have a1 := other_x _ _ hmx'
    have a2 := other_y _ _ hmy'
    rw [hx] at a1; rw [hy] at a2
    rw [a1, a2, other_x st ev hmx, other_y st ev hmy, swapAt_and, swapAt_or]

lemma recolourEv_twice (st : State) (ev : Event) (hl : ev.legal st) (f0 f1 : ℕ → Bool)
    (hcons : ∀ u v, StepEdge st ev u v → flagAt f0 f1 u = flagAt f0 f1 v) :
    recolourEv (swapAt f0 st) (recolourEv st ev f0 f1) f0 f1 = ev := by
  have hp := pivot_recolour st ev hl f0 f1 hcons
  unfold recolourEv at hp ⊢
  rw [hp]
  cases ev; simp

/-- Recolouring a history twice along the same flags gives it back. -/
theorem recolourHist_twice {start : State} {h : List Event} (hl : Legal start h) (K : ℕ × ℕ → Bool)
    (hK : ∀ a c, HEdge start h a c → K a = K c) (hstart : ∀ z, ¬ single start.1 start.2 z) :
    recolourHist start (recolourHist start h K) K = h := by
  have hst := (recolour_hist hl K hK hstart).2
  apply List.ext_getElem
  · simp [recolourHist_length]
  · intro t h1 h2
    have ht : t < h.length := by simpa [recolourHist_length] using h2
    have ht' : t < (recolourHist start h K).length := by rw [recolourHist_length]; exact ht
    rw [recolourHist_get _ _ _ t ht', hst t (by omega), recolourHist_get _ _ _ t ht]
    apply recolourEv_twice _ _ (hl t ht)
    intro u v he
    obtain ⟨hu, hv⟩ := he.offsets
    have hE := hK _ _ ⟨t, ht, u, v, he, rfl, rfl⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [flagAt]

/-! ## Rule (A): recolouring one double loop -/

/-- Change the colour of event `t`. -/
def toggle (h : List Event) (t : ℕ) : List Event := h.set t ((h.getD t default).flip)

lemma toggle_length (h : List Event) (t : ℕ) : (toggle h t).length = h.length := by simp [toggle]

lemma next_loop (st : State) (ev : Event) (hxy : ev.x = ev.y) : Event.next st ev = st := by
  simp [Event.next, hxy]

lemma toggle_get (h : List Event) (t s : ℕ) (hs : s < h.length) :
    (toggle h t)[s]'(by rw [toggle_length]; exact hs) = if s = t then h[s].flip else h[s] := by
  unfold toggle
  rw [List.getElem_set]
  split_ifs with h1 h2 h2
  · subst h1; rw [getD_eq_get h _ hs]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Toggling a loop does not change any state. -/
lemma states_toggle (start : State) (h : List Event) (t : ℕ) (ht : t < h.length)
    (hloop : h[t].x = h[t].y) (s : ℕ) : states start (toggle h t) s = states start h s := by
  induction s with
  | zero => simp [states]
  | succ s ih =>
    by_cases hs : s < h.length
    · have hs' : s < (toggle h t).length := by rw [toggle_length]; exact hs
      rw [states_succ _ _ s hs', states_succ _ _ s hs, ih, toggle_get h t s hs]
      split_ifs with hst
      · subst hst; rw [next_loop _ _ (by simpa [Event.flip] using hloop), next_loop _ _ hloop]
      · rfl
    · have e1 := states_le start (toggle h t) s (by rw [toggle_length]; omega)
      have e2 := states_le start h s (by omega)
      rw [toggle_length] at e1
      rw [states_le _ _ (s + 1) (by rw [toggle_length]; omega), states_le _ _ (s + 1) (by omega),
        toggle_length, ← e1, ← e2, ih]

lemma stepEdge_flip_loop {st : State} {ev : Event} (hxy : ev.x = ev.y) {u v : ℕ × ℕ} :
    StepEdge st ev.flip u v ↔ StepEdge st ev u v := by
  constructor <;> intro he <;> cases he with
  | vert z hz hne => exact StepEdge.vert z hz hne
  | e10 hne => exact absurd hxy hne
  | e21 hne => exact absurd hxy hne
  | e11 hne => exact absurd hxy hne
  | e20 hne => exact absurd hxy hne

theorem toggle_props {start : State} {h : List Event} (hl : Legal start h) {t : ℕ}
    (ht : t ∈ doubleLoops start h) :
    Legal start (toggle h t) ∧ (∀ a c, HEdge start (toggle h t) a c ↔ HEdge start h a c) ∧
      marks start (toggle h t) = marks start h ∧ doubleLoops start (toggle h t) = doubleLoops start h ∧
      (redLoops (toggle h t)) % 2 ≠ (redLoops h) % 2 ∧ toggle (toggle h t) t = h := by
  simp only [doubleLoops, Finset.mem_filter, Finset.mem_range] at ht
  obtain ⟨htl, hloop, hdouble⟩ := ht
  rw [getD_eq_get h t htl] at hloop
  have hst := states_toggle start h t htl hloop
  have hget : ∀ s (hs : s < h.length), (toggle h t)[s]'(by rw [toggle_length]; exact hs) =
      if s = t then h[s].flip else h[s] := fun s hs => toggle_get h t s hs
  have hgetD : ∀ s, s < h.length → (toggle h t).getD s default = if s = t then h[s]!.flip else h[s]! := by
    intro s hs
    rw [getD_eq_get _ s (by rw [toggle_length]; exact hs), hget s hs]
    simp [getElem!_pos h s hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- legality
    intro s hs
    have hs' : s < h.length := by rw [toggle_length] at hs; exact hs
    rw [hget s hs', hst]
    split_ifs with hst'
    · subst hst'
      obtain ⟨hmx, hl0 | ⟨hadj, _⟩⟩ := hl s hs'
      · refine ⟨?_, Or.inl hl0⟩
        -- both colours sit at the wall
        have hx0 := hl0.1
        unfold single at hdouble
        have hboth : (states start h s).1 0 = (states start h s).2 0 := by simpa using hdouble
        simp only [mover, Event.flip] at hmx ⊢
        rw [show h[s].x = 0 from hx0] at hmx ⊢
        by_cases hb : h[s].blue = true <;> simp_all
      · exact absurd hloop (adj_ne hadj)
    · exact hl s hs'
  · -- the colourless picture
    intro a c
    constructor
    · rintro ⟨s, hs, u, v, he, rfl, rfl⟩
      have hs' : s < h.length := by rw [toggle_length] at hs; exact hs
      rw [hget s hs', hst] at he
      refine ⟨s, hs', u, v, ?_, rfl, rfl⟩
      split_ifs at he with hst'
      · subst hst'; exact (stepEdge_flip_loop hloop).1 he
      · exact he
    · rintro ⟨s, hs, u, v, he, rfl, rfl⟩
      have hs' : s < (toggle h t).length := by rw [toggle_length]; exact hs
      refine ⟨s, hs', u, v, ?_, rfl, rfl⟩
      rw [hget s hs, hst]
      split_ifs with hst'
      · subst hst'; exact (stepEdge_flip_loop hloop).2 he
      · exact he
  · ext s; simp only [marks, Finset.mem_filter, Finset.mem_range, toggle_length, hst]
    constructor <;> rintro ⟨hs, hrest⟩ <;> refine ⟨hs, ?_⟩ <;> rw [hgetD s hs] at * <;>
      split_ifs at * <;> simp_all [Event.flip, getElem!_pos h s hs]
  · ext s; simp only [doubleLoops, Finset.mem_filter, Finset.mem_range, toggle_length, hst]
    constructor <;> rintro ⟨hs, hrest⟩ <;> refine ⟨hs, ?_⟩ <;> rw [hgetD s hs] at * <;>
      split_ifs at * <;> simp_all [Event.flip, getElem!_pos h s hs]
  · -- exactly one loop changes colour
    have key : ∀ s, s < h.length → (redLoop ((toggle h t).getD s default) = true ↔
        (if s = t then redLoop (h.getD s default) = false else redLoop (h.getD s default) = true)) := by
      intro s hs
      rw [hgetD s hs, getD_eq_get h s hs, ← getElem!_pos h s hs]
      split_ifs with hst'
      · subst hst'
        rw [getElem!_pos h s htl]
        simp only [redLoop, Event.flip, hloop, decide_true, Bool.true_and, Bool.not_not]
        cases h[s].blue <;> simp
      · rfl
    unfold redLoops
    rw [toggle_length]
    set A := (Finset.range h.length).filter fun s => redLoop (h.getD s default) = true
    set A' := (Finset.range h.length).filter fun s => redLoop ((toggle h t).getD s default) = true
    have htr : t ∈ Finset.range h.length := Finset.mem_range.2 htl
    by_cases hA : t ∈ A
    · have : A' = A.erase t := by
        ext s; simp only [A', A, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        constructor
        · rintro ⟨hs, hr⟩; have := (key s hs).1 hr
          split_ifs at this with hst'
          · subst hst'; simp only [A, Finset.mem_filter] at hA; simp_all
          · exact ⟨hst', hs, this⟩
        · rintro ⟨hst', hs, hr⟩; exact ⟨hs, (key s hs).2 (by rw [if_neg hst']; exact hr)⟩
      rw [this, Finset.card_erase_of_mem hA]
      have : 0 < A.card := Finset.card_pos.2 ⟨t, hA⟩
      omega
    · have : A' = insert t A := by
        ext s; simp only [A', A, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ⟨hs, hr⟩; have := (key s hs).1 hr
          split_ifs at this with hst'
          · exact Or.inl hst'
          · exact Or.inr ⟨hs, this⟩
        · rintro (rfl | ⟨hs, hr⟩)
          · refine ⟨htl, (key _ htl).2 ?_⟩
            rw [if_pos rfl]
            simp only [A, Finset.mem_filter] at hA
            simpa [htr] using hA
          · have hst' : s ≠ t := by
              intro e; apply hA; subst e
              simp only [A, Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hr⟩
            exact ⟨hs, (key s hs).2 (by rw [if_neg hst']; exact hr)⟩
      rw [this, Finset.card_insert_of_notMem hA]
      omega
  · -- toggling twice
    apply List.ext_getElem
    · simp [toggle_length]
    · intro s h1 h2
      have hs : s < h.length := by simpa [toggle_length] using h2
      rw [toggle_get _ t s (by rw [toggle_length]; exact hs), toggle_get h t s hs]
      split_ifs with hst'
      · subst hst'; simp [Event.flip]
      · rfl

/-! ## Recolouring keeps marks and double loops -/

lemma getD_recolour_xy (start : State) (h : List Event) (K : ℕ × ℕ → Bool) (t : ℕ) (ht : t < h.length) :
    ((recolourHist start h K).getD t default).x = (h.getD t default).x ∧
    ((recolourHist start h K).getD t default).y = (h.getD t default).y := by
  rw [getD_eq_get _ t (by rw [recolourHist_length]; exact ht), recolourHist_get _ _ _ t ht, getD_eq_get h t ht]
  exact ⟨rfl, rfl⟩

lemma marks_recolour {start : State} {h : List Event} (hl : Legal start h) (K : ℕ × ℕ → Bool)
    (hK : ∀ a c, HEdge start h a c → K a = K c) (hstart : ∀ z, ¬ single start.1 start.2 z) :
    marks start (recolourHist start h K) = marks start h ∧
      doubleLoops start (recolourHist start h K) = doubleLoops start h := by
  have hst := (recolour_hist hl K hK hstart).2
  constructor <;> ext t <;>
  simp only [marks, doubleLoops, Finset.mem_filter, Finset.mem_range, recolourHist_length] <;>
  constructor <;> rintro ⟨ht, hxy, hs⟩ <;> refine ⟨ht, ?_, ?_⟩ <;>
  first
  | (rw [(getD_recolour_xy start h K t ht).1, (getD_recolour_xy start h K t ht).2] at *; exact hxy)
  | (rw [hst t (by omega), single_swapAt] at *; exact hs)
  | (rw [hst t (by omega)]; rw [single_swapAt]; exact hs)

/-! ## The involution -/

open Classical

/-- The component (as flags) through the wall vertex `(t0, 0)`. -/
noncomputable def classK (start : State) (h : List Event) (t0 : ℕ) : ℕ × ℕ → Bool :=
  fun a => decide (Relation.EqvGen (HEdge start h) a (t0, 0))

/-- Marks lying on a component with an odd number of marks. -/
noncomputable def oddMarks (start : State) (h : List Event) : Finset ℕ :=
  (marks start h).filter fun t =>
    Odd ((marks start h).filter fun t' => Relation.EqvGen (HEdge start h) (t, 0) (t', 0)).card

/-- **The involution** (rules A, B, C). -/
noncomputable def invol (start : State) (h : List Event) : List Event :=
  if hd : (doubleLoops start h).Nonempty then toggle h ((doubleLoops start h).min' hd)
  else if ho : (oddMarks start h).Nonempty then recolourHist start h (classK start h ((oddMarks start h).min' ho))
  else h

lemma classK_closed (start : State) (h : List Event) (t0 : ℕ) :
    ∀ a c, HEdge start h a c → classK start h t0 a = classK start h t0 c := by
  intro a c hac
  simp only [classK, decide_eq_decide]
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hac)) h1,
    fun h1 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hac) h1⟩

lemma eqvGen_congr {start : State} {h h' : List Event} (hE : ∀ a c, HEdge start h' a c ↔ HEdge start h a c) :
    Relation.EqvGen (HEdge start h') = Relation.EqvGen (HEdge start h) := by
  have : HEdge start h' = HEdge start h := by funext a c; exact propext (hE a c)
  rw [this]

/-- **Theorem 5 of the note.** For a legal history from a start with no single sites, `invol` gives a legal history,
is an involution, reverses the parity of the red wall loops when it moves the history, and when it fixes the history
the number of red wall loops is even. -/
theorem invol_spec {start : State} {h : List Event} (hl : Legal start h)
    (hstart : ∀ z, ¬ single start.1 start.2 z) :
    Legal start (invol start h) ∧ invol start (invol start h) = h ∧
      (invol start h ≠ h → (redLoops (invol start h)) % 2 ≠ (redLoops h) % 2) ∧
      (invol start h = h → Even (redLoops h)) := by
  by_cases hd : (doubleLoops start h).Nonempty
  · -- rule (A)
    set t := (doubleLoops start h).min' hd
    have htm : t ∈ doubleLoops start h := Finset.min'_mem _ _
    obtain ⟨hl', hE, hm, hdl, hpar, htw⟩ := toggle_props hl htm
    have hI : invol start h = toggle h t := by simp [invol, hd, t]
    have hd' : (doubleLoops start (toggle h t)).Nonempty := by rw [hdl]; exact hd
    have hmin : (doubleLoops start (toggle h t)).min' hd' = t := by
      apply le_antisymm
      · apply Finset.min'_le; rw [hdl]; exact htm
      · apply Finset.le_min'; intro y hy; rw [hdl] at hy; exact Finset.min'_le _ _ hy
    have hI' : invol start (toggle h t) = toggle (toggle h t) t := by
      simp only [invol, dif_pos hd', hmin]
    refine ⟨by rw [hI]; exact hl', by rw [hI, hI', htw], fun _ => by rw [hI]; exact hpar, fun heq => ?_⟩
    exfalso; rw [hI] at heq
    have := hpar; rw [heq] at this; exact this rfl
  · by_cases ho : (oddMarks start h).Nonempty
    · -- rule (B)
      set t0 := (oddMarks start h).min' ho
      set K := classK start h t0
      have hK := classK_closed start h t0
      have hI : invol start h = recolourHist start h K := by simp [invol, hd, ho, t0, K]
      obtain ⟨hl', _⟩ := recolour_hist hl K hK hstart
      have hE := hedge_recolour hl K hK hstart
      obtain ⟨hm, hdl⟩ := marks_recolour hl K hK hstart
      have hEq := eqvGen_congr hE
      have hd' : ¬ (doubleLoops start (recolourHist start h K)).Nonempty := by rw [hdl]; exact hd
      have hodd : oddMarks start (recolourHist start h K) = oddMarks start h := by
        simp only [oddMarks, hm, hEq]
      have ho' : (oddMarks start (recolourHist start h K)).Nonempty := by rw [hodd]; exact ho
      have hmin : (oddMarks start (recolourHist start h K)).min' ho' = t0 := by
        apply le_antisymm
        · apply Finset.min'_le; rw [hodd]; exact Finset.min'_mem _ _
        · apply Finset.le_min'; intro y hy; rw [hodd] at hy; exact Finset.min'_le _ _ hy
      have hK' : classK start (recolourHist start h K) ((oddMarks start (recolourHist start h K)).min' ho') = K := by
        rw [hmin]; funext a; simp only [classK, hEq, K]
      have hI' : invol start (recolourHist start h K) = recolourHist start (recolourHist start h K) K := by
        simp only [invol, dif_neg hd', dif_pos ho', hK']
      -- parity: the flagged marks are the class of t0, of odd size
      have ht0 : t0 ∈ oddMarks start h := Finset.min'_mem _ _
      have hclass : ((marks start h).filter fun t => K (t, 0) = true) =
          (marks start h).filter fun t' => Relation.EqvGen (HEdge start h) (t0, 0) (t', 0) := by
        ext t; simp only [Finset.mem_filter, K, classK, decide_eq_true_eq]
        exact and_congr_right fun _ => ⟨fun h1 => Relation.EqvGen.symm _ _ h1, fun h1 => Relation.EqvGen.symm _ _ h1⟩
      have hoddc : Odd ((marks start h).filter fun t => K (t, 0) = true).card := by
        rw [hclass]; simp only [oddMarks, Finset.mem_filter] at ht0; exact ht0.2
      have hpar := redLoops_recolour hl K hK hstart
      have hflip : (redLoops (recolourHist start h K)) % 2 ≠ (redLoops h) % 2 := by
        rw [hpar]; obtain ⟨k, hk⟩ := hoddc; rw [hk]; omega
      refine ⟨by rw [hI]; exact hl', by rw [hI, hI', recolourHist_twice hl K hK hstart],
        fun _ => by rw [hI]; exact hflip, fun heq => ?_⟩
      exfalso; rw [hI] at heq; rw [heq] at hflip; exact hflip rfl
    · -- rule (C): fixed
      have hI : invol start h = h := by simp [invol, hd, ho]
      refine ⟨by rw [hI]; exact hl, by rw [hI, hI], fun hne => absurd hI hne, fun _ => ?_⟩
      apply redLoops_even hl (Finset.not_nonempty_iff_eq_empty.1 hd)
      intro t ht
      by_contra hne
      apply ho
      exact ⟨t, by simp only [oddMarks, Finset.mem_filter]; exact ⟨ht, Nat.not_even_iff_odd.1 hne⟩⟩

/-! ## The sign: red events versus red wall loops (equation (1) of the note) -/

/-- Number of red events (= `|S|`). -/
def redEvents (h : List Event) : ℕ := ((Finset.range h.length).filter fun t => (h.getD t default).blue = false).card

/-- Red walkers on odd sites below `B`. -/
def oddRed (B : ℕ) (st : State) : ℕ := ((Finset.range B).filter fun z => st.1 z = true ∧ z % 2 = 1).card

/-- Red ordinary moves among the first `t` events. -/
def redMoves (h : List Event) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => (h.getD s default).blue = false ∧ (h.getD s default).x ≠ (h.getD s default).y).card

lemma red_bound {start : State} {h : List Event} (hl : Legal start h) {m : ℕ}
    (hfin : ∀ z, m ≤ z → start.1 z = false) :
    ∀ t ≤ h.length, ∀ z, m + t ≤ z → (states start h t).1 z = false := by
  intro t
  induction t with
  | zero => intro _ z hz; simpa [states] using hfin z (by omega)
  | succ t ih =>
    intro ht z hz
    have ht' : t < h.length := by omega
    rw [states_succ _ _ t ht']
    obtain ⟨hmx, hl0 | ⟨hadj, hmy⟩⟩ := hl t ht'
    · rw [next_loop _ _ (by omega)]; exact ih (by omega) z (by omega)
    · have hxy := adj_ne hadj
      simp only [Event.next, if_neg hxy]
      cases hb : h[t].blue
      · simp only [Bool.false_eq_true, if_false]
        simp only [mover, hb, Bool.false_eq_true, if_false] at hmx
        have hxlt : h[t].x < m + t := by
          by_contra hge; rw [ih (by omega) _ (by omega)] at hmx; exact absurd hmx (by simp)
        rw [moveR_apply]
        have hyz : z ≠ h[t].y := by rcases hadj with h1 | h1 <;> omega
        have hxz : z ≠ h[t].x := by omega
        rw [if_neg hyz, if_neg hxz]; exact ih (by omega) z (by omega)
      · simp only [if_true]; exact ih (by omega) z (by omega)

/-- **Equation (1).** If red returns to its starting configuration, red events and red wall loops have the same
parity. -/
theorem redEvents_parity {start : State} {h : List Event} (hl : Legal start h) {m : ℕ}
    (hfin : ∀ z, m ≤ z → start.1 z = false) (hret : (states start h h.length).1 = start.1) :
    (redEvents h) % 2 = (redLoops h) % 2 := by
  set B := m + h.length + 1 with hB
  have hbound := red_bound hl hfin
  -- invariant: oddRed + redMoves has constant parity
  have inv : ∀ t ≤ h.length, (oddRed B (states start h t) + redMoves h t) % 2 = (oddRed B start) % 2 := by
    intro t
    induction t with
    | zero => intro _; simp [states, redMoves]
    | succ t ih =>
      intro ht
      have ht' : t < h.length := by omega
      have hrm : redMoves h (t + 1) = redMoves h t +
          (if (h.getD t default).blue = false ∧ (h.getD t default).x ≠ (h.getD t default).y then 1 else 0) := by
        unfold redMoves; rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hc
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rfl
      rw [hrm, states_succ _ _ t ht', getD_eq_get h t ht']
      rw [getD_eq_get h t ht'] at hrm
      obtain ⟨hmx, hl0 | ⟨hadj, hmy⟩⟩ := hl t ht'
      · have hxy : h[t].x = h[t].y := by omega
        rw [next_loop _ _ hxy, if_neg (by simp [hxy])]; simpa using ih (by omega)
      · have hxy := adj_ne hadj
        simp only [Event.next, if_neg hxy]
        cases hb : h[t].blue
        · -- a red move toggles exactly one odd site
          simp only [Bool.false_eq_true, if_false]
          simp only [mover, hb, Bool.false_eq_true, if_false] at hmx hmy
          try rw [if_pos (⟨hb, hxy⟩ : h[t].blue = false ∧ h[t].x ≠ h[t].y)]
          have hxm : h[t].x < m + t := by
            by_contra hge; rw [hbound t (by omega) _ (by omega)] at hmx; exact absurd hmx (by simp)
          have hxB : h[t].x < B := by omega
          have hyB : h[t].y < B := by rcases hadj with h1 | h1 <;> omega
          -- a red move toggles exactly one odd site among x, y
          have ihl := ih (by omega)
          unfold oddRed at ihl ⊢
          simp only at ihl ⊢
          set r := (states start h t).1
          set x := h[t].x
          set y := h[t].y
          have hxy' : x ≠ y := hxy
          have hpar : x % 2 ≠ y % 2 := by rcases hadj with h1 | h1 <;> omega
          have hF : ∀ z, (moveR r x y z = true ∧ z % 2 = 1) ↔
              (if z = y then y % 2 = 1 else if z = x then False else (r z = true ∧ z % 2 = 1)) := by
            intro z; rw [moveR_apply]
            split_ifs with h1 h2
            · subst h1; simp
            · simp
            · rfl
          by_cases hxo : x % 2 = 1
          · have hyo : ¬ y % 2 = 1 := by omega
            have : ((Finset.range B).filter fun z => moveR r x y z = true ∧ z % 2 = 1) =
                ((Finset.range B).filter fun z => r z = true ∧ z % 2 = 1).erase x := by
              ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, hF]
              split_ifs with h1 h2
              · subst h1; constructor
                · intro hh; exact absurd hh.2 hyo
                · rintro ⟨_, _, h3, _⟩; rw [hmy] at h3; exact absurd h3 (by simp)
              · subst h2; simp
              · constructor
                · rintro ⟨hz, h3⟩; exact ⟨h2, hz, h3⟩
                · rintro ⟨_, hz, h3⟩; exact ⟨hz, h3⟩
            rw [this, Finset.card_erase_of_mem (by simp [Finset.mem_filter, hxB, hmx, hxo])]
            have : 0 < ((Finset.range B).filter fun z => r z = true ∧ z % 2 = 1).card :=
              Finset.card_pos.2 ⟨x, by simp [Finset.mem_filter, hxB, hmx, hxo]⟩
            rw [if_pos ⟨trivial, hxy'⟩]
            omega
          · have hyo : y % 2 = 1 := by omega
            have hyn : y ∉ ((Finset.range B).filter fun z => r z = true ∧ z % 2 = 1) := by
              simp [Finset.mem_filter, hmy]
            have : ((Finset.range B).filter fun z => moveR r x y z = true ∧ z % 2 = 1) =
                insert y ((Finset.range B).filter fun z => r z = true ∧ z % 2 = 1) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range, hF]
              split_ifs with h1 h2
              · subst h1; simp [hyB, hyo]
              · subst h2; constructor
                · intro hh; exact absurd hh.2 (by trivial)
                · rintro (h3 | ⟨_, h3, h4⟩)
                  · exact absurd h3 hxy'
                  · exact absurd h4 hxo
              · constructor
                · rintro ⟨hz, h3⟩; exact Or.inr ⟨hz, h3⟩
                · rintro (h3 | ⟨hz, h3⟩)
                  · exact absurd h3 h1
                  · exact ⟨hz, h3⟩
            rw [this, Finset.card_insert_of_notMem hyn, if_pos ⟨trivial, hxy'⟩]
            omega
        · have hbt : h[t].blue = true := by simpa using hb
          have ihl := ih (by omega)
          simp only [hbt, if_true, Bool.true_eq_false, false_and, if_false, add_zero, oddRed] at ihl ⊢
          exact ihl
  have hend := inv h.length le_rfl
  have hor : oddRed B (states start h h.length) = oddRed B start := by simp only [oddRed, hret]
  rw [hor] at hend
  -- red events = red loops + red moves
  have hsplit : redEvents h = redLoops h + redMoves h h.length := by
    unfold redEvents redLoops redMoves
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_union, redLoop, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨ht, hb⟩; by_cases hxy : (h.getD t default).x = (h.getD t default).y
        · exact Or.inl ⟨ht, hxy, hb⟩
        · exact Or.inr ⟨ht, hb, hxy⟩
      · rintro (⟨ht, _, hb⟩ | ⟨ht, hb, _⟩) <;> exact ⟨ht, hb⟩
    · rw [Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_filter, redLoop, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact h2.2.2 h1.2.1
  rw [hsplit]; omega

end WilfInvolution
