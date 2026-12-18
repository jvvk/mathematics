import LeanProofs.WilfInvolution.Fold

/-!
# Wilf's identity, Section 5: fixed points = closed walks of `2m` non-colliding particles on `ℤ`

`F u` folds a closed walk `u` of the `2m` particles: take the `N`-coloured history `H0` and recolour each component
so that its least vertex gets the colour equal to its side (`K`). Then `F u` is a fixed point of the involution,
`U (F u) = u` and `F (U h) = h` for every fixed closed history `h`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

lemma col0_Qm (m : ℕ) : col0 (Qm m) = stdStart m := by
  ext z
  · rw [(col0_apply _ z).1]; simp only [Qm, pos, stdStart]; by_cases hz : z < m <;> simp [hz] <;> omega
  · rw [(col0_apply _ z).2]; simp only [Qm, pos, stdStart]; by_cases hz : z < m <;> simp [hz] <;> omega

/-- A closed legal walk of the unfolded particles. -/
structure UGood (m : ℕ) (u : List UEv) : Prop where
  legal : ULegal (Qm m) u
  ret : ustates (Qm m) u u.length = Qm m

variable {m : ℕ} {u : List UEv}

/-- The `N`-coloured folded history from the standard start. -/
noncomputable abbrev HH (m : ℕ) (u : List UEv) : List Event := H0 (Qm m) u

lemma HH_states (hu : UGood m u) (t : ℕ) (ht : t ≤ u.length) :
    states (stdStart m) (HH m u) t = col0 (ustates (Qm m) u t) := by
  rw [← col0_Qm]; exact (H0_hist hu.legal).2 t ht

lemma HH_length : (HH m u).length = u.length := H0_length _ _

lemma HH_good (hu : UGood m u) : Good (stdStart m) (HH m u) m where
  legal := by rw [← col0_Qm]; exact (H0_hist hu.legal).1
  h0 := stdStart_nosingle m
  hL := by
    rw [HH_length, HH_states hu _ le_rfl, hu.ret, col0_Qm]; exact stdStart_nosingle m
  fin := by intro z hz; simp [stdStart]; omega

lemma H0ev_loop {Q : UState} {e : UEv} (hl : e.legal Q) (hxy : (H0ev Q e).x = (H0ev Q e).y) :
    single (col0 Q).1 (col0 Q).2 0 := by
  obtain ⟨x, b, y, hp, (⟨hq, hadj⟩ | ⟨rfl, rfl, hq⟩)⟩ := uev_shape hl
  · have hne := adj_ne hadj
    simp [H0ev, hp, hq, fold_pos, hne, recolourEv] at hxy
  · obtain ⟨hQp, -, hQq⟩ := hl
    rw [hp] at hQp; rw [hq] at hQq
    rw [single_col0]; cases b <;> simp_all

lemma HH_get (t : ℕ) (ht : t < (HH m u).length) :
    (HH m u)[t] = H0ev (ustates (Qm m) u t) (u[t]'(by rw [HH_length] at ht; exact ht)) := H0_get _ _ t ht

lemma HH_noDouble (hu : UGood m u) : doubleLoops (stdStart m) (HH m u) = ∅ := by
  ext t
  simp only [doubleLoops, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro ht hxy
  rw [getD_eq_get _ t ht] at hxy
  rw [HH_states hu t (by rw [HH_length] at ht; omega)]
  have ht' : t < u.length := by rw [HH_length] at ht; exact ht
  rw [HH_get t ht] at hxy
  exact H0ev_loop (hu.legal t ht') hxy

lemma HH_side (hu : UGood m u) (t : ℕ) (ht : t < (HH m u).length) {a c : ℕ × ℕ}
    (he : StepEdge (states (stdStart m) (HH m u) t) (HH m u)[t] a c) :
    (a.1 ≠ c.1 → sQ (Qm m) u (t + c.1) c.2 = xor (sQ (Qm m) u (t + a.1) a.2) (decide (a.2 = 0) && lp (HH m u) t)) ∧
      (a.1 = c.1 → sQ (Qm m) u (t + c.1) c.2 = !sQ (Qm m) u (t + a.1) a.2) := by
  rw [← col0_Qm] at he; exact H0_side hu.legal t ht he

lemma arch_lp {st : State} {ev : Event} {a c : ℕ × ℕ} (he : StepEdge st ev a c) (hsame : a.1 = c.1) :
    ev.x ≠ ev.y := by
  cases he with
  | vert => simp at hsame
  | e10 => simp at hsame
  | e21 => simp at hsame
  | e11 hne => exact hne
  | e20 hne => exact hne

lemma HH_oddMarks (hu : UGood m u) : oddMarks (stdStart m) (HH m u) = ∅ := by
  apply oddMarks_of_potential (HH_good hu)
    (fun v => xor (sQ (Qm m) u v.1 v.2) ((states (stdStart m) (HH m u) v.1).2 v.2))
  intro t ht a c he
  have hs := HH_side hu t ht he
  have hc := colour_step ((HH_good hu).legal t ht) he
  obtain ⟨ha, hc'⟩ := he.offsets
  rw [at01_states t ht _ ha, at01_states t ht _ hc'] at hc
  simp only
  by_cases hsame : a.1 = c.1
  · have hlp : lp (HH m u) t = false := by rw [lp_eq _ t ht]; simpa using arch_lp he hsame
    rw [hs.2 hsame, hc.2 hsame, hlp]
    cases sQ (Qm m) u (t + a.1) a.2 <;> cases (states (stdStart m) (HH m u) (t + a.1)).2 a.2 <;> simp
  · rw [hs.1 hsame, hc.1 hsame]
    cases sQ (Qm m) u (t + a.1) a.2 <;> cases (states (stdStart m) (HH m u) (t + a.1)).2 a.2 <;>
      cases (decide (a.2 = 0) && lp (HH m u) t) <;> rfl

/-! ## The recolouring `K` and the folded history `F u` -/

/-- Flag of a vertex: recolour its component when the root's colour differs from its side. -/
noncomputable def KK (m : ℕ) (u : List UEv) (v : ℕ × ℕ) : Bool :=
  if Pv (stdStart m) (HH m u) v then
    xor (sQ (Qm m) u (rootV (stdStart m) (HH m u) m v).1 (rootV (stdStart m) (HH m u) m v).2)
      ((states (stdStart m) (HH m u) (rootV (stdStart m) (HH m u) m v).1).2 (rootV (stdStart m) (HH m u) m v).2)
  else false

lemma KK_cons (hu : UGood m u) : ∀ a c, HEdge (stdStart m) (HH m u) a c → KK m u a = KK m u c := by
  intro a c he
  obtain ⟨ha, hc⟩ := hedge_Pv (HH_good hu) he
  unfold KK; rw [if_pos ha, if_pos hc, rootV_eq (HH_good hu) ha (Relation.EqvGen.rel _ _ he)]

/-- **The folded fixed history of a closed particle walk.** -/
noncomputable def Fu (m : ℕ) (u : List UEv) : List Event := recolourHist (stdStart m) (HH m u) (KK m u)

lemma Fu_eq : Fu m u = recolourHist (stdStart m) (HH m u) (KK m u) := rfl

lemma Fu_length : (Fu m u).length = u.length := by rw [Fu, recolourHist_length, HH_length]

lemma Fu_get_xy (t : ℕ) (ht : t < (Fu m u).length) (ht' : t < (HH m u).length) :
    (Fu m u)[t].x = (HH m u)[t].x ∧ (Fu m u)[t].y = (HH m u)[t].y := by
  have := recolourHist_get (stdStart m) (HH m u) (KK m u) t ht'
  simp only [Fu_eq, this]; exact ⟨rfl, rfl⟩

lemma Fu_legal (hu : UGood m u) : Legal (stdStart m) (Fu m u) :=
  (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).1

lemma Fu_states (hu : UGood m u) (t : ℕ) (ht : t ≤ u.length) :
    states (stdStart m) (Fu m u) t = swapAt (fun z => KK m u (t, z)) (col0 (ustates (Qm m) u t)) := by
  rw [Fu, (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).2 t
    (by rw [HH_length]; exact ht), HH_states hu t ht]

lemma Fu_hedge (hu : UGood m u) (a c : ℕ × ℕ) : HEdge (stdStart m) (Fu m u) a c ↔ HEdge (stdStart m) (HH m u) a c :=
  hedge_recolour (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m) a c

lemma Fu_ret (hu : UGood m u) : states (stdStart m) (Fu m u) (Fu m u).length = stdStart m := by
  rw [Fu_length, Fu_states hu _ le_rfl, hu.ret, col0_Qm]
  ext z <;> simp [swapAt, stdStart]

lemma Fu_good (hu : UGood m u) : Good (stdStart m) (Fu m u) m where
  legal := Fu_legal hu
  h0 := stdStart_nosingle m
  hL := by rw [Fu_ret hu]; exact stdStart_nosingle m
  fin := by intro z hz; simp [stdStart]; omega

/-- **`F u` is a fixed point of the involution.** -/
theorem Fu_fixed (hu : UGood m u) : invol (stdStart m) (Fu m u) = Fu m u := by
  obtain ⟨hm, hdl⟩ := marks_recolour (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)
  have hEq : Relation.EqvGen (HEdge (stdStart m) (recolourHist (stdStart m) (HH m u) (KK m u))) =
      Relation.EqvGen (HEdge (stdStart m) (HH m u)) := eqvGen_congr (Fu_hedge hu)
  have hd : ¬ (doubleLoops (stdStart m) (Fu m u)).Nonempty := by
    rw [Fu, hdl, HH_noDouble hu]; simp
  have ho : ¬ (oddMarks (stdStart m) (Fu m u)).Nonempty := by
    have : oddMarks (stdStart m) (Fu m u) = oddMarks (stdStart m) (HH m u) := by
      unfold Fu; simp only [oddMarks, hm, hEq]
    rw [this, HH_oddMarks hu]; simp
  simp [invol, hd, ho]

/-! ## `U (F u) = u` -/

lemma rootV_congr {start : State} {h h' : List Event} (hlen : h.length = h'.length)
    (hP : ∀ v, Pv start h v ↔ Pv start h' v) (hE : ∀ a c, HEdge start h a c ↔ HEdge start h' a c) (v : ℕ × ℕ) :
    rootV start h m v = rootV start h' m v := by
  have hvs : vertSet start h m = vertSet start h' m := by
    ext w; simp only [vertSet, Finset.mem_filter, hlen, hP]
  have hEq : Relation.EqvGen (HEdge start h) = Relation.EqvGen (HEdge start h') := by
    have : HEdge start h = HEdge start h' := by funext a c; exact propext (hE a c)
    rw [this]
  have hcl : classV start h m v = classV start h' m v := by unfold classV; rw [hvs, hEq]
  unfold rootV; simp only [hcl]

lemma Pv_Fu (hu : UGood m u) (v : ℕ × ℕ) : Pv (stdStart m) (Fu m u) v ↔ Pv (stdStart m) (HH m u) v := by
  unfold Pv; rw [Fu_length, HH_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).2 v.1
      (by rw [HH_length]; exact h1)
    rw [Fu_eq, this, single_swapAt] at h2; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).2 v.1
      (by rw [HH_length]; exact h1)
    rw [Fu_eq, this, single_swapAt]; exact h2

lemma rootV_Fu (hu : UGood m u) (v : ℕ × ℕ) :
    rootV (stdStart m) (Fu m u) m v = rootV (stdStart m) (HH m u) m v :=
  rootV_congr (by rw [Fu_length, HH_length]) (Pv_Fu hu) (Fu_hedge hu) v

/-- At the root, the colour of `F u` is the side. -/
lemma Fu_blue_root (hu : UGood m u) {v : ℕ × ℕ} (hv : Pv (stdStart m) (HH m u) v) :
    (states (stdStart m) (Fu m u) (rootV (stdStart m) (HH m u) m v).1).2 (rootV (stdStart m) (HH m u) m v).2 =
      sQ (Qm m) u (rootV (stdStart m) (HH m u) m v).1 (rootV (stdStart m) (HH m u) m v).2 := by
  set r := rootV (stdStart m) (HH m u) m v with hr
  obtain ⟨hrP, hrel⟩ := rootV_spec (HH_good hu) hv
  rw [← hr] at hrP hrel
  have hrr : rootV (stdStart m) (HH m u) m r = r := by
    rw [hr]; exact (rootV_eq (HH_good hu) hrP (Relation.EqvGen.symm _ _ hrel)).trans rfl
  have hst := (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).2 r.1
    hrP.1
  rw [Fu_eq, hst]
  have hK : KK m u (r.1, r.2) = xor (sQ (Qm m) u r.1 r.2) ((states (stdStart m) (HH m u) r.1).2 r.2) := by
    unfold KK; rw [if_pos hrP, hrr]
  have hs := hrP.2
  simp only [swapAt, hK]
  unfold single at hs
  revert hs
  cases sQ (Qm m) u r.1 r.2 <;> cases (states (stdStart m) (HH m u) r.1).1 r.2 <;>
    cases (states (stdStart m) (HH m u) r.1).2 r.2 <;> simp

lemma KK_flag_cons (hu : UGood m u) (t : ℕ) (ht : t < (HH m u).length) :
    ∀ a c, StepEdge (states (stdStart m) (HH m u) t) (HH m u)[t] a c →
      flagAt (fun z => KK m u (t, z)) (fun z => KK m u (t + 1, z)) a =
        flagAt (fun z => KK m u (t, z)) (fun z => KK m u (t + 1, z)) c := by
  intro a c he
  obtain ⟨ha, hc⟩ := he.offsets
  have hE := KK_cons hu _ _ ⟨t, ht, a, c, he, rfl, rfl⟩
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> simp_all [flagAt]

/-- **The sides of `F u` are the sides of `u`.** -/
theorem Fu_sides (hu : UGood m u) (t : ℕ) (ht : t ≤ u.length) (z : ℕ)
    (hz : single (states (stdStart m) (Fu m u) t).1 (states (stdStart m) (Fu m u) t).2 z) :
    sdH (Fu_good hu) t z = sQ (Qm m) u t z := by
  set GF := Fu_good hu
  have hfix := Fu_fixed hu
  let D : ℕ × ℕ → Bool := fun v => xor (sdH GF v.1 v.2) (sQ (Qm m) u v.1 v.2)
  have hD : ∀ a c, HEdge (stdStart m) (Fu m u) a c → D a = D c := by
    rintro _ _ ⟨s, hs, a, c, he, rfl, rfl⟩
    have hs' : s < (HH m u).length := by rw [HH_length, ← Fu_length]; exact hs
    have h1 := side_edge (G := GF) hfix s hs he
    have hstF : states (stdStart m) (Fu m u) s = swapAt (fun z => KK m u (s, z)) (states (stdStart m) (HH m u) s) := by
      rw [Fu]; exact (recolour_hist (HH_good hu).legal (KK m u) (KK_cons hu) (stdStart_nosingle m)).2 s (by omega)
    have hevF : (Fu m u)[s] = recolourEv (states (stdStart m) (HH m u) s) (HH m u)[s]
        (fun z => KK m u (s, z)) (fun z => KK m u (s + 1, z)) := recolourHist_get _ _ _ s hs'
    have heH : StepEdge (states (stdStart m) (HH m u) s) (HH m u)[s] a c := by
      rw [hstF, hevF] at he
      exact (stepEdge_recolour _ _ ((HH_good hu).legal s hs') _ _ (KK_flag_cons hu s hs')).1 he
    have h2 := HH_side hu s hs' heH
    have hlp : lp (Fu m u) s = lp (HH m u) s := by rw [lp_eq _ s hs, lp_eq _ s hs', hevF]; rfl
    rw [hlp] at h1
    simp only [D]
    by_cases hsame : a.1 = c.1
    · rw [h1.2 hsame, h2.2 hsame]; cases sdH GF (s + a.1) a.2 <;> cases sQ (Qm m) u (s + a.1) a.2 <;> rfl
    · rw [h1.1 hsame, h2.1 hsame]
      cases sdH GF (s + a.1) a.2 <;> cases sQ (Qm m) u (s + a.1) a.2 <;>
        cases (decide (a.2 = 0) && lp (HH m u) s) <;> rfl
  have hvF : Pv (stdStart m) (Fu m u) (t, z) := ⟨by rw [Fu_length]; exact ht, hz⟩
  have hvH := (Pv_Fu hu _).1 hvF
  obtain ⟨-, hrel⟩ := rootV_spec GF hvF
  have hDv := eqvGen_const D hD hrel
  have hroot : δV GF (rootV (stdStart m) (Fu m u) m (t, z)) = false := δV_root (G := GF) hfix (t, z) hvF
  rw [rootV_Fu hu] at hroot hDv
  have hb := Fu_blue_root hu hvH
  have : D (t, z) = false := by
    rw [hDv]; simp only [D, sdH, hroot, Bool.xor_false, hb]; cases sQ (Qm m) u _ _ <;> rfl
  simp only [D] at this
  revert this; cases sdH GF t z <;> cases sQ (Qm m) u t z <;> simp

lemma bne_iff_ne' (a b : Bool) : (a != b) = decide (a ≠ b) := by cases a <;> cases b <;> rfl

/-- **The configurations of `U (F u)` are those of `u`.** -/
theorem Fu_unf (hu : UGood m u) (t : ℕ) (ht : t ≤ u.length) :
    unf (states (stdStart m) (Fu m u) t) (sdH (Fu_good hu) t) = ustates (Qm m) u t := by
  funext p; obtain ⟨z, b, rfl⟩ := exists_pos p
  rw [unf_pos]
  set Q := ustates (Qm m) u t
  have hS := Fu_states hu t ht
  have hand : ((states (stdStart m) (Fu m u) t).1 z && (states (stdStart m) (Fu m u) t).2 z) =
      (Q (pos z false) && Q (pos z true)) := by
    rw [hS, swapAt_and, (col0_apply Q z).1, (col0_apply Q z).2]
    cases Q (pos z false) <;> cases Q (pos z true) <;> simp
  have hsing : single (states (stdStart m) (Fu m u) t).1 (states (stdStart m) (Fu m u) t).2 z ↔
      Q (pos z false) ≠ Q (pos z true) := by rw [hS, single_swapAt, single_col0]
  rw [hand]
  by_cases hs : single (states (stdStart m) (Fu m u) t).1 (states (stdStart m) (Fu m u) t).2 z
  · have hsd := Fu_sides hu t ht z hs
    have hne := hsing.1 hs
    have hb : ((states (stdStart m) (Fu m u) t).1 z != (states (stdStart m) (Fu m u) t).2 z) = true := by
      rw [bne_iff_ne']; exact decide_eq_true hs
    rw [hb, hsd]
    have hsq : sQ (Qm m) u t z = Q (pos z true) := rfl
    rw [hsq]
    revert hne; cases b <;> cases Q (pos z false) <;> cases Q (pos z true) <;> simp
  · have hb : ((states (stdStart m) (Fu m u) t).1 z != (states (stdStart m) (Fu m u) t).2 z) = false := by
      rw [bne_iff_ne']; exact decide_eq_false hs
    have hne : Q (pos z false) = Q (pos z true) := not_not.1 (fun h1 => hs (hsing.2 h1))
    rw [hb]; revert hne; cases b <;> cases Q (pos z false) <;> cases Q (pos z true) <;> simp

lemma uev_determined {Q : UState} {e e' : UEv} (hl : e.legal Q) (hl' : e'.legal Q)
    (hn : UEv.next Q e = UEv.next Q e') : e = e' := by
  obtain ⟨p, q⟩ := e; obtain ⟨p', q'⟩ := e'
  obtain ⟨hp, hadj, hq⟩ := hl; obtain ⟨hp', hadj', hq'⟩ := hl'
  simp only at hp hadj hq hp' hadj' hq'
  have hpq : p ≠ q := by intro h1; rw [h1] at hp; rw [hp] at hq; simp at hq
  have hqq : q = q' := by
    by_contra hne
    have h1 := congrFun hn q
    simp only [UEv.next, eq_self_iff_true, if_true, if_neg hne] at h1
    by_cases h3 : q = p'
    · rw [if_pos h3] at h1; exact absurd h1 (by simp)
    · rw [if_neg h3, hq] at h1; exact absurd h1 (by simp)
  subst hqq
  have hpp : p = p' := by
    by_contra hne
    have h2 := congrFun hn p
    simp only [UEv.next, if_neg hpq, eq_self_iff_true, if_true, if_neg hne, hp] at h2
    exact absurd h2 (by simp)
  subst hpp; rfl

/-- **`U (F u) = u`.** -/
theorem U_Fu (hu : UGood m u) : Uh (Fu_good hu) = u := by
  set GF := Fu_good hu
  have hfix := Fu_fixed hu
  obtain ⟨hst, hleg, -⟩ := U_hist (G := GF) hfix (Fu_ret hu)
  rw [unf_std] at hst hleg
  have hlen : (Uh GF).length = u.length := by rw [Uh_length, Fu_length]
  have hQ : ∀ t ≤ u.length, ustates (Qm m) (Uh GF) t = ustates (Qm m) u t := by
    intro t ht; rw [hst t (by rw [Fu_length]; exact ht), Fu_unf hu t ht]
  apply List.ext_getElem hlen
  intro t h1 h2
  apply uev_determined (hleg t h1) (by rw [hQ t (by omega)]; exact hu.legal t h2)
  rw [← ustates_succ _ _ t h1, hQ t (by omega), ← ustates_succ _ _ t h2, hQ (t + 1) (by omega)]

/-! ## `F (U h) = h` -/

section FU

variable {h : List Event} (G : Good (stdStart m) h m) (hfix : invol (stdStart m) h = h)
  (hret : states (stdStart m) h h.length = stdStart m)

include hfix hret in
lemma Uh_good : UGood m (Uh G) := by
  obtain ⟨-, hleg, hcl⟩ := U_hist (G := G) hfix hret
  rw [unf_std] at hleg hcl
  exact ⟨hleg, hcl⟩

include hfix hret in
lemma Uh_ustates (t : ℕ) (ht : t ≤ h.length) :
    ustates (Qm m) (Uh G) t = unf (states (stdStart m) h t) (sdH G t) := by
  have := (U_hist (G := G) hfix hret).1 t ht; rwa [unf_std] at this

lemma unf_and_single (st : State) (sd : ℕ → Bool) (z : ℕ) :
    (unf st sd (pos z false) && unf st sd (pos z true)) = (st.1 z && st.2 z) ∧
      (unf st sd (pos z false) ≠ unf st sd (pos z true) ↔ single st.1 st.2 z) := by
  rw [unf_pos, unf_pos]; unfold single
  cases st.1 z <;> cases st.2 z <;> cases sd z <;> simp

include hfix hret in
lemma HH_Uh_occ (t : ℕ) (ht : t ≤ h.length) :
    sameOcc (states (stdStart m) (HH m (Uh G)) t) (states (stdStart m) h t) := by
  have hu := Uh_good G hfix hret
  rw [HH_states hu t (by rw [Uh_length]; exact ht), Uh_ustates G hfix hret t ht]
  intro z
  obtain ⟨hand, hsing⟩ := unf_and_single (states (stdStart m) h t) (sdH G t) z
  refine ⟨by rw [single_col0]; exact hsing, ?_⟩
  rw [(col0_apply _ z).1, (col0_apply _ z).2, ← hand]
  cases unf (states (stdStart m) h t) (sdH G t) (pos z false) <;>
    cases unf (states (stdStart m) h t) (sdH G t) (pos z true) <;> simp

include hfix hret in
lemma HH_Uh_move (t : ℕ) (ht : t < h.length) (ht' : t < (HH m (Uh G)).length) :
    ((HH m (Uh G))[t]).x = h[t].x ∧ ((HH m (Uh G))[t]).y = h[t].y := by
  rw [HH_get t ht']
  have hg : (Uh G)[t]'(by rw [Uh_length]; exact ht) = uev G t := Uh_get t _
  rw [hg]
  have hgd := getD_eq_get h t ht
  obtain ⟨hmx, hloop | ⟨hadj, -⟩⟩ := G.legal t ht
  · have hxy : h[t].x = h[t].y := hloop.1.trans hloop.2.symm
    have : uev G t = ⟨pos 0 (sdH G t 0), pos 0 (!sdH G t 0)⟩ := by unfold uev; rw [hgd, if_pos hxy]
    rw [this]; simp [H0ev, fold_pos, hloop.1, hloop.2]
  · have hxy := adj_ne hadj
    unfold uev; rw [hgd, if_neg hxy]
    simp [H0ev, fold_pos, hxy, recolourEv]

include hfix hret in
lemma HH_Uh_hedge (a c : ℕ × ℕ) :
    HEdge (stdStart m) (HH m (Uh G)) a c ↔ HEdge (stdStart m) h a c := by
  have hu := Uh_good G hfix hret
  have hlen : (HH m (Uh G)).length = h.length := by rw [HH_length, Uh_length]
  constructor
  · rintro ⟨t, ht, u1, v1, he, rfl, rfl⟩
    have ht' : t < h.length := by rw [← hlen]; exact ht
    obtain ⟨hx, hy⟩ := HH_Uh_move G hfix hret t ht' ht
    refine ⟨t, ht', u1, v1, stepEdge_iff ((HH_good hu).legal t ht) (G.legal t ht') hx hy
      (HH_Uh_occ G hfix hret t (by omega)) he, rfl, rfl⟩
  · rintro ⟨t, ht, u1, v1, he, rfl, rfl⟩
    have ht' : t < (HH m (Uh G)).length := by rw [hlen]; exact ht
    obtain ⟨hx, hy⟩ := HH_Uh_move G hfix hret t ht ht'
    have hocc := HH_Uh_occ G hfix hret t (by omega)
    have hocc' : sameOcc (states (stdStart m) h t) (states (stdStart m) (HH m (Uh G)) t) := fun z =>
      ⟨(hocc z).1.symm, (hocc z).2.symm⟩
    exact ⟨t, ht', u1, v1, stepEdge_iff (G.legal t ht) ((HH_good hu).legal t ht') hx.symm hy.symm hocc' he, rfl, rfl⟩

include hfix hret in
/-- **The folded history of the unfolding has the original states.** -/
theorem Fu_Uh_states (t : ℕ) (ht : t ≤ h.length) :
    states (stdStart m) (Fu m (Uh G)) t = states (stdStart m) h t := by
  have hu := Uh_good G hfix hret
  have hlenU : (Uh G).length = h.length := Uh_length
  have hS := Fu_states hu t (by rw [hlenU]; exact ht)
  have hoccH := HH_Uh_occ G hfix hret t ht
  have hHst := HH_states hu t (by rw [hlenU]; exact ht)
  -- occupancy of F u agrees with h
  have hocc : sameOcc (states (stdStart m) (Fu m (Uh G)) t) (states (stdStart m) h t) := by
    intro z
    have := hoccH z
    rw [hHst] at this
    rw [hS, single_swapAt, swapAt_and]; exact this
  -- the phi functions of F u and of h agree on every single vertex
  have hEF : ∀ a c, HEdge (stdStart m) (Fu m (Uh G)) a c ↔ HEdge (stdStart m) h a c := fun a c =>
    (Fu_hedge hu a c).trans (HH_Uh_hedge G hfix hret a c)
  have hphi : ∀ z, single (states (stdStart m) h t).1 (states (stdStart m) h t).2 z →
      phi (states (stdStart m) (Fu m (Uh G)) t) z = phi (states (stdStart m) h t) z := by
    intro z hz
    have hv : Pv (stdStart m) h (t, z) := ⟨ht, hz⟩
    have hvH : Pv (stdStart m) (HH m (Uh G)) (t, z) :=
      ⟨by rw [HH_length, hlenU]; exact ht, (hoccH z).1.2 hz⟩
    have hrH : rootV (stdStart m) (HH m (Uh G)) m (t, z) = rootV (stdStart m) h m (t, z) :=
      rootV_congr (by rw [HH_length, hlenU])
        (fun w => ⟨fun h1 => ⟨by have := h1.1; rw [HH_length, hlenU] at this; exact this,
          (HH_Uh_occ G hfix hret w.1 (by have := h1.1; rw [HH_length, hlenU] at this; exact this) w.2).1.1 h1.2⟩,
          fun h1 => ⟨by rw [HH_length, hlenU]; exact h1.1,
          (HH_Uh_occ G hfix hret w.1 h1.1 w.2).1.2 h1.2⟩⟩)
        (HH_Uh_hedge G hfix hret) (t, z)
    set r := rootV (stdStart m) h m (t, z) with hr
    obtain ⟨hrP, hrel⟩ := rootV_spec G hv
    rw [← hr] at hrP hrel
    -- colours at the root agree
    have hbF := Fu_blue_root hu hvH
    rw [hrH] at hbF
    have hδ : δV G r = false := δV_root (G := G) hfix (t, z) hv
    have hsq : sQ (Qm m) (Uh G) r.1 r.2 = (states (stdStart m) h r.1).2 r.2 := by
      simp only [sQ]; rw [Uh_ustates G hfix hret r.1 hrP.1, unf_pos]
      have hs := hrP.2; unfold single at hs
      simp only [sdH, hδ, Bool.xor_false]
      revert hs; cases (states (stdStart m) h r.1).1 r.2 <;> cases (states (stdStart m) h r.1).2 r.2 <;> simp
    rw [hsq] at hbF
    have hoccr : sameOcc (states (stdStart m) (Fu m (Uh G)) r.1) (states (stdStart m) h r.1) := by
      intro z'
      have := HH_Uh_occ G hfix hret r.1 hrP.1 z'
      rw [HH_states hu r.1 (by rw [hlenU]; exact hrP.1)] at this
      rw [Fu_states hu r.1 (by rw [hlenU]; exact hrP.1), single_swapAt, swapAt_and]; exact this
    have hphir : phi (states (stdStart m) (Fu m (Uh G)) r.1) r.2 = phi (states (stdStart m) h r.1) r.2 := by
      have hsF := (hoccr r.2).1.2 hrP.2
      have hsh := hrP.2
      have hN : N (states (stdStart m) (Fu m (Uh G)) r.1).1 (states (stdStart m) (Fu m (Uh G)) r.1).2 r.2 =
          N (states (stdStart m) h r.1).1 (states (stdStart m) h r.1).2 r.2 := N_congr (fun w _ => (hoccr w).1)
      unfold phi; rw [hN]
      unfold single at hsF hsh
      have h1 : (states (stdStart m) (Fu m (Uh G)) r.1).1 r.2 = !(states (stdStart m) (Fu m (Uh G)) r.1).2 r.2 := by
        revert hsF; cases (states (stdStart m) (Fu m (Uh G)) r.1).1 r.2 <;>
          cases (states (stdStart m) (Fu m (Uh G)) r.1).2 r.2 <;> simp
      have h2 : (states (stdStart m) h r.1).1 r.2 = !(states (stdStart m) h r.1).2 r.2 := by
        revert hsh; cases (states (stdStart m) h r.1).1 r.2 <;> cases (states (stdStart m) h r.1).2 r.2 <;> simp
      rw [h1, h2, hbF]
    -- phi is constant on components
    have hF := eqvGen_const (fun w : ℕ × ℕ => phi (states (stdStart m) (Fu m (Uh G)) w.1) w.2)
      (fun a c he => phi_hedge (Fu_legal hu) he) ((eqvGen_congr hEF).symm ▸ hrel)
    have hh := eqvGen_const (fun w : ℕ × ℕ => phi (states (stdStart m) h w.1) w.2)
      (fun a c he => phi_hedge G.legal he) hrel
    simp only at hF hh
    rw [hF, hh, hphir]
  ext z
  · by_cases hz : single (states (stdStart m) h t).1 (states (stdStart m) h t).2 z
    · have hp := hphi z hz
      have hzF := (hocc z).1.2 hz
      have hN : N (states (stdStart m) (Fu m (Uh G)) t).1 (states (stdStart m) (Fu m (Uh G)) t).2 z =
          N (states (stdStart m) h t).1 (states (stdStart m) h t).2 z := N_congr (fun w _ => (hocc w).1)
      unfold phi at hp; rw [hN] at hp
      revert hp; cases (states (stdStart m) (Fu m (Uh G)) t).1 z <;> cases (states (stdStart m) h t).1 z <;> simp <;> omega
    · have hzF : ¬ single (states (stdStart m) (Fu m (Uh G)) t).1 (states (stdStart m) (Fu m (Uh G)) t).2 z :=
        fun h1 => hz ((hocc z).1.1 h1)
      have ha := (hocc z).2
      unfold single at hz hzF; push_neg at hz hzF
      revert ha; rw [hz, hzF]; cases (states (stdStart m) (Fu m (Uh G)) t).2 z <;>
        cases (states (stdStart m) h t).2 z <;> simp
  · by_cases hz : single (states (stdStart m) h t).1 (states (stdStart m) h t).2 z
    · have hp := hphi z hz
      have hzF := (hocc z).1.2 hz
      have hN : N (states (stdStart m) (Fu m (Uh G)) t).1 (states (stdStart m) (Fu m (Uh G)) t).2 z =
          N (states (stdStart m) h t).1 (states (stdStart m) h t).2 z := N_congr (fun w _ => (hocc w).1)
      unfold phi at hp; rw [hN] at hp
      unfold single at hz hzF
      revert hp hz hzF; cases (states (stdStart m) (Fu m (Uh G)) t).1 z <;> cases (states (stdStart m) h t).1 z <;>
        cases (states (stdStart m) (Fu m (Uh G)) t).2 z <;> cases (states (stdStart m) h t).2 z <;> simp <;> omega
    · have hzF : ¬ single (states (stdStart m) (Fu m (Uh G)) t).1 (states (stdStart m) (Fu m (Uh G)) t).2 z :=
        fun h1 => hz ((hocc z).1.1 h1)
      have ha := (hocc z).2
      unfold single at hz hzF; push_neg at hz hzF
      revert ha; rw [hz, hzF]; cases (states (stdStart m) (Fu m (Uh G)) t).2 z <;>
        cases (states (stdStart m) h t).2 z <;> simp

include hfix hret in
/-- **`F (U h) = h`.** -/
theorem Fu_Uh : Fu m (Uh G) = h := by
  have hu := Uh_good G hfix hret
  have hlen : (Fu m (Uh G)).length = h.length := by rw [Fu_length, Uh_length]
  have hdl := (fixed_props G.legal G.h0 hfix).1
  apply List.ext_getElem hlen
  intro t h1 h2
  symm
  apply event_determined (st := states (stdStart m) h t) (G.legal t h2)
  · rw [← Fu_Uh_states G hfix hret t (by omega)]; exact Fu_legal hu t h1
  · have := (HH_Uh_move G hfix hret t h2 (by rw [HH_length, Uh_length]; exact h2)).1
    rw [(Fu_get_xy t h1 (by rw [HH_length, Uh_length]; exact h2)).1]; exact this.symm
  · have := (HH_Uh_move G hfix hret t h2 (by rw [HH_length, Uh_length]; exact h2)).2
    rw [(Fu_get_xy t h1 (by rw [HH_length, Uh_length]; exact h2)).2]; exact this.symm
  · rw [← states_succ _ _ t h2, ← Fu_Uh_states G hfix hret t (by omega), ← states_succ _ _ t h1,
      Fu_Uh_states G hfix hret (t + 1) (by omega)]
  · intro hxy
    by_contra hns
    have : t ∈ doubleLoops (stdStart m) h := by
      simp only [doubleLoops, Finset.mem_filter, Finset.mem_range, getD_eq_get h t h2]; exact ⟨h2, hxy, hns⟩
    rw [hdl] at this; simp at this

end FU

end WilfInvolution
