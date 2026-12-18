import LeanProofs.WilfInvolution.Rotation

/-!
# Wilf's identity, Section 5: sides of the single sites of a fixed history

For a legal history that starts and ends with no single sites, the darts of single vertices form a finite type with
the two involutions of `Rotation.lean`. A fixed point of the involution has an even number of marks on every
component, so by `Darts.cover_split` the double cover splits over every component. Choosing one dart of each
component as its root, `δ` is the sheet of the cover containing a vertex: it is `false` at the root and flips exactly
across marked edges. The side of a single site is its colour (red `false`, blue `true`) plus `δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

/-- The standing hypotheses on a history: legal, no single sites at the start or the end, sites bounded by `m`. -/
structure Good (start : State) (h : List Event) (m : ℕ) : Prop where
  legal : Legal start h
  h0 : ∀ z, ¬ single start.1 start.2 z
  hL : ∀ z, ¬ single (states start h h.length).1 (states start h h.length).2 z
  fin : ∀ z, m ≤ z → start.1 z = false ∧ start.2 z = false

variable {start : State} {h : List Event} {m : ℕ}

/-- The darts of single vertices, as a finite set. -/
noncomputable def dartSet (start : State) (h : List Event) (m : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  ((Finset.range (h.length + 1) ×ˢ Finset.range (m + h.length + 1)) ×ˢ Finset.univ).filter (Pd start h)

lemma mem_dartSet (G : Good start h m) (d : (ℕ × ℕ) × Bool) : d ∈ dartSet start h m ↔ Pd start h d := by
  unfold dartSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  refine ⟨fun h1 => h1.2, fun hd => ⟨⟨by have := hd.1; omega, ?_⟩, hd⟩⟩
  obtain ⟨ht, hs⟩ := hd
  by_contra hge
  have := occ_bound G.legal G.fin _ ht d.1.2 (by omega)
  unfold single at hs; rw [this.1, this.2] at hs; exact hs rfl

/-- Dart type. -/
abbrev Dt (start : State) (h : List Event) (m : ℕ) := {d // d ∈ dartSet start h m}

/-- The partner dart. -/
noncomputable def ιS (G : Good start h m) (d : Dt start h m) : Dt start h m :=
  ⟨ιH start h d.1, (mem_dartSet G _).2 (ιH_spec G.legal G.h0 G.hL d.1 ((mem_dartSet G _).1 d.2)).1⟩

lemma Pd_τH (d : (ℕ × ℕ) × Bool) : Pd start h (τH d) ↔ Pd start h d := Iff.rfl

/-- The other dart at the vertex. -/
noncomputable def τS (G : Good start h m) (d : Dt start h m) : Dt start h m :=
  ⟨τH d.1, (mem_dartSet G _).2 ((Pd_τH _).2 ((mem_dartSet G _).1 d.2))⟩

lemma ιS_invol (G : Good start h m) : Function.Involutive (ιS G) := fun d => by
  apply Subtype.ext; exact (ιH_spec G.legal G.h0 G.hL d.1 ((mem_dartSet G _).1 d.2)).2.1

lemma τS_invol (G : Good start h m) : Function.Involutive (τS G) := fun d => by
  apply Subtype.ext; simp [τS, τH]

lemma ιS_ne (G : Good start h m) (d : Dt start h m) : ιS G d ≠ d := fun he =>
  (ιH_spec G.legal G.h0 G.hL d.1 ((mem_dartSet G _).1 d.2)).2.2 (congrArg Subtype.val he)

lemma τS_ne (G : Good start h m) (d : Dt start h m) : τS G d ≠ d := fun he => by
  have := congrArg (fun e : Dt start h m => e.1.2) he; simp [τS, τH] at this

/-! ## Marks on darts -/

/-- Step `t` is a wall loop. -/
def lp (h : List Event) (t : ℕ) : Bool := decide ((h.getD t default).x = (h.getD t default).y)

/-- Wall loops: the edges `(t, 0) -- (t + 1, 0)` of a loop step, seen from either dart. -/
def wH (h : List Event) : (ℕ × ℕ) × Bool → Bool
  | ((t, x), false) => decide (x = 0) && lp h t
  | ((0, _), true) => false
  | ((t + 1, x), true) => decide (x = 0) && lp h t

/-- The forward dart of each marked edge. -/
def w'H (h : List Event) : (ℕ × ℕ) × Bool → Bool
  | ((t, x), false) => decide (x = 0) && lp h t
  | (_, true) => false

lemma fwdP_shape (st : State) (ev : Event) (t x : ℕ) :
    (∃ y, fwdP st ev t x = ((t + 1, y), true) ∧ (ev.x = ev.y → y = x)) ∨
      (∃ y, fwdP st ev t x = ((t, y), false) ∧ ev.x ≠ ev.y) := by
  unfold fwdP; split_ifs with h1 h2 h3 h4 h5 <;> simp_all

lemma bwdP_shape (st : State) (ev : Event) (t x : ℕ) :
    (∃ y, bwdP st ev t x = ((t, y), false) ∧ (ev.x = ev.y → y = x)) ∨
      (∃ y, bwdP st ev t x = ((t + 1, y), true) ∧ ev.x ≠ ev.y) := by
  unfold bwdP; split_ifs with h1 h2 h3 h4 h5 <;> simp_all

lemma wH_spec (d : (ℕ × ℕ) × Bool) (hd0 : d.1.1 = 0 → d.2 = false) :
    wH h (ιH start h d) = wH h d ∧ wH h d = (w'H h d || w'H h (ιH start h d)) ∧
      ¬ (w'H h d = true ∧ w'H h (ιH start h d) = true) := by
  obtain ⟨⟨t, x⟩, b⟩ := d
  cases b with
  | false =>
    simp only [ιH]
    rcases fwdP_shape (states start h t) (h.getD t default) t x with ⟨y, hy, hl⟩ | ⟨y, hy, hl⟩ <;> rw [hy]
    · by_cases hlp : (h.getD t default).x = (h.getD t default).y
      · rw [hl hlp]; simp [wH, w'H]
      · have : lp h t = false := by unfold lp; exact decide_eq_false hlp
        simp [wH, w'H, this]
    · have : lp h t = false := by unfold lp; exact decide_eq_false hl
      simp [wH, w'H, this]
  | true =>
    rcases t with _ | t
    · exact absurd (hd0 rfl) (by simp)
    simp only [ιH]
    rcases bwdP_shape (states start h t) (h.getD t default) t x with ⟨y, hy, hl⟩ | ⟨y, hy, hl⟩ <;> rw [hy]
    · by_cases hlp : (h.getD t default).x = (h.getD t default).y
      · rw [hl hlp]; simp [wH, w'H]
      · have : lp h t = false := by unfold lp; exact decide_eq_false hlp
        simp [wH, w'H, this]
    · have : lp h t = false := by unfold lp; exact decide_eq_false hl
      simp [wH, w'H, this]

lemma Pd_zero (G : Good start h m) {d : (ℕ × ℕ) × Bool} (hd : Pd start h d) : d.1.1 = 0 → d.2 = false := by
  intro h0; obtain ⟨-, hs⟩ := hd; rw [h0, states_zero] at hs; exact absurd hs (G.h0 _)

noncomputable def wS (d : Dt start h m) : Bool := wH h d.1
noncomputable def w'S (d : Dt start h m) : Bool := w'H h d.1

/-! ## Vertex classes and dart classes -/

/-- Single vertices. -/
def Pv (start : State) (h : List Event) (v : ℕ × ℕ) : Prop :=
  v.1 ≤ h.length ∧ single (states start h v.1).1 (states start h v.1).2 v.2

/-- The forward dart of a single vertex. -/
noncomputable def dOf (G : Good start h m) (v : ℕ × ℕ) (hv : Pv start h v) : Dt start h m :=
  ⟨(v, false), (mem_dartSet G _).2 hv⟩

lemma dOf_dart (G : Good start h m) {v : ℕ × ℕ} {b : Bool} (hv : Pd start h (v, b)) :
    Relation.EqvGen (Darts.D (ιS G) (τS G)) (dOf G v hv) ⟨(v, b), (mem_dartSet G _).2 hv⟩ := by
  cases b
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inr (Subtype.ext (by simp [τS, τH, dOf])))

lemma hedge_Pv (G : Good start h m) {a c : ℕ × ℕ} (he : HEdge start h a c) : Pv start h a ∧ Pv start h c := by
  obtain ⟨da, dc, ha, hc, -⟩ := hedge_dart G.legal he
  exact ⟨ha, hc⟩

theorem hedge_to_dart (G : Good start h m) {a c : ℕ × ℕ} (he : Relation.EqvGen (HEdge start h) a c) :
    a = c ∨ ∃ ha hc, Relation.EqvGen (Darts.D (ιS G) (τS G)) (dOf G a ha) (dOf G c hc) := by
  induction he with
  | rel a c he =>
    right
    obtain ⟨da, dc, ha, hc, hι⟩ := hedge_dart G.legal he
    refine ⟨ha, hc, Relation.EqvGen.trans _ _ _ (dOf_dart G ha) (Relation.EqvGen.trans _ _ _ ?_
      (Relation.EqvGen.symm _ _ (dOf_dart G hc)))⟩
    exact Relation.EqvGen.rel _ _ (Or.inl (Subtype.ext (by simp [ιS, hι])))
  | refl => exact Or.inl rfl
  | symm a c _ ih =>
    rcases ih with rfl | ⟨ha, hc, h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hc, ha, Relation.EqvGen.symm _ _ h1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨ha, hb, h1⟩
    · exact ih2
    rcases ih2 with rfl | ⟨hb', hc, h2⟩
    · exact Or.inr ⟨ha, hb, h1⟩
    · exact Or.inr ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2⟩

theorem dart_to_hedge (G : Good start h m) {d e : Dt start h m}
    (he : Relation.EqvGen (Darts.D (ιS G) (τS G)) d e) : Relation.EqvGen (HEdge start h) d.1.1 e.1.1 := by
  induction he with
  | rel d e he =>
    rcases he with rfl | rfl
    · rcases dart_hedge G.legal G.hL G.h0 ((mem_dartSet G _).1 d.2) with h1 | h1
      · exact Relation.EqvGen.rel _ _ h1
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1)
    · exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Vertex components = dart components.** -/
theorem class_iff (G : Good start h m) {a c : ℕ × ℕ} (ha : Pv start h a) (hc : Pv start h c) :
    Relation.EqvGen (HEdge start h) a c ↔ Relation.EqvGen (Darts.D (ιS G) (τS G)) (dOf G a ha) (dOf G c hc) := by
  constructor
  · intro he
    rcases hedge_to_dart G he with rfl | ⟨_, _, h1⟩
    · exact Relation.EqvGen.refl _
    · exact h1
  · exact dart_to_hedge G

/-! ## Marks of a component -/

lemma mem_cls_iff (G : Good start h m) (a x : Dt start h m) :
    x ∈ Darts.cls (ι := ιS G) (τ := τS G) a ↔ Relation.EqvGen (Darts.D (ιS G) (τS G)) a x := by
  simp [Darts.cls]

lemma mark_Pv (G : Good start h m) {t : ℕ} (ht : t ∈ marks start h) : Pv start h (t, 0) := by
  simp only [marks, Finset.mem_filter, Finset.mem_range] at ht
  exact ⟨by simp; omega, ht.2.2⟩

lemma w'S_true (G : Good start h m) {d : Dt start h m} (hd : w'S d = true) :
    ∃ t, ∃ ht : t ∈ marks start h, d = dOf G (t, 0) (mark_Pv G ht) := by
  obtain ⟨⟨⟨t, x⟩, b⟩, hmem⟩ := d
  have hP := (mem_dartSet G _).1 hmem
  cases b with
  | true => simp [w'S, w'H] at hd
  | false =>
    simp only [w'S, w'H, Bool.and_eq_true, decide_eq_true_eq, lp] at hd
    obtain ⟨rfl, hlp⟩ := hd
    obtain ⟨htL, hs⟩ := hP
    simp only at htL hs
    have ht : t < h.length := by
      rcases Nat.lt_or_ge t h.length with h1 | h1
      · exact h1
      · exact absurd (show t = h.length by omega ▸ hs) (G.hL 0)
    have hm : t ∈ marks start h := by
      simp only [marks, Finset.mem_filter, Finset.mem_range]; exact ⟨ht, hlp, hs⟩
    exact ⟨t, hm, rfl⟩

/-- **Marks of a vertex component = marked darts of its dart component.** -/
theorem marks_class_card (G : Good start h m) {t0 : ℕ} (ht0 : t0 ∈ marks start h) :
    ((marks start h).filter fun t => Relation.EqvGen (HEdge start h) (t0, 0) (t, 0)).card =
      ((Darts.cls (ι := ιS G) (τ := τS G) (dOf G (t0, 0) (mark_Pv G ht0))).filter fun d => w'S d = true).card := by
  refine Finset.card_bij (fun t ht => dOf G (t, 0) (mark_Pv G (Finset.mem_filter.1 ht).1)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨htm, hrel⟩ := Finset.mem_filter.1 ht
    rw [Finset.mem_filter, mem_cls_iff]
    refine ⟨(class_iff G _ _).1 hrel, ?_⟩
    simp only [marks, Finset.mem_filter, Finset.mem_range] at htm
    simp only [w'S, w'H, dOf, lp, decide_true, Bool.true_and, decide_eq_true_eq]; exact htm.2.1
  · intro a ha b hb hab
    have := congrArg (fun d : Dt start h m => d.1.1.1) hab; simpa [dOf] using this
  · intro d hd
    obtain ⟨hcls, hw⟩ := Finset.mem_filter.1 hd
    obtain ⟨t, htm, rfl⟩ := w'S_true G hw
    refine ⟨t, Finset.mem_filter.2 ⟨htm, ?_⟩, rfl⟩
    exact (class_iff G (mark_Pv G ht0) (mark_Pv G htm)).2 ((mem_cls_iff G _ _).1 hcls)

lemma cls_eq (G : Good start h m) {a b : Dt start h m} (hb : b ∈ Darts.cls (ι := ιS G) (τ := τS G) a) :
    Darts.cls (ι := ιS G) (τ := τS G) a = Darts.cls (ι := ιS G) (τ := τS G) b := by
  rw [mem_cls_iff] at hb
  ext x; rw [mem_cls_iff, mem_cls_iff]
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb) h1,
    fun h1 => Relation.EqvGen.trans _ _ _ hb h1⟩

/-- **Every component of a fixed history carries an even number of marks.** -/
theorem even_cls (G : Good start h m) (hfix : invol start h = h) (d : Dt start h m) :
    Even ((Darts.cls (ι := ιS G) (τ := τS G) d).filter fun x => w'S x = true).card := by
  by_cases hne : ((Darts.cls (ι := ιS G) (τ := τS G) d).filter fun x => w'S x = true).Nonempty
  · obtain ⟨d', hd'⟩ := hne
    obtain ⟨hcls, hw⟩ := Finset.mem_filter.1 hd'
    obtain ⟨t, htm, rfl⟩ := w'S_true G hw
    rw [cls_eq G hcls, ← marks_class_card G htm]
    have hodd := (fixed_props G.legal G.h0 hfix).2
    have : t ∉ oddMarks start h := by rw [hodd]; simp
    simp only [oddMarks, Finset.mem_filter, not_and] at this
    exact Nat.not_odd_iff_even.1 (this htm)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

lemma wS_ι (G : Good start h m) (d : Dt start h m) : wS (ιS G d) = wS d :=
  (wH_spec d.1 (Pd_zero G ((mem_dartSet G _).1 d.2))).1

lemma wS_split (G : Good start h m) (d : Dt start h m) : wS d = (w'S d || w'S (ιS G d)) :=
  (wH_spec d.1 (Pd_zero G ((mem_dartSet G _).1 d.2))).2.1

lemma wS_excl (G : Good start h m) (d : Dt start h m) : ¬ (w'S d = true ∧ w'S (ιS G d) = true) :=
  (wH_spec d.1 (Pd_zero G ((mem_dartSet G _).1 d.2))).2.2

/-- **The cover splits over every component of a fixed history.** -/
theorem split (G : Good start h m) (hfix : invol start h = h) (d : Dt start h m) :
    ¬ Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (d, false) (d, true) :=
  Darts.cover_split (ιS_invol G) (τS_invol G) wS (ιS_ne G) (τS_ne G) (wS_ι G) d (by
    rw [Darts.marksTo_per_eq (ιS_invol G) (τS_invol G) wS (ιS_ne G) (τS_ne G) w'S (wS_split G) (wS_excl G) d]
    exact even_cls G hfix d)

/-! ## The potential `δ` -/

variable (G : Good start h m)

/-- Single vertices as a finite set. -/
noncomputable def vertSet (start : State) (h : List Event) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (h.length + 1) ×ˢ Finset.range (m + h.length + 1)).filter (Pv start h)

/-- The vertex component of `v`. -/
noncomputable def classV (start : State) (h : List Event) (m : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (vertSet start h m).filter (Relation.EqvGen (HEdge start h) v)

/-- **The root of a component: its least vertex** (earliest time, then least site). It depends only on the
colourless picture. -/
noncomputable def rootV (start : State) (h : List Event) (m : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  if hne : (classV start h m v).Nonempty then ofLex (((classV start h m v).image toLex).min' (hne.image _)) else v

lemma mem_vertSet (G : Good start h m) (v : ℕ × ℕ) : v ∈ vertSet start h m ↔ Pv start h v := by
  unfold vertSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h1 => h1.2, fun hv => ⟨⟨by have := hv.1; omega, ?_⟩, hv⟩⟩
  obtain ⟨ht, hs⟩ := hv
  by_contra hge
  have := occ_bound G.legal G.fin _ ht v.2 (by omega)
  unfold single at hs; rw [this.1, this.2] at hs; exact hs rfl

lemma rootV_spec (G : Good start h m) {v : ℕ × ℕ} (hv : Pv start h v) :
    Pv start h (rootV start h m v) ∧ Relation.EqvGen (HEdge start h) v (rootV start h m v) := by
  have hmem : v ∈ classV start h m v := Finset.mem_filter.2 ⟨(mem_vertSet G v).2 hv, Relation.EqvGen.refl _⟩
  have hne : (classV start h m v).Nonempty := ⟨v, hmem⟩
  have hmin := Finset.min'_mem ((classV start h m v).image toLex) (hne.image _)
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hmin
  have : rootV start h m v = w := by
    unfold rootV; rw [dif_pos hne, ← hwe]; rfl
  rw [this]
  obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
  exact ⟨(mem_vertSet G w).1 hw1, hw2⟩

lemma rootV_eq (G : Good start h m) {v w : ℕ × ℕ} (hv : Pv start h v) (he : Relation.EqvGen (HEdge start h) v w) :
    rootV start h m v = rootV start h m w := by
  have : classV start h m v = classV start h m w := by
    ext x; simp only [classV, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h1 => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ he) h1,
      fun h1 => Relation.EqvGen.trans _ _ _ he h1⟩
  have hne : (classV start h m v).Nonempty :=
    ⟨v, Finset.mem_filter.2 ⟨(mem_vertSet G v).2 hv, Relation.EqvGen.refl _⟩⟩
  have hne' : (classV start h m w).Nonempty := this ▸ hne
  have key : ∀ (S T : Finset (ℕ × ℕ)) (hS : S.Nonempty) (hT : T.Nonempty), S = T →
      ofLex ((S.image toLex).min' (hS.image _)) = ofLex ((T.image toLex).min' (hT.image _)) := by
    intro S T hS hT hST; subst hST; rfl
  unfold rootV; rw [dif_pos hne, dif_pos hne']; exact key _ _ hne hne' this

/-- The root dart of the component of `d`: the forward dart of the least vertex. -/
noncomputable def rootD (d : Dt start h m) : Dt start h m :=
  dOf G (rootV start h m d.1.1) (rootV_spec G ((mem_dartSet G _).1 d.2)).1

lemma root_rel (d : Dt start h m) : Relation.EqvGen (Darts.D (ιS G) (τS G)) (rootD G d) d := by
  have hv : Pv start h d.1.1 := (mem_dartSet G _).1 d.2
  obtain ⟨hr, hrel⟩ := rootV_spec G hv
  have h1 := (class_iff G hr hv).1 (Relation.EqvGen.symm _ _ hrel)
  refine Relation.EqvGen.trans _ _ _ h1 ?_
  have h2 := dOf_dart G (v := d.1.1) (b := d.1.2) ((mem_dartSet G _).1 d.2)
  exact h2

lemma root_eq {d e : Dt start h m} (he : Relation.EqvGen (Darts.D (ιS G) (τS G)) d e) : rootD G d = rootD G e := by
  apply Subtype.ext
  simp only [rootD, dOf, rootV_eq G ((mem_dartSet G _).1 d.2) (dart_to_hedge G he)]

lemma cov_deck {p q : Dt start h m × Bool} (he : Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) p q) :
    Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (p.1, !p.2) (q.1, !q.2) := by
  induction he with
  | rel p q h1 =>
    apply Relation.EqvGen.rel
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, by rw [h2]; cases p.2 <;> cases wS p.1 <;> rfl⟩
    · right; exact ⟨h1, by rw [h2]⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma cov_lift {x y : Dt start h m} (he : Relation.EqvGen (Darts.D (ιS G) (τS G)) x y) :
    ∀ b, ∃ c, Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (x, b) (y, c) := by
  induction he with
  | rel x y h1 =>
    intro b
    rcases h1 with rfl | rfl
    · exact ⟨xor b (wS x), Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨b, Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  | refl => intro b; exact ⟨b, Relation.EqvGen.refl _⟩
  | symm x y _ ih =>
    intro b
    obtain ⟨c0, hc0⟩ := ih false
    by_cases hb : c0 = b
    · exact ⟨false, by rw [← hb]; exact Relation.EqvGen.symm _ _ hc0⟩
    · refine ⟨true, ?_⟩
      have := cov_deck G hc0
      have hb' : (!c0) = b := by cases c0 <;> cases b <;> simp_all
      simp only [Bool.not_false] at this; rw [hb'] at this
      exact Relation.EqvGen.symm _ _ this
  | trans x y z _ _ ih1 ih2 =>
    intro b
    obtain ⟨c1, h1⟩ := ih1 b
    obtain ⟨c2, h2⟩ := ih2 c1
    exact ⟨c2, Relation.EqvGen.trans _ _ _ h1 h2⟩

variable {G}

/-- Exactly one lift of a dart of the component is joined to the root's lower sheet. -/
lemma lift_unique (hfix : invol start h = h) (d : Dt start h m) :
    Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (d, true) ↔
      ¬ Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (d, false) := by
  obtain ⟨c, hc⟩ := cov_lift G (root_rel G d) false
  constructor
  · intro h1 h2
    apply split G hfix (rootD G d)
    have h3 := cov_deck G h2
    simp only [Bool.not_false] at h3
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h3)
  · intro h1
    cases c
    · exact absurd hc h1
    · exact hc

/-- The sheet of `d`: `false` on the root's side. -/
noncomputable def δD (G : Good start h m) (d : Dt start h m) : Bool :=
  decide (Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (d, true))

lemma δD_τ (d : Dt start h m) : δD G (τS G d) = δD G d := by
  have hr : rootD G (τS G d) = rootD G d :=
    (root_eq G (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm
  unfold δD; rw [hr]
  have e1 : Darts.Cov (ιS G) (τS G) wS (d, true) (τS G d, true) := Or.inr ⟨rfl, rfl⟩
  simp only [decide_eq_decide]
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ e1)),
    fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ e1)⟩

lemma δD_ι (hfix : invol start h = h) (d : Dt start h m) : δD G (ιS G d) = xor (δD G d) (wS d) := by
  have hr : rootD G (ιS G d) = rootD G d :=
    (root_eq G (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have e1 : ∀ b, Darts.Cov (ιS G) (τS G) wS (d, b) (ιS G d, xor b (wS d)) := fun b => Or.inl ⟨rfl, rfl⟩
  have key : ∀ b, Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (ιS G d, xor b (wS d)) ↔
      Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (d, b) := fun b =>
    ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (e1 b))),
      fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ (e1 b))⟩
  unfold δD; rw [hr]
  cases hw : wS d
  · have := key true; rw [hw] at this; simp only [Bool.xor_false] at this ⊢; simp [this]
  · have k := key false; rw [hw] at k; simp only [Bool.false_xor] at k
    have hu := lift_unique (G := G) hfix d
    simp only [Bool.xor_true]
    rw [decide_eq_decide.2 k]
    by_cases h1 : Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (rootD G d, false) (d, true)
    · rw [decide_eq_true h1, decide_eq_false (hu.1 h1)]; rfl
    · rw [decide_eq_false h1, decide_eq_true (not_not.1 (fun hc => h1 (hu.2 hc)))]; rfl

lemma δD_root (hfix : invol start h = h) (d : Dt start h m) : δD G (rootD G d) = false := by
  have hr : rootD G (rootD G d) = rootD G d := root_eq G (root_rel G d)
  unfold δD; rw [hr]; exact decide_eq_false (split G hfix _)

/-! ## `δ` on vertices and along the edges of one step -/

/-- `δ` of a vertex (junk `false` off single vertices). -/
noncomputable def δV (G : Good start h m) (v : ℕ × ℕ) : Bool :=
  if hv : Pv start h v then δD G (dOf G v hv) else false

lemma δD_dart {v : ℕ × ℕ} {b : Bool} (hv : Pd start h (v, b)) :
    δD G ⟨(v, b), (mem_dartSet G _).2 hv⟩ = δV G v := by
  unfold δV; rw [dif_pos (show Pv start h v from hv)]
  cases b
  · rfl
  · rw [← δD_τ]; congr 1

lemma stepEdge_ιH (hl : Legal start h) (t : ℕ) (ht : t < h.length) {u v : ℕ × ℕ}
    (he : StepEdge (states start h t) h[t] u v) :
    ιH start h ((t + u.1, u.2), decide (u.1 = 1)) = ((t + v.1, v.2), decide (v.1 = 1)) := by
  have hd := stepEdge_dart (t := t) he
  obtain ⟨hu, -⟩ := he.offsets
  have hg := getD_eq_get h t ht
  obtain ⟨u1, u2⟩ := u
  simp only at hu hd ⊢
  rcases hu with rfl | rfl
  · simp only [if_true] at hd
    show fwdP (states start h t) (h.getD t default) t u2 = _
    rw [hg, hd]
  · simp only [show (1 : ℕ) ≠ 0 by decide, if_false] at hd
    show bwdP (states start h t) (h.getD t default) t u2 = _
    rw [hg, hd]

lemma stepEdge_Pd (G : Good start h m) (t : ℕ) (ht : t < h.length) {u v : ℕ × ℕ} (he : StepEdge (states start h t) h[t] u v) :
    Pd start h ((t + u.1, u.2), decide (u.1 = 1)) ∧ Pd start h ((t + v.1, v.2), decide (v.1 = 1)) := by
  obtain ⟨su, sv⟩ := stepEdge_single (G.legal t ht) he
  obtain ⟨hu, hv⟩ := he.offsets
  have hat : ∀ i, i = 0 ∨ i = 1 → at01 (states start h t) h[t] i = states start h (t + i) := by
    intro i hi; rcases hi with rfl | rfl
    · simp [at01]
    · simp [at01, states_succ start h t ht]
  exact ⟨⟨by simp; omega, by rw [← hat _ hu]; exact su⟩, ⟨by simp; omega, by rw [← hat _ hv]; exact sv⟩⟩

/-- **`δ` flips exactly across the marked edges.** -/
theorem δV_edge (hfix : invol start h = h) (t : ℕ) (ht : t < h.length) {u v : ℕ × ℕ}
    (he : StepEdge (states start h t) h[t] u v) :
    δV G (t + v.1, v.2) = xor (δV G (t + u.1, u.2)) (decide (u.2 = 0) && lp h t) := by
  obtain ⟨pu, pv⟩ := stepEdge_Pd G t ht he
  have hι := stepEdge_ιH G.legal t ht he
  rw [← δD_dart pu, ← δD_dart pv]
  have : (⟨((t + v.1, v.2), decide (v.1 = 1)), (mem_dartSet G _).2 pv⟩ : Dt start h m) =
      ιS G ⟨((t + u.1, u.2), decide (u.1 = 1)), (mem_dartSet G _).2 pu⟩ := Subtype.ext (by simp [ιS, hι])
  rw [this, δD_ι hfix]
  congr 1
  obtain ⟨hu, -⟩ := he.offsets
  obtain ⟨u1, u2⟩ := u
  simp only at hu ⊢
  rcases hu with rfl | rfl <;> rfl

/-- `δ` vanishes at the root vertex of every component. -/
theorem δV_root (hfix : invol start h = h) (v : ℕ × ℕ) (hv : Pv start h v) :
    δV G (rootD G (dOf G v hv)).1.1 = false := by
  set r := rootD G (dOf G v hv)
  have hr : Pd start h r.1 := (mem_dartSet G _).1 r.2
  have := δD_dart (G := G) (v := r.1.1) (b := r.1.2) hr
  rw [← this]
  have : (⟨(r.1.1, r.1.2), (mem_dartSet G _).2 hr⟩ : Dt start h m) = r := rfl
  rw [this, δD_root hfix]

/-! ## Colours along the edges of one step -/

/-- Through edges keep the colour; arches join opposite colours. -/
theorem colour_step {st : State} {ev : Event} (hl : ev.legal st) {u v : ℕ × ℕ} (he : StepEdge st ev u v) :
    (u.1 ≠ v.1 → (at01 st ev v.1).2 v.2 = (at01 st ev u.1).2 u.2) ∧
      (u.1 = v.1 → (at01 st ev v.1).2 v.2 = !(at01 st ev u.1).2 u.2) := by
  obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
  · have hxy : ev.x = ev.y := by omega
    cases he with
    | vert z hz hne => simp [at01, next_loop' hxy]
    | e10 hne => exact absurd hxy hne
    | e21 hne => exact absurd hxy hne
    | e11 hne => exact absurd hxy hne
    | e20 hne => exact absurd hxy hne
  have hxy := adj_ne hadj
  have hn : Event.next st ev = if ev.blue then (st.1, moveR st.2 ev.x ev.y) else (moveR st.1 ev.x ev.y, st.2) := by
    simp [Event.next, hxy]
  cases hb : ev.blue <;> simp only [hb, mover, other, if_true, Bool.false_eq_true, if_false] at hmx hmy hn <;>
    cases he with
    | vert z hz hne =>
      rcases hne with h1 | ⟨h1, h2⟩
      · exact absurd h1 hxy
      · simp [at01, hn, moveR_apply_ne h1 h2]
    | e10 hne ho ho' =>
      simp only [other, hb, Bool.false_eq_true, if_false, if_true] at ho ho'
      simp [at01, hn, moveR_y, ho, ho', hmx]
    | e21 hne ho ho' =>
      simp only [other, hb, Bool.false_eq_true, if_false, if_true] at ho ho'
      simp [at01, hn, moveR_x hxy, ho, ho', hmy]
    | e11 hne ho ho' =>
      simp only [other, hb, Bool.false_eq_true, if_false, if_true] at ho ho'
      simp [at01, ho, ho', hmx, hmy]
    | e20 hne ho ho' =>
      simp only [other, hb, Bool.false_eq_true, if_false, if_true] at ho ho'
      simp [at01, hn, moveR_x hxy, moveR_y, ho, ho']

/-! ## A potential that flips exactly at marks forces even components -/

lemma lp_eq (h : List Event) (t : ℕ) (ht : t < h.length) : lp h t = decide (h[t].x = h[t].y) := by
  unfold lp; rw [getD_eq_get h t ht]

/-- **If some function flips exactly across the marked edges, no component has an odd number of marks.** -/
theorem oddMarks_of_potential (G : Good start h m) (g : ℕ × ℕ → Bool)
    (hg : ∀ t (ht : t < h.length) a c, StepEdge (states start h t) h[t] a c →
      g (t + c.1, c.2) = xor (g (t + a.1, a.2)) (decide (a.2 = 0) && lp h t)) :
    oddMarks start h = ∅ := by
  let f : Dt start h m → Bool := fun d => g d.1.1
  have hfι : ∀ d, f (ιS G d) = xor (f d) (wS d) := by
    rintro ⟨⟨⟨tt, x⟩, b⟩, hmem⟩
    have hP := (mem_dartSet G _).1 hmem
    obtain ⟨htL, hs⟩ := hP
    simp only at htL hs
    simp only [f, ιS]
    cases b with
    | false =>
      have ht : tt < h.length := by
        rcases Nat.lt_or_ge tt h.length with h1 | h1
        · exact h1
        · exact absurd (show tt = h.length by omega ▸ hs) (G.hL x)
      have hgd := getD_eq_get h tt ht
      simp only [ιH, wS, wH]
      rw [hgd]
      have hE := fwdP_edge (G.legal tt ht) tt x hs
      rcases fwdP_shape (states start h tt) h[tt] tt x with ⟨y, hy, hlx⟩ | ⟨y, hy, hlx⟩ <;>
        rw [hy] at hE ⊢ <;> simp only [off, if_true, Bool.false_eq_true, if_false] at hE
      · rcases hE with hE | hE
        · have := hg tt ht _ _ hE; simpa using this
        · have := hg tt ht _ _ hE; simp only [add_zero] at this
          rw [this, lp_eq h tt ht]
          by_cases hl : h[tt].x = h[tt].y
          · rw [hlx hl]; cases g (tt + 1, x) <;> simp [hl]
          · simp [hl]
      · rcases hE with hE | hE
        · have := hg tt ht _ _ hE; simpa using this
        · have := hg tt ht _ _ hE; simp only [add_zero] at this
          rw [this, lp_eq h tt ht]; simp [hlx]
    | true =>
      rcases tt with _ | t
      · rw [states_zero] at hs; exact absurd hs (G.h0 x)
      have ht : t < h.length := by omega
      have hgd := getD_eq_get h t ht
      rw [states_succ start h t ht] at hs
      simp only [ιH, wS, wH]
      rw [hgd]
      have hE := bwdP_edge (G.legal t ht) t x hs
      rcases bwdP_shape (states start h t) h[t] t x with ⟨y, hy, hlx⟩ | ⟨y, hy, hlx⟩ <;>
        rw [hy] at hE ⊢ <;> simp only [off, if_true, Bool.false_eq_true, if_false] at hE
      · rcases hE with hE | hE
        · have := hg t ht _ _ hE; simpa using this
        · have := hg t ht _ _ hE; simp only [add_zero] at this
          rw [this, lp_eq h t ht]
          by_cases hl : h[t].x = h[t].y
          · rw [hlx hl]; cases g (t, x) <;> simp [hl]
          · simp [hl]
      · rcases hE with hE | hE
        · have := hg t ht _ _ hE; rw [this, lp_eq h t ht]; try simp [hlx]
        · have := hg t ht _ _ hE; rw [this, lp_eq h t ht]; try simp [hlx]
  have hsplit : ∀ d : Dt start h m, ¬ Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) (d, false) (d, true) := by
    intro d hd
    have key : ∀ p q, Relation.EqvGen (Darts.Cov (ιS G) (τS G) wS) p q → xor p.2 (f p.1) = xor q.2 (f q.1) := by
      intro p q hpq
      induction hpq with
      | rel p q h1 =>
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hfι]; cases p.2 <;> cases f p.1 <;> cases wS p.1 <;> rfl
        · rw [h1, h2]; rfl
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have := key _ _ hd; simp at this
  have heven : ∀ d : Dt start h m, Even ((Darts.cls (ι := ιS G) (τ := τS G) d).filter fun x => w'S x = true).card := by
    intro d
    rw [← Darts.marksTo_per_eq (ιS_invol G) (τS_invol G) wS (ιS_ne G) (τS_ne G) w'S (wS_split G) (wS_excl G) d]
    by_contra hodd
    exact hsplit d (Darts.cover_join (ιS_invol G) (τS_invol G) wS d hodd)
  ext t
  simp only [oddMarks, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro htm
  rw [marks_class_card G htm]
  exact Nat.not_odd_iff_even.2 (heven _)

end WilfInvolution
