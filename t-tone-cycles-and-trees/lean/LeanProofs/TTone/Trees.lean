import LeanProofs.TTone.Packing
import LeanProofs.TTone.Defs

/-!
# Three tones on a tree cost no more than on its largest star

`tree_eq_star`: a tree of maximum degree `D` (finite or infinite) has the same `3`-tone chromatic
number as the star `K_{1,D}`. This is the case `t = 3` of Conjecture 1 of P. Bennett and J. Nichols,
*Some progress on t-tone coloring*, arXiv:2510.13382.
-/

open Finset SimpleGraph

namespace TTone

variable {V : Type*} {G : SimpleGraph V}

/-! ### Building data on a tree outwards from a root -/

/-- In a tree a vertex has only one neighbour closer to the root. -/
lemma parent_unique (hG : G.IsTree) {r v w w' : V} (h : G.Adj w v) (h' : G.Adj w' v)
    (hd : G.dist r w + 1 = G.dist r v) (hd' : G.dist r w' + 1 = G.dist r v) : w = w' := by
  obtain ⟨p, hp⟩ := (hG.1.preconnected r w).exists_walk_length_eq_dist
  obtain ⟨p', hp'⟩ := (hG.1.preconnected r w').exists_walk_length_eq_dist
  have h1 : (p.concat h).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hp, hd])
  have h2 : (p'.concat h').IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hp', hd'])
  have h3 := congrArg Subtype.val ((hG.2.subsingleton_path r v).elim ⟨_, h1⟩ ⟨_, h2⟩)
  have h4 := congrArg Walk.penultimate h3
  simpa using h4

lemma exists_parent (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    ∃ w, G.Adj w v ∧ G.dist r w + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := (hG.1.preconnected v r).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ h p =>
    refine ⟨w, h.symm, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 := dist_le p
    have h2 := hG.1.dist_triangle (u := v) (v := w) (w := r)
    rw [dist_eq_one_iff_adj.2 h] at h2
    rw [dist_comm (u := r) (v := w), dist_comm (u := r) (v := v)]
    omega

/-- If data at a vertex can be extended across every edge, a tree carries compatible data. -/
lemma exists_data (hG : G.IsTree) (r : V) {σ : Type*} (L : V → σ → Prop) (R : V → V → σ → σ → Prop)
    (h0 : ∃ s, L r s) (step : ∀ w v, G.Adj w v → ∀ s, L w s → ∃ s', L v s' ∧ R w v s s') :
    ∃ F : V → σ, (∀ v, L v (F v)) ∧
      ∀ w v, G.Adj w v → R w v (F w) (F v) ∨ R v w (F v) (F w) := by
  classical
  obtain ⟨s₀, hs₀⟩ := h0
  choose! nxt hn using step
  choose! par hpar using fun v (hv : v ≠ r) ↦ exists_parent hG (r := r) hv
  let Fn : ℕ → V → σ := fun n ↦ Nat.rec (fun _ ↦ s₀) (fun _ f v ↦ nxt (par v) v (f (par v))) n
  have hL : ∀ n v, G.dist r v = n → L v (Fn n v) := by
    intro n
    induction n with
    | zero => intro v hv; rwa [← (hG.1.dist_eq_zero_iff.1 hv)]
    | succ n ih =>
      intro v hv
      have hvr : v ≠ r := by rintro rfl; simp at hv
      obtain ⟨h1, h2⟩ := hpar v hvr
      exact (hn _ _ h1 _ (ih _ (by omega))).1
  have hedge : ∀ w v, G.Adj w v → G.dist r w + 1 = G.dist r v →
      R w v (Fn (G.dist r w) w) (Fn (G.dist r v) v) := by
    intro w v h hd
    have hvr : v ≠ r := by rintro rfl; simp at hd
    obtain ⟨h1, h2⟩ := hpar v hvr
    have e := parent_unique hG h h1 hd h2
    rw [← hd]
    change R w v _ (nxt (par v) v (Fn (G.dist r w) (par v)))
    rw [← e]
    exact (hn _ _ h _ (hL _ w rfl)).2
  refine ⟨fun v ↦ Fn (G.dist r v) v, fun v ↦ hL _ v rfl, fun w v h ↦ ?_⟩
  have hne := hG.dist_ne_of_adj r h
  have h1 := hG.1.dist_triangle (u := r) (v := w) (w := v)
  have h2 := hG.1.dist_triangle (u := r) (v := v) (w := w)
  rw [dist_eq_one_iff_adj.2 h] at h1
  rw [dist_eq_one_iff_adj.2 h.symm] at h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (hedge w v h (by omega))
  · exact Or.inr (hedge v w h.symm (by omega))

/-! ### The colouring -/

/-- The data at a vertex: its colour set, a maximum packing around it, and the triple given to
each neighbour. -/
structure Data (C : Type*) where
  A : Finset C
  P : Finset (Finset C)
  g : V → Finset C

variable {C : Type*} [DecidableEq C]

/-- The data at `v` is a frame, and the neighbours of `v` get different triples of its packing. -/
def Local (G : SimpleGraph V) (D : ℕ) (v : V) (s : Data (V := V) C) : Prop :=
  Frame s.A s.P ∧ D ≤ s.P.card ∧ (∀ u, G.Adj v u → s.g u ∈ s.P) ∧
    ∀ u u', G.Adj v u → G.Adj v u' → s.g u = s.g u' → u = u'

/-- Compatibility across an edge. -/
def Compat (w v : V) (s s' : Data (V := V) C) : Prop :=
  s'.A = s.g v ∧ s'.g w = s.A ∧ Disjoint s.P s'.P

omit [DecidableEq C] in
/-- At most `D` neighbours can be given different triples out of `D`, one of them prescribed. -/
lemma exists_assign {D : ℕ} (hD : ∀ v, (G.neighborSet v).encard ≤ D) (v : V)
    {P : Finset (Finset C)} (hP : D ≤ P.card) :
    ∃ g : V → Finset C, (∀ u, G.Adj v u → g u ∈ P) ∧
      ∀ u u', G.Adj v u → G.Adj v u' → g u = g u' → u = u' := by
  classical
  have hfin : (G.neighborSet v).Finite :=
    Set.finite_of_encard_le_coe (hD v)
  have hle : hfin.toFinset.card ≤ P.card := by
    have := hD v
    rw [hfin.encard_eq_coe_toFinset_card] at this
    exact (by exact_mod_cast this : hfin.toFinset.card ≤ D).trans hP
  obtain ⟨Q, hQ, hcard⟩ := exists_subset_card_eq hle
  let e := equivOfCardEq hcard.symm
  refine ⟨fun u ↦ if h : u ∈ hfin.toFinset then (e ⟨u, h⟩ : Finset C) else ∅, fun u hu ↦ ?_,
    fun u u' hu hu' h ↦ ?_⟩
  · have hu : u ∈ hfin.toFinset := by simpa using hu
    simp only [hu, dite_true]; exact hQ (e _).2
  · have hu : u ∈ hfin.toFinset := by simpa using hu
    have hu' : u' ∈ hfin.toFinset := by simpa using hu'
    simp only [hu, hu', dite_true] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))

lemma local_step [Fintype C] {D : ℕ} (hD : ∀ v, (G.neighborSet v).encard ≤ D) (w v : V)
    (h : G.Adj w v) (s : Data (V := V) C) (hs : Local G D w s) :
    ∃ s', Local G D v s' ∧ Compat w v s s' := by
  obtain ⟨hF, hDP, hg, -⟩ := hs
  obtain ⟨σ, h1, h2, h3⟩ := hF.exists_perm_disjoint (hg v h)
  set P' := s.P.map (mapEmbedding σ.toEmbedding).toEmbedding with hP'
  have hB : s.A ∈ P' := mem_map.2 ⟨s.g v, hg v h, h1⟩
  obtain ⟨g, hg1, hg2⟩ := exists_assign hD v (P := P') (by rwa [hP', card_map])
  refine ⟨⟨s.g v, P', fun u ↦ Equiv.swap (g w) s.A (g u)⟩, ⟨?_, ?_, fun u hu ↦ ?_,
    fun u u' hu hu' e ↦ hg2 u u' hu hu' ((Equiv.swap (g w) s.A).injective e)⟩,
    rfl, Equiv.swap_apply_left _ _, ?_⟩
  · have := hF.map σ; rwa [h2] at this
  · rwa [hP', card_map]
  · change Equiv.swap (g w) s.A (g u) ∈ P'
    rw [Equiv.swap_apply_def]; split_ifs
    · exact hB
    · exact hg1 w h.symm
    · exact hg1 u hu
  · rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨T', hT'', rfl⟩ := mem_map.1 hT'
    exact h3 T' hT'' hT

/-- Compatible data give a `3`-tone colouring. -/
lemma tone_of_data {D : ℕ} (F : V → Data (V := V) C) (hL : ∀ v, Local G D v (F v))
    (hR : ∀ w v, G.Adj w v → Compat w v (F w) (F v) ∨ Compat v w (F v) (F w)) :
    IsTToneColoring G 3 fun v ↦ (F v).A := by
  have nb : ∀ w v, G.Adj w v → (F v).A = (F w).g v ∧ Disjoint (F w).P (F v).P := by
    intro w v h
    rcases hR w v h with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
    · exact ⟨h1, h3⟩
    · exact ⟨h2.symm, h3.symm⟩
  have mem : ∀ w v, G.Adj w v → (F v).A ∈ (F w).P := fun w v h ↦ by
    rw [(nb w v h).1]; exact (hL w).2.2.1 v h
  refine ⟨fun v ↦ (hL v).1.card, fun u v huv ↦ ?_⟩
  refine lt_of_lt_of_le (b := ((((F u).A ∩ (F v).A).card + 1 : ℕ) : ℕ∞))
    (by exact_mod_cast Nat.lt_succ_self _) (le_iInf fun p ↦ ?_)
  have hle : ((F u).A ∩ (F v).A).card ≤ 3 :=
    (card_le_card inter_subset_left).trans (hL u).1.card.le
  have : ((F u).A ∩ (F v).A).card + 1 ≤ p.length := by
    match p, huv with
    | .nil, huv => exact absurd rfl huv
    | .cons h .nil, _ =>
      have := ((hL u).1.packing.1 _ (mem u v h)).2
      rw [disjoint_iff_inter_eq_empty.1 this.symm]; simp
    | .cons (v := w) h (.cons h' .nil), huv =>
      have hne : (F u).A ≠ (F v).A := by
        rw [(nb w u h.symm).1, (nb w v h').1]
        exact fun e ↦ huv ((hL w).2.2.2 u v h.symm h' e)
      have := (hL w).1.packing.2 _ (mem w u h.symm) _ (mem w v h') hne
      simp only [Walk.length_cons, Walk.length_nil]; omega
    | .cons (v := a) h (.cons (v := b) h' (.cons h'' .nil)), _ =>
      have hne : (F u).A ≠ (F v).A := fun e ↦
        Finset.disjoint_left.1 (nb a b h').2 (mem a u h.symm) (e ▸ mem b v h'')
      have h1 : ((F u).A ∩ (F v).A).card ≠ 3 := by
        intro h3
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := (F u).A) (s₂ := (F v).A))
          (by rw [h3, (hL u).1.card])
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := (F u).A) (s₂ := (F v).A))
          (by rw [h3, (hL v).1.card])
        exact hne (e1.symm.trans e2)
      simp only [Walk.length_cons, Walk.length_nil]; omega
    | .cons _ (.cons _ (.cons _ (.cons _ _))), _ => simp only [Walk.length_cons]; omega
  exact_mod_cast this

/-! ### The star -/

/-- The star with `D` leaves. -/
abbrev starD (D : ℕ) : SimpleGraph (Unit ⊕ Fin D) := completeBipartiteGraph Unit (Fin D)

/-- A `3`-tone colouring of the star gives a colour set and a packing of `D` triples off it. -/
lemma star_packing {D k : ℕ} (h : IsTToneColorable (starD D) 3 k) :
    ∃ (A : Finset (Fin k)) (P : Finset (Finset (Fin k))), A.card = 3 ∧ IsPacking A P ∧
      P.card = D := by
  obtain ⟨f, h1, h2⟩ := h
  have hadj : ∀ i, (starD D).Adj (Sum.inl ()) (Sum.inr i) := by simp
  have h3 : ∀ i j, i ≠ j → (f (Sum.inr i) ∩ f (Sum.inr j)).card ≤ 1 := by
    intro i j hij
    have h4 : (starD D).edist (Sum.inr i) (Sum.inr j) ≤ 2 := by
      have := Walk.edist_le (Walk.cons (hadj i).symm (Walk.cons (hadj j) Walk.nil))
      simpa using this
    have h5 := lt_of_lt_of_le (h2 (fun e ↦ hij (Sum.inr_injective e))) h4
    have : (f (Sum.inr i) ∩ f (Sum.inr j)).card < 2 := by exact_mod_cast h5
    omega
  have hinj : Function.Injective fun i ↦ f (Sum.inr i) := by
    intro i j e
    by_contra hij
    have := h3 i j hij
    simp only at e
    rw [e, inter_self, h1] at this
    omega
  refine ⟨f (Sum.inl ()), univ.map ⟨_, hinj⟩, h1 _, ⟨?_, ?_⟩, by simp⟩
  · intro T hT
    obtain ⟨i, -, rfl⟩ := mem_map.1 hT
    refine ⟨h1 _, ?_⟩
    have h5 := h2 (hadj i).symm.ne
    rw [edist_eq_one_iff_adj.2 (hadj i).symm] at h5
    have : (f (Sum.inr i) ∩ f (Sum.inl ())).card = 0 := by
      have : (f (Sum.inr i) ∩ f (Sum.inl ())).card < 1 := by exact_mod_cast h5
      omega
    exact disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 this)
  · intro T hT T' hT' hne
    obtain ⟨i, -, rfl⟩ := mem_map.1 hT
    obtain ⟨j, -, rfl⟩ := mem_map.1 hT'
    exact h3 i j fun e ↦ hne (by rw [e])

/-- Enlarge a packing to a maximum one. -/
lemma exists_frame [Fintype C] {A : Finset C} {P : Finset (Finset C)} (hA : A.card = 3)
    (hP : IsPacking A P) : ∃ P', Frame A P' ∧ P.card ≤ P'.card := by
  classical
  obtain ⟨P', h1, h2⟩ := exists_max_image (univ.filter fun Q ↦ IsPacking A Q) card
    ⟨P, mem_filter.2 ⟨mem_univ _, hP⟩⟩
  exact ⟨P', ⟨hA, (mem_filter.1 h1).2, fun Q hQ ↦ h2 Q (mem_filter.2 ⟨mem_univ _, hQ⟩)⟩,
    h2 P (mem_filter.2 ⟨mem_univ _, hP⟩)⟩

/-- A tree with all degrees at most `D` is `3`-tone colourable with the colours of the star. -/
theorem tree_colorable (hG : G.IsTree) {D k : ℕ} (hD : ∀ v, (G.neighborSet v).encard ≤ D)
    (h : IsTToneColorable (starD D) 3 k) : IsTToneColorable G 3 k := by
  obtain ⟨A, P, hA, hP, hcard⟩ := star_packing h
  obtain ⟨P', hF, hle⟩ := exists_frame hA hP
  obtain ⟨r⟩ := hG.1.nonempty
  obtain ⟨g, hg1, hg2⟩ := exists_assign hD r (P := P') (by omega)
  obtain ⟨F, h1, h2⟩ := exists_data hG r (Local G D) Compat
    ⟨⟨A, P', g⟩, hF, hcard ▸ hle, hg1, hg2⟩ (local_step hD)
  exact ⟨_, tone_of_data F h1 h2⟩

/-- **The case `t = 3` of the Bennett-Nichols conjecture.** A tree of maximum degree `D`, finite or
infinite, has the same `3`-tone chromatic number as the star with `D` leaves. -/
theorem tree_eq_star (hG : G.IsTree) {D : ℕ} (hD : ∀ v, (G.neighborSet v).encard ≤ D)
    (hmax : ∃ v, (G.neighborSet v).encard = D) :
    tToneChromaticNumber G 3 = tToneChromaticNumber (starD D) 3 := by
  classical
  obtain ⟨c, hc⟩ := hmax
  have hfin : (G.neighborSet c).Finite := Set.finite_of_encard_le_coe hc.le
  have hcard : hfin.toFinset.card = D := by
    rw [hfin.encard_eq_coe_toFinset_card] at hc; exact_mod_cast hc
  let e := hfin.toFinset.equivFinOfCardEq hcard
  have hadj : ∀ i, G.Adj c (e.symm i) := fun i ↦
    hfin.mem_toFinset.1 (e.symm i).2
  let φ : starD D →g G :=
    { toFun := Sum.elim (fun _ ↦ c) fun i ↦ e.symm i
      map_rel' := by
        rintro (a | a) (b | b) hab
        · simp at hab
        · exact hadj b
        · exact (hadj a).symm
        · simp at hab }
  have hφ : Function.Injective φ := by
    rintro (a | a) (b | b) hab
    · rfl
    · exact absurd hab (hadj b).ne
    · exact absurd hab (hadj a).ne'
    · exact congrArg _ (e.symm.injective (Subtype.ext hab))
  unfold tToneChromaticNumber
  congr 1
  ext k
  exact ⟨fun h ↦ h.of_hom φ hφ, tree_colorable hG hD⟩

end TTone

#print axioms TTone.tree_eq_star
