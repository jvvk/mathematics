import LeanProofs.CubeTiling.Order5
import LeanProofs.CubeTiling.Finish

/-!
# The axes of a legal tree satisfy the abstract conditions
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset SimpleGraph
open scoped Classical

variable {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq ι] {p : V → Option V} {o : V}
  {opp : V → V}

/-- No axis is copied three times in a row. -/
def NoThree (p : V → Option V) (opp : V → V) : Prop := ∀ v3 v2 v1 v0, Le p v2 v3 → Le p v1 v2 →
  Le p v0 v1 → v2 ≠ v3 → v1 ≠ v2 → v0 ≠ v1 →
  ¬ (p v2 = some (opp v3) ∧ p v1 = some (opp v2) ∧ p v0 = some (opp v1))

namespace Rolling
variable (R : Rolling opp (gr p) ι)

/-- The variable of the edge into `v`. -/
def axo (v : V) : Option ι := if h : ∃ i, R.Ax v i then some h.choose else none

variable (H : RT p o) (hopp : IsPairing opp) (hL : Legal opp (gr p)) (h0 : R.pos o = 0)
include H hL

theorem axo_some {v : V} {i : ι} : R.axo v = some i ↔ R.Ax v i := by
  unfold axo
  split_ifs with h
  · constructor
    · intro e; rw [← Option.some.inj e]; exact h.choose_spec
    · intro e; rw [R.ax_unique H hL h.choose_spec e]
  · exact ⟨fun e => (by cases e), fun e => absurd ⟨i, e⟩ h⟩

theorem axo_none {v : V} : R.axo v = none ↔ v = o := by
  unfold axo
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact ⟨fun e => (by cases e), fun e => absurd e (R.ax_ne H hi)⟩
  · exact ⟨fun _ => by_contra fun e => h (R.exists_ax H hL e), fun _ => rfl⟩

theorem axo_root : R.axo o = none := (R.axo_none H hL).2 rfl

include hopp in
theorem axo_copy {v : V} (h : Le p (opp v) v) :
    ∃ z, p z = some (opp v) ∧ Le p z v ∧ z ≠ v ∧ R.axo z = R.axo v := by
  obtain ⟨z, h1, h2, h3, h4⟩ := R.st_copy H hL hopp h
  refine ⟨z, h1, h2, h3, ?_⟩
  have : ∀ i, R.Ax z i ↔ R.Ax v i := fun i => by rw [Ax, Ax, h4]
  have hv : v ≠ o := by rintro rfl; exact hopp.ne _ (le_of_none H.root h)
  obtain ⟨i, hi⟩ := R.exists_ax H hL hv
  rw [(R.axo_some H hL).2 hi, (R.axo_some H hL).2 ((this i).2 hi)]

include hopp in
theorem axo_seeds {v w : V} (h : R.axo v = R.axo w) (h1 : ¬ Le p (opp v) v) (h2 : ¬ Le p (opp w) w) :
    v = w ∨ v = opp w := by
  rcases e : R.axo w with _ | i
  · rw [e] at h
    left; rw [(R.axo_none H hL).1 h, (R.axo_none H hL).1 e]
  · rw [e] at h
    exact R.seeds_eq H hopp hL ((R.axo_some H hL).1 h) ((R.axo_some H hL).1 e) h1 h2

include hopp in
theorem axo_heads (h3 : NoThree p opp) (i : Option ι) : #(univ.filter fun z => R.axo z = i) ≤ 6 := by
  let L : Finset V := univ.filter fun z => R.axo z = i ∧ ¬ Le p (opp z) z
  let g : V → V := fun z => opp ((p z).getD z)
  have hL2 : #L ≤ 2 := by
    rcases L.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h]; simp
    · refine (Finset.card_le_card (t := {z, opp z}) fun w hw => ?_).trans Finset.card_le_two
      simp only [L, mem_filter, mem_univ, true_and] at hz hw
      rcases R.axo_seeds H hopp hL (hw.1.trans hz.1.symm) hw.2 hz.2 with e | e <;> simp [e]
  have hg : ∀ {z v : V}, p z = some (opp v) → g z = v := fun {z v} h => by
    simp only [g, h, Option.getD_some, hopp.invol]
  have hsub : (univ.filter fun z => R.axo z = i) ⊆ L ∪ (L.image g ∪ (L.image g).image g) := by
    intro v hv
    have hv' := (mem_filter.1 hv).2
    by_cases c3 : Le p (opp v) v
    · obtain ⟨z2, a1, a2, a3, a4⟩ := R.axo_copy H hopp hL c3
      refine mem_union_right _ ?_
      by_cases c2 : Le p (opp z2) z2
      · obtain ⟨z1, b1, b2, b3, b4⟩ := R.axo_copy H hopp hL c2
        refine mem_union_right _ ?_
        have c1 : ¬ Le p (opp z1) z1 := fun c1 => by
          obtain ⟨z0, d1, d2, d3, -⟩ := R.axo_copy H hopp hL c1
          exact h3 v z2 z1 z0 a2 b2 d2 a3 b3 d3 ⟨a1, b1, d1⟩
        exact mem_image.2 ⟨z2, mem_image.2 ⟨z1, mem_filter.2 ⟨mem_univ _, b4.trans (a4.trans hv'), c1⟩,
          hg b1⟩, hg a1⟩
      · exact mem_union_left _ (mem_image.2 ⟨z2, mem_filter.2 ⟨mem_univ _, a4.trans hv', c2⟩, hg a1⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hv', c3⟩)
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 : #(L.image g) ≤ #L := Finset.card_image_le
  have h4 : #((L.image g).image g) ≤ #(L.image g) := Finset.card_image_le
  omega

include hopp h0 in
theorem axes {W : Type} [Fintype W] (h3 : NoThree p opp) {e : W → V} (he : Function.Injective e) :
    Axes p o opp R.axo e fun w => cvec R (e w) where
  tree := H
  inj := he
  mem A w := by
    constructor
    · intro h z hz
      by_contra hcon
      rcases hi : R.axo z with _ | i
      · rw [hi] at hcon; have := h none hcon; simp [cvec] at this
      · rw [hi] at hcon
        exact (R.pos_ne_zero_iff H hopp hL h0).2 ⟨z, (R.axo_some H hL).1 hi, hz⟩ (h _ hcon)
    · intro h i hi
      rcases i with _ | i
      · exact absurd (R.axo_root H hL ▸ h o (H.root_le _)) hi
      · by_contra hcon
        obtain ⟨z, hz, hle⟩ := (R.pos_ne_zero_iff H hopp hL h0).1 hcon
        exact hi ((R.axo_some H hL).2 hz ▸ h z hle)
  sub A w w' := by
    constructor
    · intro h z hz
      by_contra hcon
      rcases hi : R.axo z with _ | i
      · have := (R.axo_none H hL).1 hi; subst this
        exact hz ⟨fun _ => H.root_le _, fun _ => H.root_le _⟩
      · rw [hi] at hcon
        have hAx := (R.axo_some H hL).1 hi
        have h1 := h _ hcon
        simp only [Pi.sub_apply, cvec, sub_eq_zero] at h1
        by_cases g : Le p z (e w)
        · exact R.pos_ne H hopp hL hAx g (fun g' => hz ⟨fun _ => g', fun _ => g⟩) h1
        · exact R.pos_ne H hopp hL hAx (by_contra fun g' => hz ⟨fun h => absurd h g,
            fun h => absurd h g'⟩) g h1.symm
    · intro h i hi
      rcases i with _ | i
      · simp [cvec]
      · by_contra hcon
        simp only [Pi.sub_apply, cvec, sub_eq_zero] at hcon
        obtain ⟨z, hz, hs⟩ := R.exists_sep H h0 hcon
        exact hi ((R.axo_some H hL).2 hz ▸ h z (by tauto))
  ne i w w' h := by
    rcases i with _ | i
    · simp [cvec] at h
    · obtain ⟨z, hz, hs⟩ := R.exists_sep H h0 h
      exact ⟨z, (R.axo_some H hL).2 hz, by tauto⟩
  heads i := by convert R.axo_heads H hopp hL h3 i
  copy v hv := by
    obtain ⟨z, -, h1, h2, h3⟩ := R.axo_copy H hopp hL hv
    exact ⟨z, h1, h2, h3⟩
  seeds v w h h1 h2 := R.axo_seeds H hopp hL h h1 h2

/-- The sign of an edge. -/
def sgn (R : Rolling opp (gr p) ι) (v : V) : ℤ := match R.axo v with
  | none => 1
  | some i => R.st v i

theorem st_val {v : V} {i : ι} (h : R.Ax v i) : R.st v i = 1 ∨ R.st v i = -1 := by
  obtain ⟨j, s, hs, e⟩ := R.st_single H hL (R.ax_ne H h)
  have : i = j := by
    by_contra hne; rw [Ax, e, Pi.single_eq_of_ne hne] at h; exact h rfl
  subst this
  rw [e, Pi.single_eq_same]; exact hs

include hopp h0 in
theorem signs {W : Type} {e : W → V} :
    Signs p opp R.axo e (fun w => cvec R (e w)) R.sgn where
  one z := by
    unfold sgn
    rcases hi : R.axo z with _ | i
    · exact Or.inl rfl
    · exact R.st_val H hL ((R.axo_some H hL).1 hi)
  coef z w hz hall := by
    rcases hi : R.axo z with _ | i
    · simp [sgn, hi, cvec]
    · have hAx := (R.axo_some H hL).1 hi
      simp only [sgn, hi, cvec]
      rw [R.pos_sum H h0, Finset.sum_apply]
      refine Finset.sum_eq_single z (fun y hy hne => ?_) fun h => absurd (by simp [hz]) h
      by_contra hy'
      have hyi : R.axo y = R.axo z := by rw [hi]; exact (R.axo_some H hL).2 hy'
      have hyw : Le p y (e w) := (mem_filter.1 hy).2
      have c1 := hall y hyi
      have c2 := hall z rfl
      have e1 : y = opp z := (R.axo_seeds H hopp hL hyi c1 c2).resolve_left hne
      rcases hyw.total hz with g | g
      · rw [e1] at g; exact c2 g
      · refine c1 ?_; rw [e1, hopp.invol]; rwa [e1] at g
  opp z h h1 h2 := by
    have hz : z ≠ o := by
      rintro rfl
      rw [R.axo_root H hL, R.axo_none H hL] at h; exact hopp.ne _ h
    have hz' : opp z ≠ o := by
      intro e; rw [e, R.axo_root H hL] at h; exact hz ((R.axo_none H hL).1 h.symm)
    unfold sgn
    rw [h]
    rcases hi : R.axo z with _ | i
    · exact absurd ((R.axo_none H hL).1 hi) hz
    · simp only
      rw [R.st_seed H hopp hz h1, R.st_seed H hopp hz' h2, (R.frame o).neg]; rfl

include hopp h0 in
/-- Below a seed the coordinate of its axis keeps the sign of the seed. -/
theorem sign_const {a : V} {i : ι} (ha : R.Ax a i) (hs : ¬ Le p (opp a) a) (w : V) (h : Le p a w) :
    0 < R.pos w i * R.st a i := by
  have hst := R.st_val H hL ha
  induction h with
  | refl =>
    obtain ⟨u, hu⟩ := H.exists_parent (R.ax_ne H ha)
    have h1 : R.pos u i = 0 := by
      by_contra hne
      obtain ⟨y, hy, hle⟩ := (R.pos_ne_zero_iff H hopp hL h0).1 hne
      obtain ⟨t, g1, g2, -⟩ := H.deepest (fun y => R.Ax y i ∧ ¬ Le p (opp y) y) u (by
        clear hne
        revert hy hle
        induction y using H.acyc.transGen.induction with
        | _ y ih =>
          intro hy hle
          by_cases hc : Le p (opp y) y
          · obtain ⟨z, -, k1, k2, k3⟩ := R.st_copy H hL hopp hc
            exact ih z ((Relation.reflTransGen_iff_eq_or_transGen.1 k1).resolve_left (Ne.symm k2))
              (by rw [Ax, k3]; exact hy) (k1.trans hle)
          · exact ⟨y, hle, hy, hc⟩)
      rcases R.seeds_eq H hopp hL g2.1 ha g2.2 hs with e | e
      · exact H.not_le_parent hu (e ▸ g1)
      · exact hs (e ▸ (g1.trans (Le.parent hu)))
    rw [R.pos_step H hu, Pi.add_apply, h1, zero_add]
    rcases hst with h | h <;> rw [h] <;> norm_num
  | @tail u v h1 h2 ih =>
    have h3 : R.pos v i ≠ 0 := (R.pos_ne_zero_iff H hopp hL h0).2 ⟨a, ha, Le.trans h1 (Le.parent h2)⟩
    have h4 : R.pos v i = R.pos u i + R.st v i := by rw [R.pos_step H h2]; rfl
    have h5 : R.st v i = 0 ∨ R.st v i = 1 ∨ R.st v i = -1 := by
      by_cases g : R.st v i = 0
      · exact Or.inl g
      · exact Or.inr (R.st_val H hL g)
    rcases hst with g | g <;> rw [g] at ih ⊢ <;> rcases h5 with k | k | k <;> rw [k] at h4 <;> omega

include hopp h0 in
theorem cancel {a v u : V} (ha : a ≠ o) (hs : ¬ Le p (opp a) a) (hv : Le p a v)
    (h : cvec R v (R.axo a) + cvec R u (R.axo a) = 0) : Le p (opp a) u := by
  rcases hi : R.axo a with _ | i
  · exact absurd ((R.axo_none H hL).1 hi) ha
  have hAx := (R.axo_some H hL).1 hi
  rw [hi] at h
  simp only [cvec] at h
  have h1 := R.sign_const H hopp hL h0 hAx hs v hv
  have h2 : R.pos u i ≠ 0 := fun e => by
    rw [e, add_zero] at h; rw [h] at h1; simp at h1
  obtain ⟨y, hy, hle⟩ := (R.pos_ne_zero_iff H hopp hL h0).1 h2
  obtain ⟨t, g1, g2⟩ : ∃ t, Le p t u ∧ R.Ax t i ∧ ¬ Le p (opp t) t := by
    clear h h1 h2
    revert hy hle
    induction y using H.acyc.transGen.induction with
    | _ y ih =>
      intro hy hle
      by_cases hc : Le p (opp y) y
      · obtain ⟨z, -, k1, k2, k3⟩ := R.st_copy H hL hopp hc
        exact ih z ((Relation.reflTransGen_iff_eq_or_transGen.1 k1).resolve_left (Ne.symm k2))
          (by rw [Ax, k3]; exact hy) (k1.trans hle)
      · exact ⟨y, hle, hy, hc⟩
  rcases R.seeds_eq H hopp hL g2.1 hAx g2.2 hs with e | e
  · have h3 := R.sign_const H hopp hL h0 hAx hs u (e ▸ g1)
    have : R.pos u i = - R.pos v i := by linarith
    rw [this] at h3; nlinarith
  · exact e ▸ g1

include h0 in
theorem cvec_le {i : Option ι} (hh : ∀ i, #(univ.filter fun z => R.axo z = i) ≤ 6) (w : V) :
    |cvec R w i| ≤ 6 := by
  rcases i with _ | i
  · simp [cvec]
  simp only [cvec]
  rw [R.pos_sum H h0, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ z ∈ univ.filter (fun z => Le p z w), (if R.axo z = some i then (1 : ℤ) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases g : R.Ax z i
        · rw [if_pos ((R.axo_some H hL).2 g)]
          rcases R.st_val H hL g with e | e <;> rw [e] <;> norm_num
        · have : R.st z i = 0 := by_contra g
          rw [this]; split_ifs <;> simp
    _ ≤ ∑ z, (if R.axo z = some i then (1 : ℤ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by split_ifs <;> simp
    _ ≤ 6 := by rw [Finset.sum_boole]; exact_mod_cast hh (some i)

include hopp h0 in
theorem cvec_inj : Function.Injective (cvec R) := by
  intro v w h
  have key : ∀ v w, cvec R v = cvec R w → Le p v w := by
    intro v w h
    by_contra hcon
    have hv : v ≠ o := fun e => hcon (e ▸ H.root_le _)
    obtain ⟨i, hi⟩ := R.exists_ax H hL hv
    exact R.pos_ne H hopp hL hi (Le.refl v) hcon (congrFun h (some i))
  exact H.antisymm (key v w h) (key w v h.symm)

end Rolling
end CubeTiling
