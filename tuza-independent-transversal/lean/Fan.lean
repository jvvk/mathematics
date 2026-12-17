import Core
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
def Star (G : Net V E C) (p : Paint E C) (x : V) (q : Paint E C) : Prop :=
  OK G q ∧ (∀ e, On q e ↔ On p e) ∧ ∀ e, ¬ Inc G x e → q e = p e

inductive Moves (G : Net V E C) (p : Paint E C) (x : V) : Paint E C → Prop
| refl : Moves G p x p
| step {q e y i j} : Moves G p x q → Inc G x e → Inc G y e → x ≠ y →
    q e = some j → p e = some j → Free G q x i → Free G p y i →
    Moves G p x (Function.update q e (some i))

theorem ends {x y z e : _} (hxe : Inc G x e) (hye : Inc G y e) (hxy : x ≠ y)
    (hz : Inc G z e) : z = x ∨ z = y := by
  rcases hxe with h1|h1 <;> rcases hye with h2|h2 <;> rcases hz with h3|h3 <;>
  first
  | exact Or.inl (h3.trans h1.symm)
  | exact Or.inr (h3.trans h2.symm)
  | exact absurd (h1.trans h2.symm) hxy

theorem upd_ok (sp : Sparse G) {q : Paint E C} (hq : OK G q) {x : V}
    (hag : ∀ f, ¬ Inc G x f → q f = p f) {e : E} {y : V} {i j : C}
    (hxe : Inc G x e) (hye : Inc G y e) (hxy : x ≠ y) (_hqe : q e = some j)
    (hf : Free G q x i) (hy : Free G p y i) :
    OK G (Function.update q e (some i)) := by
  have aux : ∀ g, g ≠ e → q g = some i → ¬ Meet G e g := by
    intro g hge hg hm
    obtain ⟨z, hz, hzg⟩ := hm
    rcases ends hxe hye hxy hz with h|h
    · rw [h] at hzg
      exact hf.2 ⟨g, hzg, hg⟩
    · rw [h] at hzg
      have hnx : ¬ Inc G x g := fun hx =>
        sp e x y hxe hye hxy g g hge hge hx hzg ⟨x, hx, hx⟩
      rw [hag g hnx] at hg
      exact hy.2 ⟨g, hzg, hg⟩
  have hu : ∀ g, g ≠ e → Function.update q e (some i) g = q g := fun g hg => by
    rw [Function.update_apply, ite_eq_right hg]
  have hue : Function.update q e (some i) e = some i := by simp
  constructor
  · intro f k hfk
    by_cases hfe : f = e
    · rw [hfe] at hfk ⊢
      rw [hue] at hfk
      have hk : i = k := Option.some.inj hfk
      subst hk
      intro z hz
      rcases ends hxe hye hxy hz with h|h
      · rw [h]; exact hf.1
      · rw [h]; exact hy.1
    · rw [hu f hfe] at hfk
      exact hq.elig f k hfk
  · intro f g k hf' hg hm
    by_cases hfe : f = e <;> by_cases hge : g = e
    · rw [hfe, hge]
    · exfalso
      rw [hfe] at hf' hm
      rw [hu g hge] at hg
      have hk : i = k := Option.some.inj (hue.symm.trans hf')
      subst hk
      exact aux g hge hg hm
    · exfalso
      rw [hge] at hg hm
      rw [hu f hfe] at hf'
      have hk : i = k := Option.some.inj (hue.symm.trans hg)
      subst hk
      obtain ⟨z, h1, h2⟩ := hm
      exact aux f hfe hf' ⟨z, h2, h1⟩
    · rw [hu f hfe] at hf'
      rw [hu g hge] at hg
      exact hq.inj f g k hf' hg hm

theorem upd_free {q : Paint E C} {x : V} {e : E} {i j : C} (hq : OK G q) (hp : OK G p)
    (hxe : Inc G x e) (hqe : q e = some j) (hf : Free G q x i) (hpe : p e = some j) :
    Free G (Function.update q e (some i)) x j := by
  refine ⟨hp.elig e j hpe x hxe, ?_⟩
  rintro ⟨f, hxf, hfv⟩
  by_cases hfe : f = e
  · rw [hfe, Function.update_apply, ite_eq_left rfl] at hfv
    have : i = j := Option.some.inj hfv
    exact hf.2 ⟨e, hxe, by rw [hqe, this]⟩
  · rw [Function.update_apply, ite_eq_right hfe] at hfv
    exact hfe (hq.inj f e j hfv hqe ⟨x, hxf, hxe⟩)

theorem moves_star (sp : Sparse G) (hp : OK G p) {x : V} {q : Paint E C}
    (h : Moves G p x q) : Star G p x q := by
  induction h with
  | refl => exact ⟨hp, fun _ => Iff.rfl, fun _ _ => rfl⟩
  | @step q e y i j hm hxe hye hxy hqe hpe hf hy ih =>
    obtain ⟨hq, hon, hag⟩ := ih
    refine ⟨upd_ok sp hq hag hxe hye hxy hqe hf hy, ?_, ?_⟩
    · intro f
      by_cases hfe : f = e
      · rw [hfe]; simp [On, hpe]
      · simp only [On]
        rw [Function.update_apply, ite_eq_right hfe]
        exact hon f
    · intro f hnf
      have hfe : f ≠ e := fun h => hnf (by rw [h]; exact hxe)
      rw [Function.update_apply, ite_eq_right hfe]
      exact hag f hnf

theorem altered (sp : Sparse G) (hp : OK G p) {x : V} {q : Paint E C}
    (h : Moves G p x q) :
    ∀ e j, p e = some j → q e ≠ p e → ∃ r, Moves G p x r ∧ Free G r x j := by
  induction h with
  | refl => intro e j _ h; exact absurd rfl h
  | @step q e0 y i j0 hm hxe hye hxy hqe hpe0 hf hy ih =>
    intro e j hpe hne
    by_cases hee : e = e0
    · rw [hee] at hpe
      have hj : j = j0 := Option.some.inj (hpe.symm.trans hpe0)
      subst hj
      have hs := moves_star sp hp hm
      exact ⟨_, Moves.step hm hxe hye hxy hqe hpe0 hf hy,
        upd_free hs.1 hp hxe hqe hf hpe0⟩
    · rw [Function.update_apply, ite_eq_right hee] at hne
      exact ih e j hpe hne

theorem fan (sp : Sparse G) (hp : OK G p) {x i} (h : R G p x i) :
    ∃ q, Star G p x q ∧ Free G q x i := by
  have key : ∃ q, Moves G p x q ∧ Free G q x i := by
    induction h with
    | root hf => exact ⟨p, Moves.refl, hf⟩
    | @step i j e y hxe hye hxy hpe hR hfy ih =>
      obtain ⟨q, hm, hf⟩ := ih
      by_cases hqe : q e = p e
      · rw [hpe] at hqe
        exact ⟨_, Moves.step hm hxe hye hxy hqe hpe hf hfy,
          upd_free (moves_star sp hp hm).1 hp hxe hqe hf hpe⟩
      · obtain ⟨r, hr, hfr⟩ := altered sp hp hm e j hpe hqe
        exact ⟨r, hr, hfr⟩
  obtain ⟨q, hm, hf⟩ := key
  exact ⟨q, moves_star sp hp hm, hf⟩

end TC
