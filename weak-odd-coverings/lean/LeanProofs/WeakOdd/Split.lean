import LeanProofs.WeakOdd.Component

/-! # The split graph and the end cases of one component -/

set_option linter.unusedSectionVars false

namespace WeakOdd
open scoped Classical
open Finset

variable {V A : Type*} [Fintype V] [Fintype A] (s t : A → V)

/-- The split graph: halves joined by an arc. -/
def G : SimpleGraph (V × Bool) where
  Adj x y := x ≠ y ∧ ∃ a, Inc s t x a ∧ Inc s t y a
  symm := ⟨fun _ _ ⟨h, a, h1, h2⟩ ↦ ⟨h.symm, a, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The split graph with the edges at `x` removed. -/
def Del (x : V × Bool) : SimpleGraph (V × Bool) where
  Adj a b := (G s t).Adj a b ∧ a ≠ x ∧ b ≠ x
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.1 rfl⟩

/-- Removing `x` leaves the rest of its component connected. -/
def Noncut (x : V × Bool) : Prop :=
  ∀ q h, q ≠ x → h ≠ x → (G s t).Reachable x q → (G s t).Reachable x h → (Del s t x).Reachable q h

/-- The component of `x` can be labelled so that every half meets its demand. -/
def OK (d : V × Bool → ZMod 2) (x : V × Bool) (c : V → Bool) : Prop :=
  ∃ φ, Nonzero φ ∧ ∀ h, (G s t).Reachable x h → (∃ a, Inc s t h a) → sumAt s t φ c h = d h

variable {s t}

lemma G_sign {x y : V × Bool} {a : A} (hxy : x ≠ y) (hx : Inc s t x a) (hy : Inc s t y a) :
    y.2 = !x.2 := by
  have := mt (hx.eq hy) hxy
  revert this; cases x.2 <;> cases y.2 <;> simp

lemma exists_parent {W : Type*} {H : SimpleGraph W} {q h : W} (hr : H.Reachable q h)
    (hne : h ≠ q) : ∃ o, H.Adj o h ∧ H.Reachable q o ∧ H.dist q o < H.dist q h := by
  obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | cons ha p' =>
    refine ⟨_, ha.symm, p'.reachable.symm, ?_⟩
    have := H.dist_le p'
    rw [H.dist_comm (u := q), H.dist_comm (u := q), ← hp, SimpleGraph.Walk.length_cons]; omega

/-- A half farthest from `x` is not a cut vertex. -/
lemma exists_noncut {x y : V × Bool} (hxy : (G s t).Adj x y) :
    ∃ z, z ≠ x ∧ (G s t).Reachable x z ∧ Noncut s t z := by
  obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.filter ((G s t).Reachable x)) ((G s t).dist x)
    ⟨y, by simpa using hxy.reachable⟩
  have hzr : (G s t).Reachable x z := by simpa using hz
  have key : ∀ n h, (G s t).dist x h = n → h ≠ z → (G s t).Reachable x h →
      x ≠ z → (Del s t z).Reachable x h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h hn hhz hr hxz
      by_cases hx : h = x
      · subst hx; exact .refl _
      · obtain ⟨o, ho, hor, hlt⟩ := exists_parent hr hx
        have hm := hmax h (by simpa using hr)
        have hoz : o ≠ z := by rintro rfl; omega
        exact (ih _ (hn ▸ hlt) o rfl hoz hor hxz).trans
          (SimpleGraph.Adj.reachable (G := Del s t z) ⟨ho, hoz, hhz⟩)
  have hzx : z ≠ x := by
    rintro rfl
    have h1 := hmax y (by simpa using hxy.reachable)
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at h1; omega
  exact ⟨z, hzx, hzr, fun q h hq hh rq rh ↦
    (key _ q rfl hq (hzr.trans rq) hzx.symm).symm.trans
      (key _ h rfl hh (hzr.trans rh) hzx.symm)⟩

/-- `toggle` for a whole component. -/
lemma toggle_comp (d : V × Bool → ZMod 2) {x q : V × Bool} {f : A} (hx : Inc s t x f)
    (hq : Inc s t q f) (hxq : x ≠ q) (hn : Noncut s t x)
    (c₀ c₁ : V → Bool) (hc : ∀ h, (G s t).Reachable x h → h ≠ x → c₀ h.1 = c₁ h.1)
    (ψ₀ ψ₁ : A → Bool → ZMod 2) (h0 : Nonzero ψ₀) (h1 : Nonzero ψ₁)
    (hs0 : sumAt s t ψ₀ c₀ x = d x) (hs1 : sumAt s t ψ₁ c₁ x = d x)
    (hoff : ∀ a, a ≠ f → ψ₁ a = ψ₀ a) (hf : ψ₁ f (c₀ q.1) = ψ₀ f (c₀ q.1) + 1) :
    OK s t d x c₀ ∨ OK s t d x c₁ := by
  have hqr : (G s t).Reachable x q := SimpleGraph.Adj.reachable ⟨hxq, f, hx, hq⟩
  have par : ∀ h, (G s t).Reachable x h → h ≠ x → h ≠ q → ∃ a, Inc s t h a ∧ ¬ Inc s t x a ∧
      ∃ o, Inc s t o a ∧ (Del s t x).dist q o < (Del s t x).dist q h := by
    intro h hr hhx hhq
    obtain ⟨o, ⟨⟨hoh, a, ho, hh⟩, hox, -⟩, -, hlt⟩ := exists_parent (hn q h hxq.symm hhx hqr hr) hhq
    refine ⟨a, hh, fun hxa ↦ ?_, o, ho, hlt⟩
    have e1 := G_sign hoh ho hh
    have e2 := G_sign hox ho hxa
    exact hhx (hh.eq hxa (e1.trans e2.symm))
  let N := univ.filter fun h ↦ (G s t).Reachable x h ∧ h ≠ x ∧ h ≠ q
  let π : V × Bool → A := fun h ↦
    if H : (G s t).Reachable x h ∧ h ≠ x ∧ h ≠ q then (par h H.1 H.2.1 H.2.2).choose else f
  have key := toggle d hx hq hxq N (by simp [N]) (by simp [N]) ((Del s t x).dist q) π
    (fun h hh ↦ by
      have H : (G s t).Reachable x h ∧ h ≠ x ∧ h ≠ q := by simpa [N] using hh
      simp only [π, dite_eq_left H]; exact (par h H.1 H.2.1 H.2.2).choose_spec)
    c₀ c₁ (by
      rintro h (hh | rfl)
      · have H : (G s t).Reachable x h ∧ h ≠ x ∧ h ≠ q := by simpa [N] using hh
        exact hc h H.1 H.2.1
      · exact hc _ hqr hxq.symm) ψ₀ ψ₁ h0 h1 hs0 hs1 hoff hf
  have fin : ∀ h, (G s t).Reachable x h → h = x ∨ h = q ∨ h ∈ N := by
    intro h hr; simp only [N, mem_filter, mem_univ, true_and]; tauto
  exact key.imp (fun ⟨φ, a, b⟩ ↦ ⟨φ, a, fun h hr _ ↦ b h (fin h hr)⟩)
    (fun ⟨φ, a, b⟩ ↦ ⟨φ, a, fun h hr _ ↦ b h (fin h hr)⟩)

lemma sumAt_single {φ : A → Bool → ZMod 2} {c : V → Bool} {h : V × Bool} {f : A}
    (hf : Inc s t h f) (h0 : ∀ a, a ≠ f → φ a (c h.1) = 0) :
    sumAt s t φ c h = φ f (c h.1) := by
  unfold sumAt
  rw [Fintype.sum_eq_single f fun a ha ↦ by simp [h0 a ha]]; simp [hf]

lemma sumAt_pair {φ : A → Bool → ZMod 2} {c : V → Bool} {h : V × Bool} {f g : A} (hfg : f ≠ g)
    (hf : Inc s t h f) (hg : Inc s t h g) (h0 : ∀ a, a ≠ f → a ≠ g → φ a (c h.1) = 0) :
    sumAt s t φ c h = φ f (c h.1) + φ g (c h.1) := by
  unfold sumAt
  rw [Fintype.sum_eq_add f g hfg fun a ha ↦ by simp [h0 a ha.1 ha.2]]; simp [hf, hg]

/-- An odd noncut half whose colour differs from that of a neighbour settles its component. -/
lemma ok_of_ne {d : V × Bool → ZMod 2} {x q : V × Bool} {f : A} (hx : Inc s t x f)
    (hq : Inc s t q f) (hn : Noncut s t x) (hd : d x = 1) {c : V → Bool}
    (hc : c x.1 ≠ c q.1) : OK s t d x c := by
  have hxq : x ≠ q := fun e ↦ hc (by rw [e])
  let ψ : ZMod 2 → A → Bool → ZMod 2 := fun u a b ↦
    if a = f then (if b = c x.1 then 1 else u) else if b = c x.1 then 0 else 1
  have hψ : ∀ u, Nonzero (ψ u) := fun u a ↦ by
    by_cases ha : a = f
    · exact ⟨c x.1, by simp [ψ, ha]⟩
    · exact ⟨!c x.1, by simp [ψ, ha]⟩
  have hs : ∀ u, sumAt s t (ψ u) c x = d x := fun u ↦ by
    rw [sumAt_single hx (by intro a ha; simp [ψ, ha]), hd]; simp [ψ]
  rcases toggle_comp d hx hq hxq hn c c (fun _ _ _ ↦ rfl) (ψ 0) (ψ 1) (hψ 0) (hψ 1) (hs 0) (hs 1)
    (by intro a ha; simp [ψ, ha]) (by simp [ψ, hc.symm]) with h | h <;> exact h

/-- An even noncut half whose vertex is private settles its component after recolouring. -/
lemma ok_of_even {d : V × Bool → ZMod 2} {x q : V × Bool} {f : A} (hx : Inc s t x f)
    (hq : Inc s t q f) (hxq : x.1 ≠ q.1) (hn : Noncut s t x) (hd : d x = 0)
    (hp : ∀ h, (G s t).Reachable x h → h ≠ x → h.1 ≠ x.1) (c : V → Bool) :
    ∃ b, OK s t d x (Function.update c x.1 b) := by
  have hxq' : x ≠ q := fun e ↦ hxq (by rw [e])
  by_cases hg : ∃ g, g ≠ f ∧ Inc s t x g
  · obtain ⟨g, hgf, hg⟩ := hg
    let ψ : ZMod 2 → A → Bool → ZMod 2 := fun u a b ↦
      if a = f then (if b = c q.1 then u else 1) else if a = g then 1 else
        if b = c q.1 then 1 else 0
    have hψ : ∀ u, Nonzero (ψ u) := fun u a ↦ by
      by_cases ha : a = f
      · exact ⟨!c q.1, by simp [ψ, ha]⟩
      · exact ⟨c q.1, by simp [ψ, ha]⟩
    have hs : ∀ u, sumAt s t (ψ u) (Function.update c x.1 (!c q.1)) x = d x := fun u ↦ by
      rw [sumAt_pair hgf.symm hx hg (by intro a ha hb; simp [ψ, ha, hb]), hd]
      simp [ψ, hgf]; decide
    refine ⟨!c q.1, ?_⟩
    rcases toggle_comp d hx hq hxq' hn _ _ (fun _ _ _ ↦ rfl) (ψ 0) (ψ 1) (hψ 0) (hψ 1) (hs 0) (hs 1)
      (by intro a ha; simp [ψ, ha]) (by simp [ψ, Function.update_of_ne hxq.symm]) with h | h <;>
      exact h
  · push Not at hg
    let ψ : ZMod 2 → A → Bool → ZMod 2 := fun u a b ↦
      if a = f then (if b = c q.1 then u else u + 1) else 1
    have hψ : ∀ u, Nonzero (ψ u) := fun u a ↦ by
      by_cases ha : a = f
      · rcases zmod2 u with rfl | rfl
        · exact ⟨!c q.1, by simp [ψ, ha]⟩
        · exact ⟨c q.1, by simp [ψ, ha]⟩
      · exact ⟨true, by simp [ψ, ha]⟩
    have hs : ∀ u b, ψ u f b = 0 → sumAt s t (ψ u) (Function.update c x.1 b) x = d x := by
      intro u b hb
      unfold sumAt
      rw [Fintype.sum_eq_single f fun a ha ↦ by simp [hg a ha], hd]
      simpa [hx] using hb
    rcases toggle_comp d hx hq hxq' hn (Function.update c x.1 (c q.1))
      (Function.update c x.1 (!c q.1))
      (fun h hr hh ↦ by rw [Function.update_of_ne (hp h hr hh), Function.update_of_ne (hp h hr hh)])
      (ψ 0) (ψ 1) (hψ 0) (hψ 1) (hs 0 _ (by simp [ψ])) (hs 1 _ (by simp [ψ]; decide))
      (by intro a ha; simp [ψ, ha]) (by simp [ψ, Function.update_of_ne hxq.symm]) with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

/-- A component with exactly two halves, both odd. -/
lemma ok_two {d : V × Bool → ZMod 2} {x q : V × Bool} {f : A} (hx : Inc s t x f)
    (hq : Inc s t q f) (hn : Noncut s t x) (hdx : d x = 1) (hdq : d q = 1)
    (h2 : ∀ h, (G s t).Reachable x h → h = x ∨ h = q) (c : V → Bool) : OK s t d x c := by
  by_cases hc : c x.1 = c q.1
  · refine ⟨fun a b ↦ if a = f then 1 else if b = c x.1 then 0 else 1, fun a ↦ ?_, ?_⟩
    · exact ⟨!c x.1, by simp⟩
    · intro h hr _
      rcases h2 h hr with rfl | rfl
      · rw [sumAt_single hx (by intro a ha; simp [ha]), hdx]; simp
      · rw [sumAt_single hq (by intro a ha; simp [ha, hc]), hdq]; simp
  · exact ok_of_ne hx hq hn hdx hc

end WeakOdd
