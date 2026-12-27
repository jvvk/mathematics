import Mathlib

/-!
# Gluing edge alpha-critical graphs

`G₁` with a deleted edge `xy`, `G₂` (on `Option W`) with its vertex `none` split in two halves that are identified with
`x` and `y`. Independence numbers add, criticality is preserved and forced overlaps add. Follows PROOF.md, section 2.
-/

open Finset

namespace AlphaOverlap

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- `S` is independent in `G`. -/
def Ind (G : SimpleGraph V) (S : Finset V) : Prop := ∀ p ∈ S, ∀ q ∈ S, ¬ G.Adj p q

/-- `U` contains both ends of the edge `xy` and induces no other edge. -/
def OnlyEdge (G : SimpleGraph V) (U : Finset V) (x y : V) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ∀ p ∈ U, ∀ q ∈ U, G.Adj p q → (p = x ∧ q = y) ∨ (p = y ∧ q = x)

/-- Independence number at most `a`, every edge critical, and maximum independent sets pairwise share `k` vertices. -/
structure Good (G : SimpleGraph V) (a k : ℕ) : Prop where
  le : ∀ S, Ind G S → #S ≤ a
  crit : ∀ x y, G.Adj x y → ∃ U, #U = a + 1 ∧ OnlyEdge G U x y
  overlap : ∀ S T, Ind G S → Ind G T → #S = a → #T = a → k ≤ #(S ∩ T)

omit [Fintype V] in
/-- Removing one end of the only induced edge leaves an independent set avoiding all neighbours but the other end. -/
lemma OnlyEdge.erase {G : SimpleGraph V} {U : Finset V} {x y : V} (h : OnlyEdge G U x y) :
    Ind G (U.erase x) := by
  intro p hp q hq hpq
  rw [mem_erase] at hp hq
  rcases h.2.2 p hp.2 q hq.2 hpq with h | h
  · exact hp.1 h.1
  · exact hq.1 h.2

omit [Fintype V] [DecidableEq V] in
lemma OnlyEdge.symm {G : SimpleGraph V} {U : Finset V} {x y : V} (h : OnlyEdge G U x y) :
    OnlyEdge G U y x := ⟨h.2.1, h.1, fun p hp q hq e => (h.2.2 p hp q hq e).symm⟩

/-- The glued graph. The half of `none` marked by `P` is identified with `x`, the other half with `y`. -/
def glue (G₁ : SimpleGraph V) (x y : V) (G₂ : SimpleGraph (Option W)) (P : W → Prop) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl p, .inl q => G₁.Adj p q ∧ ¬ (p = x ∧ q = y) ∧ ¬ (p = y ∧ q = x)
    | .inr p, .inr q => G₂.Adj (some p) (some q)
    | .inl p, .inr q => G₂.Adj none (some q) ∧ ((P q ∧ p = x) ∨ (¬ P q ∧ p = y))
    | .inr q, .inl p => G₂.Adj none (some q) ∧ ((P q ∧ p = x) ∨ (¬ P q ∧ p = y))
  symm := ⟨by
    rintro (p | p) (q | q) h
    · exact ⟨h.1.symm, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := G₂) h⟩
  loopless := ⟨by
    rintro (p | p) h
    · exact G₁.loopless.irrefl _ h.1
    · exact G₂.loopless.irrefl _ h⟩

section
variable {G₁ : SimpleGraph V} {x y : V} {G₂ : SimpleGraph (Option W)} {P : W → Prop}

/-- First projection. -/
def pr1 (x y : V) (S : Finset (V ⊕ W)) : Finset V :=
  if x ∈ S.toLeft ∧ y ∈ S.toLeft then S.toLeft.erase x else S.toLeft

/-- Second projection. -/
def pr2 (x y : V) (S : Finset (V ⊕ W)) : Finset (Option W) :=
  if x ∈ S.toLeft ∧ y ∈ S.toLeft then insertNone S.toRight else S.toRight.map Function.Embedding.some

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma card_pr (S : Finset (V ⊕ W)) : #(pr1 x y S) + #(pr2 x y S) = #S := by
  have h := S.card_toLeft_add_card_toRight
  unfold pr1 pr2
  split_ifs with c
  · have := card_pos.2 ⟨x, c.1⟩
    rw [card_erase_of_mem c.1, card_insertNone]; omega
  · rw [card_map]; exact h

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma ind_pr1 {S : Finset (V ⊕ W)} (h : Ind (glue G₁ x y G₂ P) S) : Ind G₁ (pr1 x y S) := by
  intro p hp q hq e
  have key : ∀ p q, p ∈ S.toLeft → q ∈ S.toLeft → G₁.Adj p q → (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
    intro p q hp hq e
    by_contra c
    push Not at c
    exact h _ (mem_toLeft.1 hp) _ (mem_toLeft.1 hq) ⟨e, fun t => c.1 t.1 t.2, fun t => c.2 t.1 t.2⟩
  unfold pr1 at hp hq
  split_ifs at hp hq with c
  · rw [mem_erase] at hp hq
    rcases key p q hp.2 hq.2 e with t | t
    · exact hp.1 t.1
    · exact hq.1 t.2
  · rcases key p q hp hq e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c ⟨hp, hq⟩
    · exact c ⟨hq, hp⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma ind_pr2 {S : Finset (V ⊕ W)} (h : Ind (glue G₁ x y G₂ P) S) : Ind G₂ (pr2 x y S) := by
  have rr : ∀ p q, p ∈ S.toRight → q ∈ S.toRight → ¬ G₂.Adj (some p) (some q) := fun p q hp hq e =>
    h _ (mem_toRight.1 hp) _ (mem_toRight.1 hq) e
  unfold pr2
  split_ifs with c
  · have nr : ∀ q ∈ S.toRight, ¬ G₂.Adj none (some q) := by
      intro q hq e
      by_cases t : P q
      · exact h _ (mem_toLeft.1 c.1) _ (mem_toRight.1 hq) ⟨e, .inl ⟨t, rfl⟩⟩
      · exact h _ (mem_toLeft.1 c.2) _ (mem_toRight.1 hq) ⟨e, .inr ⟨t, rfl⟩⟩
    rintro (_ | p) hp (_ | q) hq e
    · exact G₂.loopless.irrefl _ e
    · exact nr q (some_mem_insertNone.1 hq) e
    · exact nr p (some_mem_insertNone.1 hp) e.symm
    · exact rr p q (some_mem_insertNone.1 hp) (some_mem_insertNone.1 hq) e
  · intro p hp q hq e
    obtain ⟨p, hp', rfl⟩ := mem_map.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_map.1 hq
    exact rr p q hp' hq' e

omit [Fintype V] [Fintype W] in
/-- The overlaps of the two projections fit side by side in the overlap of the sets; `x` pays for `none`. -/
lemma card_inter_pr (S T : Finset (V ⊕ W)) :
    #(pr1 x y S ∩ pr1 x y T) + #(pr2 x y S ∩ pr2 x y T) ≤ #(S ∩ T) := by
  have h := (S ∩ T).card_toLeft_add_card_toRight
  have hL : (S ∩ T).toLeft = S.toLeft ∩ T.toLeft := by ext; simp
  have hR : (S ∩ T).toRight = S.toRight ∩ T.toRight := by ext; simp
  rw [hL, hR] at h
  have sub1 : ∀ S : Finset (V ⊕ W), pr1 x y S ⊆ S.toLeft := by
    intro S; unfold pr1; split_ifs
    · exact erase_subset _ _
    · exact Subset.refl _
  have mem2 : ∀ (S : Finset (V ⊕ W)) (w : W), some w ∈ pr2 x y S → w ∈ S.toRight := by
    intro S w hw; unfold pr2 at hw; split_ifs at hw
    · exact some_mem_insertNone.1 hw
    · simpa using hw
  by_cases c : (x ∈ S.toLeft ∧ y ∈ S.toLeft) ∧ (x ∈ T.toLeft ∧ y ∈ T.toLeft)
  · have h1 : pr1 x y S ∩ pr1 x y T ⊆ (S.toLeft ∩ T.toLeft).erase x := by
      intro p hp
      simp only [pr1, c.1, c.2, and_self, ite_true, mem_inter, mem_erase] at hp ⊢
      exact ⟨hp.1.1, hp.1.2, hp.2.2⟩
    have h2 : pr2 x y S ∩ pr2 x y T ⊆ insertNone (S.toRight ∩ T.toRight) := by
      rintro (_ | w) hw
      · simp
      · rw [mem_inter] at hw
        exact some_mem_insertNone.2 (mem_inter.2 ⟨mem2 S w hw.1, mem2 T w hw.2⟩)
    have hx : x ∈ S.toLeft ∩ T.toLeft := mem_inter.2 ⟨c.1.1, c.2.1⟩
    have := card_le_card h1
    have := card_le_card h2
    rw [card_insertNone] at this
    have := card_pos.2 ⟨x, hx⟩
    have := card_erase_of_mem hx
    omega
  · have h1 := card_le_card (inter_subset_inter (sub1 S) (sub1 T))
    have h2 : pr2 x y S ∩ pr2 x y T ⊆ (S.toRight ∩ T.toRight).map Function.Embedding.some := by
      rintro (_ | w) hw
      · exfalso
        rw [mem_inter] at hw
        apply c
        constructor
        · by_contra d; have := hw.1; rw [pr2, ite_eq_right d] at this; simp at this
        · by_contra d; have := hw.2; rw [pr2, ite_eq_right d] at this; simp at this
      · rw [mem_inter] at hw
        exact mem_map.2 ⟨w, mem_inter.2 ⟨mem2 S w hw.1, mem2 T w hw.2⟩, rfl⟩
    have := card_le_card h2
    rw [card_map] at this
    omega

/-- The part of a set of `G₂` outside `none`. -/
abbrev low (U : Finset (Option W)) : Finset W := eraseNone U

omit [Fintype W] [DecidableEq W] in
lemma card_low_of_mem {U : Finset (Option W)} (h : none ∈ U) : #(low U) + 1 = #U := by
  have := card_pos.2 ⟨_, h⟩
  rw [card_eraseNone_of_mem h]; omega

omit [Fintype W] [DecidableEq W] in
lemma card_low_of_notMem {U : Finset (Option W)} (h : none ∉ U) : #(low U) = #U :=
  card_eraseNone_of_notMem h

omit [Fintype V] [Fintype W] in
/-- A maximum independent set of `G₂` avoiding `none` and the neighbours of `none` other than `v`. -/
lemma avoid_none {a₂ k₂ : ℕ} (g : Good G₂ a₂ k₂) {v : W} (hv : G₂.Adj none (some v)) :
    ∃ B : Finset W, #B = a₂ ∧ v ∈ B ∧ (∀ p ∈ B, ∀ q ∈ B, ¬ G₂.Adj (some p) (some q)) ∧
      ∀ q ∈ B, G₂.Adj none (some q) → q = v := by
  obtain ⟨U, hU, o⟩ := g.crit _ _ hv
  refine ⟨low U, by have := card_low_of_mem o.1; omega, mem_eraseNone.2 o.2.1, fun p hp q hq e => ?_,
    fun q hq e => ?_⟩
  · rcases o.2.2 _ (mem_eraseNone.1 hp) _ (mem_eraseNone.1 hq) e with h | h
    · cases h.1
    · cases h.2
  · rcases o.2.2 _ o.1 _ (mem_eraseNone.1 hq) e with h | h
    · exact Option.some.inj h.2
    · cases h.2

omit [Fintype V] [Fintype W] in
theorem glue_good {a₁ a₂ k₁ k₂ : ℕ} (g₁ : Good G₁ a₁ k₁) (g₂ : Good G₂ a₂ k₂) (hxy : G₁.Adj x y)
    {v : V} (hv : G₁.Adj x v) (hvy : v ≠ y) {w₁ w₂ : W} (h₁ : G₂.Adj none (some w₁)) (p₁ : P w₁)
    (h₂ : G₂.Adj none (some w₂)) (p₂ : ¬ P w₂) : Good (glue G₁ x y G₂ P) (a₁ + a₂) (k₁ + k₂) := by
  have nxy := hxy.ne
  -- the set of `G₁` inducing `xy` only
  obtain ⟨X, hX, oX⟩ := g₁.crit _ _ hxy
  have cross : ∀ v, G₂.Adj none (some v) → ∃ U, #U = a₁ + a₂ + 1 ∧
      ∀ s, ((P v ∧ s = x) ∨ (¬ P v ∧ s = y)) → OnlyEdge (glue G₁ x y G₂ P) U (.inl s) (.inr v) := by
    intro v e
    obtain ⟨B, hB, vB, iB, nB⟩ := avoid_none g₂ e
    refine ⟨X.disjSum B, by rw [card_disjSum]; omega, fun s hs => ⟨?_, inr_mem_disjSum.2 vB, ?_⟩⟩
    · rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact inl_mem_disjSum.2 oX.1
      · exact inl_mem_disjSum.2 oX.2.1
    have same : ∀ p q, ((P q ∧ p = x) ∨ (¬ P q ∧ p = y)) → q = v → p = s := by
      rintro p q h rfl
      rcases h with h | h <;> rcases hs with t | t
      · exact h.2.trans t.2.symm
      · exact absurd h.1 t.1
      · exact absurd t.1 h.1
      · exact h.2.trans t.2.symm
    rintro (p | p) hp (q | q) hq e'
    · rcases oX.2.2 _ (inl_mem_disjSum.1 hp) _ (inl_mem_disjSum.1 hq) e'.1 with h | h
      · exact absurd h e'.2.1
      · exact absurd h e'.2.2
    · have := nB q (inr_mem_disjSum.1 hq) e'.1
      exact .inl ⟨by rw [same p q e'.2 this], by rw [this]⟩
    · have := nB p (inr_mem_disjSum.1 hp) e'.1
      exact .inr ⟨by rw [this], by rw [same q p e'.2 this]⟩
    · exact absurd e' (iB _ (inr_mem_disjSum.1 hp) _ (inr_mem_disjSum.1 hq))
  refine ⟨fun S hS => ?_, ?_, fun S T hS hT cS cT => ?_⟩
  · have := card_pr (x := x) (y := y) S
    have := g₁.le _ (ind_pr1 hS)
    have := g₂.le _ (ind_pr2 hS)
    omega
  · rintro (p | p) (q | q) e
    · -- an edge of `G₁`
      obtain ⟨U, hU, o⟩ := g₁.crit _ _ e.1
      have nb : ¬ (x ∈ U ∧ y ∈ U) := by
        rintro ⟨hx, hy⟩
        rcases o.2.2 _ hx _ hy hxy with h | h
        · exact e.2.1 ⟨h.1.symm, h.2.symm⟩
        · exact e.2.2 ⟨h.2.symm, h.1.symm⟩
      obtain ⟨B, hB, iB, nB⟩ : ∃ B : Finset W, #B = a₂ ∧
          (∀ p ∈ B, ∀ q ∈ B, ¬ G₂.Adj (some p) (some q)) ∧
          ∀ q ∈ B, G₂.Adj none (some q) → ∀ s ∈ U, ¬ ((P q ∧ s = x) ∨ (¬ P q ∧ s = y)) := by
        by_cases hx : x ∈ U
        · obtain ⟨B, hB, -, iB, nB⟩ := avoid_none g₂ h₂
          refine ⟨B, hB, iB, fun q hq e s hs h => ?_⟩
          rw [nB q hq e] at h
          rcases h with h | h
          · exact p₂ h.1
          · exact nb ⟨hx, h.2 ▸ hs⟩
        · obtain ⟨B, hB, -, iB, nB⟩ := avoid_none g₂ h₁
          refine ⟨B, hB, iB, fun q hq e s hs h => ?_⟩
          rw [nB q hq e] at h
          rcases h with h | h
          · exact hx (h.2 ▸ hs)
          · exact h.1 p₁
      refine ⟨U.disjSum B, by rw [card_disjSum]; omega, inl_mem_disjSum.2 o.1, inl_mem_disjSum.2 o.2.1, ?_⟩
      rintro (r | r) hr (s | s) hs e'
      · rcases o.2.2 _ (inl_mem_disjSum.1 hr) _ (inl_mem_disjSum.1 hs) e'.1 with h | h
        · exact .inl ⟨by rw [h.1], by rw [h.2]⟩
        · exact .inr ⟨by rw [h.1], by rw [h.2]⟩
      · exact absurd e'.2 (nB _ (inr_mem_disjSum.1 hs) e'.1 _ (inl_mem_disjSum.1 hr))
      · exact absurd e'.2 (nB _ (inr_mem_disjSum.1 hr) e'.1 _ (inl_mem_disjSum.1 hs))
      · exact absurd e' (iB _ (inr_mem_disjSum.1 hr) _ (inr_mem_disjSum.1 hs))
    · obtain ⟨U, hU, o⟩ := cross q e.1
      exact ⟨U, hU, o p e.2⟩
    · obtain ⟨U, hU, o⟩ := cross p e.1
      exact ⟨U, hU, (o q e.2).symm⟩
    · -- an edge of `G₂` away from `none`
      obtain ⟨U, hU, o⟩ := g₂.crit _ _ e
      have fin : ∀ A : Finset V, #A + #(low U) = a₁ + a₂ + 1 →
          (∀ r ∈ A, ∀ s ∈ A, G₁.Adj r s → (r = x ∧ s = y) ∨ (r = y ∧ s = x)) →
          (∀ r ∈ A, ∀ s ∈ low U, G₂.Adj none (some s) → ¬ ((P s ∧ r = x) ∨ (¬ P s ∧ r = y))) →
          ∃ U, #U = a₁ + a₂ + 1 ∧ OnlyEdge (glue G₁ x y G₂ P) U (.inr p) (.inr q) := by
        intro A cA iA nA
        refine ⟨A.disjSum (low U), by rw [card_disjSum]; exact cA, inr_mem_disjSum.2 (mem_eraseNone.2 o.1),
          inr_mem_disjSum.2 (mem_eraseNone.2 o.2.1), ?_⟩
        rintro (r | r) hr (s | s) hs e'
        · rcases iA _ (inl_mem_disjSum.1 hr) _ (inl_mem_disjSum.1 hs) e'.1 with h | h
          · exact absurd h e'.2.1
          · exact absurd h e'.2.2
        · exact absurd e'.2 (nA _ (inl_mem_disjSum.1 hr) _ (inr_mem_disjSum.1 hs) e'.1)
        · exact absurd e'.2 (nA _ (inl_mem_disjSum.1 hs) _ (inr_mem_disjSum.1 hr) e'.1)
        · rcases o.2.2 _ (mem_eraseNone.1 (inr_mem_disjSum.1 hr)) _ (mem_eraseNone.1 (inr_mem_disjSum.1 hs)) e'
            with h | h
          · exact .inl ⟨by rw [Option.some.inj h.1], by rw [Option.some.inj h.2]⟩
          · exact .inr ⟨by rw [Option.some.inj h.1], by rw [Option.some.inj h.2]⟩
      by_cases hn : none ∈ U
      · refine fin X (by have := card_low_of_mem hn; omega) oX.2.2 fun r _ s hs e' _ => ?_
        rcases o.2.2 _ hn _ (mem_eraseNone.1 hs) e' with h | h
        · cases h.1
        · cases h.1
      · obtain ⟨Y, hY, oY⟩ := g₁.crit _ _ hv
        have hy : y ∉ Y := fun hy => by
          rcases oY.2.2 _ oY.1 _ hy hxy with h | h
          · exact hvy h.2.symm
          · exact nxy h.2.symm
        have hx := card_erase_of_mem oY.1
        refine fin (Y.erase x) (by have := card_low_of_notMem hn; omega)
          (fun r hr s hs e' => absurd e' (oY.erase r hr s hs)) fun r hr s _ _ h => ?_
        rcases h with h | h
        · exact (mem_erase.1 hr).1 h.2
        · exact hy (h.2 ▸ (mem_erase.1 hr).2)
  · have c1 := card_pr (x := x) (y := y) S
    have c2 := card_pr (x := x) (y := y) T
    have := g₁.le _ (ind_pr1 hS)
    have := g₂.le _ (ind_pr2 hS)
    have := g₁.le _ (ind_pr1 hT)
    have := g₂.le _ (ind_pr2 hT)
    have := g₁.overlap _ _ (ind_pr1 hS) (ind_pr1 hT) (by omega) (by omega)
    have := g₂.overlap _ _ (ind_pr2 hS) (ind_pr2 hT) (by omega) (by omega)
    have := card_inter_pr (x := x) (y := y) S T
    omega

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- If `G₁` is connected and `G₂` without `none` is connected, the glued graph is connected. -/
theorem glue_connected (c₁ : G₁.Connected) (c₂ : ∀ p q : W, (G₂.comap some).Reachable p q)
    {w₁ w₂ : W} (h₁ : G₂.Adj none (some w₁)) (p₁ : P w₁) (h₂ : G₂.Adj none (some w₂)) (p₂ : ¬ P w₂) :
    (glue G₁ x y G₂ P).Connected := by
  have right : ∀ p q : W, (glue G₁ x y G₂ P).Reachable (.inr p) (.inr q) := fun p q =>
    (c₂ p q).map (⟨Sum.inr, fun h => h⟩ : G₂.comap some →g glue G₁ x y G₂ P)
  have ex : (glue G₁ x y G₂ P).Adj (.inl x) (.inr w₁) := ⟨h₁, .inl ⟨p₁, rfl⟩⟩
  have ey : (glue G₁ x y G₂ P).Adj (.inl y) (.inr w₂) := ⟨h₂, .inr ⟨p₂, rfl⟩⟩
  have xy : (glue G₁ x y G₂ P).Reachable (.inl x) (.inl y) :=
    ex.reachable.trans ((right _ _).trans ey.symm.reachable)
  have left : ∀ p q : V, (glue G₁ x y G₂ P).Reachable (.inl p) (.inl q) := by
    intro p q
    obtain ⟨w⟩ := c₁.preconnected p q
    induction w with
    | nil => exact .refl _
    | @cons a b _ h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases t : a = x ∧ b = y
      · rw [t.1, t.2]; exact xy
      by_cases t' : a = y ∧ b = x
      · rw [t'.1, t'.2]; exact xy.symm
      exact SimpleGraph.Adj.reachable (show (glue G₁ x y G₂ P).Adj (.inl a) (.inl b) from ⟨h, t, t'⟩)
  have : Nonempty (V ⊕ W) := ⟨.inl x⟩
  refine ⟨?_⟩
  have root : ∀ p, (glue G₁ x y G₂ P).Reachable p (.inl x) := by
    rintro (p | p)
    · exact left _ _
    · exact (right _ _).trans ex.symm.reachable
  exact fun p q => (root p).trans (root q).symm

end

end AlphaOverlap
