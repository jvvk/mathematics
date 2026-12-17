import Core
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E]

theorem switch_impossible (hp : Best G p) {e f g : E} {i : C}
    (hf : D G p f) (hg : D G p g) (he : ¬ D G p e) (hfg : f ≠ g)
    (pf : p f = some i) (pg : p g = some i)
    (ha : Inc G (G.a e) f) (hb : Inc G (G.b e) g)
    (uf : ∀ d, D G p d → Meet G d f → d = f)
    (ug : ∀ d, D G p d → Meet G d g → d = g) : False := by
  obtain ⟨j, hj⟩ := hf
  obtain ⟨k, hk⟩ := hg
  have hf' : D G p f := ⟨j, hj⟩
  have hg' : D G p g := ⟨k, hk⟩
  have hs : ∀ {u v : E}, Meet G u v → Meet G v u := by
    intro u v ⟨x, h1, h2⟩
    exact ⟨x, h2, h1⟩
  have nfg : ¬ Meet G f g := fun h => hfg (ug f hf' h)
  have nfg' : ¬ Meet G g f := fun h => nfg (hs h)
  have hji : j ≠ i := by
    intro h
    exact (hj _ ha).2 ⟨f, ha, by rw [pf, h]⟩
  have hki : k ≠ i := by
    intro h
    exact (hk _ hb).2 ⟨g, hb, by rw [pg, h]⟩
  have hM : ∀ d, d ≠ f → d ≠ g → Meet G d f → p d ≠ some j := by
    rintro d _ _ ⟨x, h1, h2⟩ hd
    exact (hj x h2).2 ⟨d, h1, hd⟩
  have hM' : ∀ d, d ≠ f → d ≠ g → Meet G d g → p d ≠ some k := by
    rintro d _ _ ⟨x, h1, h2⟩ hd
    exact (hk x h2).2 ⟨d, h1, hd⟩
  obtain ⟨q, qf, qg, qo⟩ : ∃ q : Paint E C, q f = some j ∧ q g = some k ∧
      ∀ d, d ≠ f → d ≠ g → q d = p d :=
    ⟨fun d => if d = f then some j else if d = g then some k else p d,
      by simp, by simp [hfg.symm], by intro d h1 h2; simp [h1, h2]⟩
  have hOK : OK G q := by
    constructor
    · intro d c h
      by_cases h1 : d = f
      · rw [h1, qf] at h
        have hc := Option.some.inj h
        rw [← hc]
        intro x hx
        rw [h1] at hx
        exact (hj x hx).1
      by_cases h2 : d = g
      · rw [h2, qg] at h
        have hc := Option.some.inj h
        rw [← hc]
        intro x hx
        rw [h2] at hx
        exact (hk x hx).1
      rw [qo d h1 h2] at h
      exact hp.elig d c h
    · intro d d' c h h' hm
      by_cases a1 : d = f
      · rw [a1] at h hm
        by_cases a2 : d' = f
        · exact a1.trans a2.symm
        by_cases a3 : d' = g
        · rw [a3] at hm
          exact absurd hm nfg
        rw [qo d' a2 a3] at h'
        rw [qf] at h
        have hc := Option.some.inj h
        rw [← hc] at h'
        exact absurd h' (hM d' a2 a3 (hs hm))
      by_cases a2 : d = g
      · rw [a2] at h hm
        by_cases b2 : d' = f
        · rw [b2] at hm
          exact absurd hm nfg'
        by_cases b3 : d' = g
        · exact a2.trans b3.symm
        rw [qo d' b2 b3] at h'
        rw [qg] at h
        have hc := Option.some.inj h
        rw [← hc] at h'
        exact absurd h' (hM' d' b2 b3 (hs hm))
      by_cases b1 : d' = f
      · rw [b1] at h' hm
        rw [qo d a1 a2] at h
        rw [qf] at h'
        have hc := Option.some.inj h'
        rw [← hc] at h
        exact absurd h (hM d a1 a2 hm)
      by_cases b2 : d' = g
      · rw [b2] at h' hm
        rw [qo d a1 a2] at h
        rw [qg] at h'
        have hc := Option.some.inj h'
        rw [← hc] at h
        exact absurd h (hM' d a1 a2 hm)
      rw [qo d a1 a2] at h
      rw [qo d' b1 b2] at h'
      exact hp.inj d d' c h h' hm
  have hOn : ∀ d, On q d ↔ On p d := by
    intro d
    by_cases h1 : d = f
    · rw [h1]; simp [On, qf, pf]
    by_cases h2 : d = g
    · rw [h2]; simp [On, qg, pg]
    simp [On, qo d h1 h2]
  have Ni : ∀ x h, (Inc G x f ∨ Inc G x g) → Inc G x h → q h = some i → False := by
    intro x h hx hh hq
    by_cases h1 : h = f
    · rw [h1, qf] at hq; exact hji (Option.some.inj hq)
    by_cases h2 : h = g
    · rw [h2, qg] at hq; exact hki (Option.some.inj hq)
    rw [qo h h1 h2] at hq
    rcases hx with hx | hx
    · exact h1 (hp.inj h f i hq pf ⟨x, hh, hx⟩)
    · exact h2 (hp.inj h g i hq pg ⟨x, hh, hx⟩)
  have Df : D G q f :=
    ⟨i, fun x hx => ⟨(hp.elig f i pf) x hx,
      fun ⟨h, hh, hq⟩ => Ni x h (Or.inl hx) hh hq⟩⟩
  have Dg : D G q g :=
    ⟨i, fun x hx => ⟨(hp.elig g i pg) x hx,
      fun ⟨h, hh, hq⟩ => Ni x h (Or.inr hx) hh hq⟩⟩
  have De : D G q e := by
    refine ⟨i, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨(hp.elig f i pf) _ ha, fun ⟨h, hh, hq⟩ => Ni _ h (Or.inl ha) hh hq⟩
    · exact ⟨(hp.elig g i pg) _ hb, fun ⟨h, hh, hq⟩ => Ni _ h (Or.inr hb) hh hq⟩
  have hqD : ∀ d, D G p d → D G q d := by
    intro d hd
    by_cases h1 : d = f
    · rw [h1]; exact Df
    by_cases h2 : d = g
    · rw [h2]; exact Dg
    obtain ⟨c, hc⟩ := hd
    refine ⟨c, fun x hx => ⟨(hc x hx).1, ?_⟩⟩
    rintro ⟨h, hh, hq⟩
    by_cases k1 : h = f
    · exact h1 (uf d ⟨c, hc⟩ ⟨x, hx, by rw [← k1]; exact hh⟩)
    by_cases k2 : h = g
    · exact h2 (ug d ⟨c, hc⟩ ⟨x, hx, by rw [← k2]; exact hh⟩)
    rw [qo h k1 k2] at hq
    exact (hc x hx).2 ⟨h, hh, hq⟩
  have hsub : (univ.filter (D G p)) ⊆ (univ.filter (D G q)) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact hqD d hd
  have hlt : num (D G p) < num (D G q) := by
    unfold num
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact De
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he
  exact absurd (hp.maxD q hOK hOn) (not_le.2 hlt)

end TC
