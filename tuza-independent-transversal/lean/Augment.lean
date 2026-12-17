import Core
import Fan
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
theorem common_on [Fintype E] (sp : Sparse G) (hp : Best G p) {e : E} {i : C}
    (ha : R G p (G.a e) i) (hb : R G p (G.b e) i) : On p e := by
  by_contra hn
  have hn' : p e = none := by simpa [On] using hn
  obtain ⟨q, ⟨hq, hqo, hqe⟩, hqf⟩ := fan sp hp.toOK ha
  obtain ⟨r, ⟨hr, hro, hre⟩, hrf⟩ := fan sp hp.toOK hb
  obtain ⟨s, hs⟩ : ∃ s : Paint E C, ∀ f, s f =
      (if f = e then some i else if Inc G (G.a e) f then q f else r f) := ⟨_, fun _ => rfl⟩
  have hsE : s e = some i := by rw [hs]; simp
  have hsN : ∀ f, f ≠ e → Inc G (G.a e) f → s f = q f := by
    intro f hf h; rw [hs]; simp [hf, h]
  have hsR : ∀ f, f ≠ e → ¬ Inc G (G.a e) f → s f = r f := by
    intro f hf h; rw [hs]; simp [hf, h]
  have hxe : Inc G (G.a e) e := Or.inl rfl
  have hye : Inc G (G.b e) e := Or.inr rfl
  have hne : G.a e ≠ G.b e := G.loop e
  have hqx : ∀ g, Inc G (G.a e) g → q g ≠ some i := fun g hg h => hqf.2 ⟨g, hg, h⟩
  have hry : ∀ g, Inc G (G.b e) g → r g ≠ some i := fun g hg h => hrf.2 ⟨g, hg, h⟩
  have msymm : ∀ f g, Meet G f g → Meet G g f := fun f g ⟨z, a, b⟩ => ⟨z, b, a⟩
  have key : ∀ f, f ≠ e → s f = some i → Meet G e f → False := by
    intro f hf h hm
    obtain ⟨z, hz1, hz2⟩ := hm
    by_cases hx : Inc G (G.a e) f
    · rw [hsN f hf hx] at h; exact hqx f hx h
    · rw [hsR f hf hx] at h
      rcases hz1 with rfl | rfl
      · exact hx hz2
      · exact hry f hz2 h
  have mixed : ∀ f g j, f ≠ e → g ≠ e → Inc G (G.a e) f → ¬ Inc G (G.a e) g →
      q f = some j → r g = some j → Meet G f g → f = g := by
    intro f g j hf hg hxf hxg h1 h2 hm
    by_cases hy : Inc G (G.b e) g
    · exact (sp e _ _ hxe hye hne f g hf hg hxf hy hm).elim
    · have e1 : r g = p g := hre g hy
      have e2 : q g = p g := hqe g hxg
      exact hq.inj f g j h1 (by rw [e2, ← e1]; exact h2) hm
  have hOK : OK G s := by
    refine ⟨?_, ?_⟩
    · intro f j h
      by_cases hf : f = e
      · rw [hf, hsE] at h
        have : i = j := Option.some.inj h
        rw [hf, ← this]
        intro z hz
        rcases hz with rfl | rfl
        · exact hqf.1
        · exact hrf.1
      · by_cases hx : Inc G (G.a e) f
        · rw [hsN f hf hx] at h; exact hq.elig f j h
        · rw [hsR f hf hx] at h; exact hr.elig f j h
    · intro f g j hf hg hm
      by_cases hfe : f = e
      · by_cases hge : g = e
        · exact hfe.trans hge.symm
        · exfalso
          rw [hfe, hsE] at hf
          have : j = i := (Option.some.inj hf).symm
          rw [this] at hg
          rw [hfe] at hm
          exact key g hge hg hm
      · by_cases hge : g = e
        · exfalso
          rw [hge, hsE] at hg
          have : j = i := (Option.some.inj hg).symm
          rw [this] at hf
          rw [hge] at hm
          exact key f hfe hf (msymm _ _ hm)
        · by_cases hxf : Inc G (G.a e) f
          · by_cases hxg : Inc G (G.a e) g
            · rw [hsN f hfe hxf] at hf
              rw [hsN g hge hxg] at hg
              exact hq.inj f g j hf hg hm
            · rw [hsN f hfe hxf] at hf
              rw [hsR g hge hxg] at hg
              exact mixed f g j hfe hge hxf hxg hf hg hm
          · by_cases hxg : Inc G (G.a e) g
            · rw [hsR f hfe hxf] at hf
              rw [hsN g hge hxg] at hg
              exact (mixed g f j hge hfe hxg hxf hg hf (msymm _ _ hm)).symm
            · rw [hsR f hfe hxf] at hf
              rw [hsR g hge hxg] at hg
              exact hr.inj f g j hf hg hm
  have h1 := hp.maxOn s hOK
  have hsub : univ.filter (On p) ⊆ univ.filter (On s) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    by_cases hfe : f = e
    · rw [hfe] at hf; exact (hn hf).elim
    · by_cases hx : Inc G (G.a e) f
      · show s f ≠ none
        rw [hsN f hfe hx]; exact (hqo f).2 hf
      · show s f ≠ none
        rw [hsR f hfe hx]; exact (hro f).2 hf
  have h2 : num (On p) < num (On s) := by
    unfold num
    exact card_lt_card ((ssubset_iff_of_subset hsub).2
      ⟨e, by simp [On, hsE], by simp [On, hn']⟩)
  omega

end TC
