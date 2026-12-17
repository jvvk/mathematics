import Core
import GraphDefs
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype V] [LinearOrder V] {J : SimpleGraph V} {S : Finset V}

omit [Fintype V] in
lemma sides_disj {a b c d e f : V} (hab : a < b) (hde : d < e)
    (ha : a ∉ S) (hb : b ∉ S) (hd : d ∉ S) (he : e ∉ S)
    (hc : c ∈ S) (hf : f ∈ S) (hne : (a, b) ≠ (d, e))
    (h : c ≠ f ∨ (a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e)) :
    Disjoint (sides (a, b, c)) (sides (d, e, f)) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  simp only [sides, mem_insert, mem_singleton] at h1 h2
  simp only [ne_eq, Prod.mk.injEq] at hne
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 <;>
    simp only [Sym2.eq_iff] at h2 <;> grind

theorem graph_pack {q : Paint (Outside J S) V} (hq : OK (splitNet J S) q) :
    num (On q) ≤ packingNumber J := by
  have hex : ∀ e : {e // e ∈ univ.filter (On q)}, ∃ i, q e.val = some i := by
    intro e
    have := (Finset.mem_filter.mp e.property).2
    exact Option.ne_none_iff_exists'.mp this
  choose c hc using hex
  let f : {e // e ∈ univ.filter (On q)} → V × V × V :=
    fun e => (e.val.val.1, e.val.val.2, c e)
  have hfi : Function.Injective f := by
    intro e e' h
    simp only [f, Prod.mk.injEq] at h
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext h.1 h.2.1
  have hcS : ∀ e, c e ∈ S := by
    intro e
    have h := hq.elig e.val (c e) (hc e) e.val.val.1 (Or.inl rfl)
    simp only [splitNet, hubs, Finset.mem_filter] at h
    exact h.1
  have hP : Packing J (univ.image f) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ht
      have h := hq.elig e.val (c e) (hc e)
      have h1 := h e.val.val.1 (Or.inl rfl)
      have h2 := h e.val.val.2 (Or.inr rfl)
      simp only [splitNet, hubs, Finset.mem_filter] at h1 h2
      have h3 := e.val.property.2.1
      exact ⟨h3, h2.2, h1.2.symm⟩
    · intro t ht u hu htu
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hu
      have hne : e ≠ g := fun h => htu (by rw [h])
      have pe := e.val.property
      have pg := g.val.property
      apply sides_disj (S := S) pe.1 pg.1 pe.2.2.1 pe.2.2.2 pg.2.2.1 pg.2.2.2
        (hcS e) (hcS g)
      · intro h
        apply hne
        apply Subtype.ext; apply Subtype.ext
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2
      · by_cases hcc : c e = c g
        · right
          have key2 : Meet (splitNet J S) e.val g.val → e = g := by
            intro hm
            exact Subtype.ext (hq.inj e.val g.val (c e) (hc e)
              (by rw [hcc]; exact hc g) hm)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            exact hne (key2 ⟨e.val.val.1, Or.inl rfl, Or.inl h⟩)
          · intro h
            exact hne (key2 ⟨e.val.val.1, Or.inl rfl, Or.inr h⟩)
          · intro h
            exact hne (key2 ⟨e.val.val.2, Or.inr rfl, Or.inl h⟩)
          · intro h
            exact hne (key2 ⟨e.val.val.2, Or.inr rfl, Or.inr h⟩)
        · left
          exact hcc
  have hcard : (univ.image f).card = num (On q) := by
    rw [card_image_of_injective _ hfi]
    simp [num]
  have hb : BddAbove {n : ℕ | ∃ P, Packing J P ∧ P.card = n} :=
    ⟨Fintype.card (V × V × V), by
      rintro n ⟨P, -, rfl⟩
      exact Finset.card_le_univ P⟩
  rw [← hcard]
  exact le_csSup hb ⟨_, hP, rfl⟩

end TC
