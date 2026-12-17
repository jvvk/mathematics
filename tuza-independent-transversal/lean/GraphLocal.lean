import Core
import GraphDefs
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [LinearOrder V] {J : SimpleGraph V} {S : Finset V}

lemma inc_iff {x : V} (e : Outside J S) :
    Inc (splitNet J S) x e ↔ x = e.val.1 ∨ x = e.val.2 := Iff.rfl

lemma notin {x : V} (e : Outside J S) (h : Inc (splitNet J S) x e) : x ∉ S := by
  rw [inc_iff] at h
  rcases h with h | h
  · rw [h]; exact e.property.2.2.1
  · rw [h]; exact e.property.2.2.2

lemma adj_of {x y : V} (e : Outside J S) (hx : Inc (splitNet J S) x e)
    (hy : Inc (splitNet J S) y e) (hxy : x ≠ y) : J.Adj x y := by
  rw [inc_iff] at hx hy
  have h : J.Adj e.val.1 e.val.2 := e.property.2.1
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) hxy
  · rw [hx, hy]; exact h
  · rw [hx, hy]; exact h.symm
  · exact absurd (hx.trans hy.symm) hxy

lemma uniq {x y : V} (e f : Outside J S) (hxy : x ≠ y)
    (h1 : Inc (splitNet J S) x e) (h2 : Inc (splitNet J S) y e)
    (h3 : Inc (splitNet J S) x f) (h4 : Inc (splitNet J S) y f) : e = f := by
  rw [inc_iff] at h1 h2 h3 h4
  have a : e.val.1 < e.val.2 := e.property.1
  have b : f.val.1 < f.val.2 := f.property.1
  apply Subtype.ext
  apply Prod.ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> grind

lemma other {x : V} (e : Outside J S) (hx : Inc (splitNet J S) x e) :
    Inc (splitNet J S) (if e.val.1 = x then e.val.2 else e.val.1) e ∧
      x ≠ (if e.val.1 = x then e.val.2 else e.val.1) := by
  rw [inc_iff] at hx
  have h1 : e.val.1 < e.val.2 := e.property.1
  split_ifs with h
  · exact ⟨(inc_iff e).2 (Or.inr rfl), by rw [← h]; exact ne_of_lt h1⟩
  · refine ⟨(inc_iff e).2 (Or.inl rfl), ?_⟩
    rcases hx with hx | hx
    · exact absurd hx.symm h
    · rw [hx]; exact (ne_of_lt h1).symm

theorem sparse_graph (ht : Transversal J S) : Sparse (splitNet J S) := by
  intro e x y hx hy hxy f g hfe hge hxf hyg hm
  obtain ⟨z, hzf, hzg⟩ := hm
  by_cases hzx : z = x
  · subst hzx
    exact hge (uniq g e hxy hzg hyg hx hy)
  by_cases hzy : z = y
  · subst hzy
    exact hfe (uniq f e hxy.symm hzf hxf hy hx)
  have hxz : J.Adj x z := adj_of f hxf hzf (Ne.symm hzx)
  have hzy' : J.Adj z y := adj_of g hzg hyg hzy
  have hyx : J.Adj y x := (adj_of e hx hy hxy).symm
  rcases ht x z y hxz hzy' hyx with h | h | h
  · exact notin f hxf h
  · exact notin f hzf h
  · exact notin g hyg h

theorem local_graph [Fintype V] (hi : Independent J S) (hl : LocalCondition J S) :
    Local (splitNet J S) := by
  intro x
  by_cases hx : x ∈ S
  · left
    show (hubs J S x).card ≤ 4
    have : hubs J S x = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun y hy => hi x hx y hy)
    rw [this]; simp
  · rcases hl x hx with h | h
    · left; exact h
    · right
      refine le_trans ?_ h
      unfold num
      refine Finset.card_le_card_of_injOn
        (fun e : Outside J S => if e.val.1 = x then e.val.2 else e.val.1) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        obtain ⟨hxe, i, j, hij, hi', hj'⟩ := he
        obtain ⟨hye, hxy⟩ := other e hxe
        obtain ⟨y, hyd⟩ : ∃ y, (if e.val.1 = x then e.val.2 else e.val.1) = y := ⟨_, rfl⟩
        rw [hyd] at hye hxy
        rw [hyd]
        refine ⟨notin e hye, adj_of e hxe hye hxy, Finset.one_lt_card.2 ⟨i, ?_, j, ?_, hij⟩⟩
        · simp only [Finset.mem_inter]; exact ⟨hi' x hxe, hi' y hye⟩
        · simp only [Finset.mem_inter]; exact ⟨hj' x hxe, hj' y hye⟩
      · intro e he f hf hef
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
        obtain ⟨hxe, _⟩ := he
        obtain ⟨hxf, _⟩ := hf
        obtain ⟨h1, h2⟩ := other e hxe
        obtain ⟨h3, _⟩ := other f hxf
        have hef' : (if e.val.1 = x then e.val.2 else e.val.1) =
            (if f.val.1 = x then f.val.2 else f.val.1) := hef
        have h3' : Inc (splitNet J S)
            (if e.val.1 = x then e.val.2 else e.val.1) f := by
          rw [hef']; exact h3
        exact uniq e f h2 hxe h1 hxf h3'

end TC
