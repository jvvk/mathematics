import Core
import GraphDefs
import CoverBound
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype V] [LinearOrder V] {J : SimpleGraph V} {S : Finset V}

theorem graph_cover (hi : Independent J S) (ht : Transversal J S) (c : Cut (splitNet J S)) :
    coverNumber J ≤ c.size := by
  classical
  let F : Finset (Sym2 V) :=
    ((univ.filter c.base).image (fun e => s(e.val.1, e.val.2))) ∪
    (univ.biUnion fun x => (univ.filter (c.spoke x)).image (fun i => s(x, i)))
  have sw : ∀ u v : V, s(u, v) = s(v, u) := fun u v => Sym2.eq_swap
  have hcard : F.card ≤ c.size := by
    unfold Cut.size
    calc F.card ≤ _ + _ := card_union_le _ _
      _ ≤ num c.base + ∑ x, num (c.spoke x) :=
        add_le_add card_image_le
          ((card_biUnion_le).trans (sum_le_sum fun x _ => card_image_le))
  have hedge : ∀ e ∈ F, e ∈ J.edgeSet := by
    intro e he
    rcases mem_union.1 he with h | h
    · obtain ⟨b, _, rfl⟩ := mem_image.1 h
      exact (SimpleGraph.mem_edgeSet J).2 b.property.2.1
    · obtain ⟨x, _, h2⟩ := mem_biUnion.1 h
      obtain ⟨i, hs, rfl⟩ := mem_image.1 h2
      have hs' := (mem_filter.1 hs).2
      have : i ∈ S.filter (J.Adj x) := c.legal x i hs'
      exact (SimpleGraph.mem_edgeSet J).2 (mem_filter.1 this).2
  have key : ∀ a b i : V, a < b → J.Adj a b → a ∉ S → b ∉ S → i ∈ S →
      J.Adj a i → J.Adj b i → s(a, b) ∈ F ∨ s(a, i) ∈ F ∨ s(b, i) ∈ F := by
    intro a b i hab hA ha hb hiS hai hbi
    let e : Outside J S := ⟨(a, b), hab, hA, ha, hb⟩
    have hb' : Both (splitNet J S) e i := by
      rintro x (rfl | rfl)
      · exact mem_filter.2 ⟨hiS, hai⟩
      · exact mem_filter.2 ⟨hiS, hbi⟩
    rcases c.covers e i hb' with h | h | h
    · left
      exact mem_union_left _ (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    · right; left
      exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_univ _,
        mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩)
    · right; right
      exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_univ _,
        mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩)
  have h3 : ∀ a b i : V, J.Adj a b → a ∉ S → b ∉ S → i ∈ S →
      J.Adj b i → J.Adj i a → s(a, b) ∈ F ∨ s(b, i) ∈ F ∨ s(i, a) ∈ F := by
    intro a b i hA ha hb hiS hbi hia
    rcases lt_trichotomy a b with h | h | h
    · rcases key a b i h hA ha hb hiS hia.symm hbi with h1 | h1 | h1
      · exact Or.inl h1
      · right; right; rw [sw]; exact h1
      · exact Or.inr (Or.inl h1)
    · exact absurd h hA.ne
    · rcases key b a i h hA.symm hb ha hiS hbi hia.symm with h1 | h1 | h1
      · left; rw [sw]; exact h1
      · right; left; exact h1
      · right; right; rw [sw]; exact h1
  have hcov : Cover J F := by
    refine ⟨hedge, ?_⟩
    intro x y z hxy hyz hzx
    rcases ht x y z hxy hyz hzx with hx | hy | hz
    · have hy' : y ∉ S := fun h => hi x hx y h hxy
      have hz' : z ∉ S := fun h => hi z h x hx hzx
      rcases h3 y z x hyz hy' hz' hx hzx hxy with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · have hx' : x ∉ S := fun h => hi y hy x h hxy.symm
      have hz' : z ∉ S := fun h => hi y hy z h hyz
      rcases h3 z x y hzx hz' hx' hy hxy hyz with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hx' : x ∉ S := fun h => hi z hz x h hzx
      have hy' : y ∉ S := fun h => hi y h z hz hyz
      exact h3 x y z hxy hx' hy' hz hyz hzx
  apply le_trans _ hcard
  unfold coverNumber
  apply Nat.sInf_le
  exact ⟨F, hcov, rfl⟩

end TC
