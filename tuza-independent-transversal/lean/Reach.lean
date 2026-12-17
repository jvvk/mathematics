import Core
import Augment
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
private theorem two_ends {x y e z : _} (hx : Inc G x e) (hy : Inc G y e) (hxy : x ≠ y)
    (hz : Inc G z e) : z = x ∨ z = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
  first
  | exact Or.inl (hz.trans hx.symm)
  | exact Or.inr (hz.trans hy.symm)
  | exact (hxy (hx.trans hy.symm)).elim

private theorem inc_a {e : E} : Inc G (G.a e) e := Or.inl rfl
private theorem inc_b {e : E} : Inc G (G.b e) e := Or.inr rfl

theorem r_mem (hp : OK G p) {x i} (h : R G p x i) : i ∈ G.L x := by
  induction h with
  | root hf => exact hf.1
  | @step i j e y hx hy hne hpe hR hfy ih => exact hp.elig e j hpe x hx

private theorem aux_multi (hp : OK G p) {x y e i k} (hx : Inc G x e) (hy : Inc G y e)
    (hne : x ≠ y) (hpe : p e = some i) (hRk : R G p x k) (hfy : Free G p y k) :
    Multi G e := by
  have hnek : i ≠ k := fun h => hfy.2 ⟨e, hy, by rw [h] at hpe; exact hpe⟩
  refine ⟨i, k, hnek, hp.elig e i hpe, ?_⟩
  intro z hz
  rcases two_ends hx hy hne hz with h | h
  · rw [h]; exact r_mem hp hRk
  · rw [h]; exact hfy.1

theorem a_multi (hp : OK G p) {x e} (h : A G p x e) : Multi G e := by
  obtain ⟨hx, i, hpe, hR⟩ := h
  cases hR with
  | root hf => exact absurd ⟨e, hx, hpe⟩ hf.2
  | step hf hy hne hpf hRk hfy =>
    have heq := hp.inj _ _ _ hpe hpf ⟨x, hx, hf⟩
    subst heq
    exact aux_multi hp hx hy hne hpe hRk hfy

private theorem r_free_or {x i} (h : R G p x i) : Free G p x i ∨ ∃ f, Hit G p x f := by
  induction h with
  | root hf => exact Or.inl hf
  | @step i j e y hx hy hne hpe hR hfy ih =>
    rcases ih with hf | hh
    · right
      refine ⟨e, hx, i, ?_⟩
      intro z hz
      rcases two_ends hx hy hne hz with h1 | h1
      · rw [h1]; exact hf
      · rw [h1]; exact hfy
    · right; exact hh

theorem a_hit (_hp : OK G p) {x e} (h : A G p x e) : ∃ f, Hit G p x f := by
  obtain ⟨hinc, i, hpe, hR⟩ := h
  rcases r_free_or hR with hf | hh
  · exact absurd ⟨e, hinc, hpe⟩ hf.2
  · exact hh

variable [Fintype E]

theorem b_info (sp : Sparse G) (hp : Best G p) {e} (h : B G p e) :
    ∃ i, A G p (G.a e) i ∧ ∃ j, A G p (G.b e) j ∧ p i = p j := by
  obtain ⟨⟨c, hca, hcb⟩, hna, hnb⟩ := h
  have hon : p e ≠ none := common_on sp hp hca hcb
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hon
  have ha : ¬ Free G p (G.a e) c := fun hf =>
    hnb ⟨inc_b, j, hj, R.step inc_b inc_a (G.loop e).symm hj hcb hf⟩
  have hb : ¬ Free G p (G.b e) c := fun hf =>
    hna ⟨inc_a, j, hj, R.step inc_a inc_b (G.loop e) hj hca hf⟩
  have ua : Used G p (G.a e) c := by
    by_contra hu
    exact ha ⟨r_mem hp.toOK hca, hu⟩
  have ub : Used G p (G.b e) c := by
    by_contra hu
    exact hb ⟨r_mem hp.toOK hcb, hu⟩
  obtain ⟨f, hf1, hf2⟩ := ua
  obtain ⟨g, hg1, hg2⟩ := ub
  exact ⟨f, ⟨hf1, c, hf2, hca⟩, g, ⟨hg1, c, hg2, hcb⟩, by rw [hf2, hg2]⟩

theorem hit_a (sp : Sparse G) (hp : Best G p) {x e} (h : Hit G p x e) : A G p x e := by
  obtain ⟨hx, i, hi⟩ := h
  have ha : R G p (G.a e) i := R.root (hi _ inc_a)
  have hb : R G p (G.b e) i := R.root (hi _ inc_b)
  have hon : p e ≠ none := common_on sp hp ha hb
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hon
  refine ⟨hx, j, hj, ?_⟩
  have hx0 := hx
  rcases hx with hx | hx
  · have hne : x ≠ G.b e := by rw [hx]; exact G.loop e
    exact R.step hx0 inc_b hne hj (R.root (hi x hx0)) (hi _ inc_b)
  · have hne : x ≠ G.a e := by rw [hx]; exact (G.loop e).symm
    exact R.step hx0 inc_a hne hj (R.root (hi x hx0)) (hi _ inc_a)

theorem b_multi (sp : Sparse G) (hp : Best G p) {e} (h : B G p e) : Multi G e := by
  obtain ⟨⟨c, hca, hcb⟩, hna, hnb⟩ := h
  have hon : p e ≠ none := common_on sp hp hca hcb
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hon
  have hne : j ≠ c := fun h =>
    hna ⟨inc_a, j, hj, by rw [h]; exact hca⟩
  refine ⟨j, c, hne, hp.elig e j hj, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · rw [hx]; exact r_mem hp.toOK hca
  · rw [hx]; exact r_mem hp.toOK hcb

end TC
