import Core
import Degree
import Switch
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E] [Fintype C]

private theorem hit_of (sp : Sparse G) (hp : Best G p) (loc : Local G) {x : V}
    (hb : 2 ≤ degB G p x) (hpos : 0 < degD G p x) {f : E} (hf : A G p x f) :
    Hit G p x f := by
  have h1 : num (A G p x) ≤ 1 := by
    have := degree_sum sp hp loc x hpos
    omega
  obtain ⟨f', hf'⟩ := a_hit hp.toOK hf
  have := num_one h1 (hit_a sp hp hf') hf
  subst this
  exact hf'

omit [Fintype C] in
private theorem uniq_aux (_hp : Best G p) {x : V} {f : E} (hxf : Hit G p x f)
    (hn : ¬ Mark G p x) (h1 : degD G p x ≤ 1) :
    ∀ d, D G p d → Meet G d f → d = f := by
  intro d hd hm
  obtain ⟨z, hzd, hzf⟩ := hm
  have hz : degD G p z ≤ 1 := by
    by_cases hzx : z = x
    · subst hzx; exact h1
    · by_contra hc
      apply hn
      exact ⟨f, z, hxf, hzf, fun h => hzx h.symm, by unfold Heavy; omega⟩
  exact num_one (P := Hit G p z) hz ⟨hzd, hd⟩ ⟨hzf, hxf.2⟩

theorem marked_edge (sp : Sparse G) (hp : Best G p) (loc : Local G) {e : E} (h : B G p e)
    (ha : 2 ≤ degB G p (G.a e)) (hb : 2 ≤ degB G p (G.b e)) :
    Mark G p (G.a e) ∨ Mark G p (G.b e) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hna, hnb⟩ := hcon
  have pa : 0 < degD G p (G.a e) := b_pos sp hp (x := G.a e) (e := e) ⟨Or.inl rfl, h⟩
  have pb : 0 < degD G p (G.b e) := b_pos sp hp (x := G.b e) (e := e) ⟨Or.inr rfl, h⟩
  have da := db_sum sp hp loc (G.a e) pa
  have db := db_sum sp hp loc (G.b e) pb
  obtain ⟨f, hAf, g, hAg, hfg'⟩ := b_info sp hp h
  have hHf := hit_of sp hp loc ha pa hAf
  have hHg := hit_of sp hp loc hb pb hAg
  have hfe : f ≠ e := by
    intro hh; subst hh; exact h.2.1 hAf
  have hge : g ≠ e := by
    intro hh; subst hh; exact h.2.2 hAg
  have hfg : f ≠ g := by
    intro hh
    subst hh
    exact sp e (G.a e) (G.b e) (Or.inl rfl) (Or.inr rfl) (G.loop e) f f hfe hfe
      hAf.1 hAg.1 ⟨G.a f, Or.inl rfl, Or.inl rfl⟩
  have he : ¬ D G p e := by
    intro hd
    exact h.2.1 (hit_a sp hp (x := G.a e) ⟨Or.inl rfl, hd⟩)
  obtain ⟨i, pfi, _⟩ := hAf.2
  have pgi : p g = some i := by rw [← hfg']; exact pfi
  have uf := uniq_aux hp hHf hna (by omega)
  have ug := uniq_aux hp hHg hnb (by omega)
  exact switch_impossible hp hHf.2 hHg.2 he hfg pfi pgi hAf.1 hAg.1 uf ug

end TC
