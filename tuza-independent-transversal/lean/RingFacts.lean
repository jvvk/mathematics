import Core
import Partner
import ColourBase
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
theorem tc_other {e : E} {x y z : V} (hx : Inc G x e) (hy : Inc G y e) (hz : Inc G z e)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have := G.loop e
  unfold Inc at *
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with h | h <;> simp_all

theorem tc_three {α : Type} [Fintype α] {P : α → Prop} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : P a) (hb : P b) (hc : P c) :
    3 ≤ num P := by
  have h : ({a, b, c} : Finset α) ⊆ univ.filter P := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have h2 := Finset.card_le_card h
  rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at h2
  exact h2

variable [Fintype E] [Fintype C]

omit [Fintype C] in
theorem tc_marks3 {S : Finset V} {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ma : Mark G p a) (mb : Mark G p b) (mc : Mark G p c) : 3 ≤ marks G p S := by
  have h : ({a, b, c} : Finset V) ⊆ S.filter (Mark G p) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [ha, hb, hc, ma, mb, mc]
  have h2 := Finset.card_le_card h
  rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at h2
  exact h2

theorem b_bound (sp : Sparse G) (hp : Best G p) (loc : Local G) (x : V) : degB G p x ≤ 2 := by
  rcases Nat.eq_zero_or_pos (degB G p x) with h | h
  · omega
  · obtain ⟨e, he⟩ := num_pos.mp h
    have h1 := b_pos sp hp he
    have h2 := db_sum sp hp loc x h1
    omega

omit [Fintype C] in
theorem tc_deg2 {S : Finset V} (hs : RingSet G p S) {x : V} (hx : x ∈ S) : 2 ≤ degB G p x := by
  obtain ⟨y, hy, z, hz, l1, l2, hne⟩ := get_two (hs.2 x hx)
  obtain ⟨e1, b1, i1, j1, n1⟩ := l1
  obtain ⟨e2, b2, i2, j2, n2⟩ := l2
  by_contra h
  have h1 : num (BI G p x) ≤ 1 := by unfold degB at h; omega
  have := num_one h1 (x := e1) (y := e2) ⟨i1, b1⟩ ⟨i2, b2⟩
  subst this
  exact hne (tc_other i1 j1 j2 n1 n2)

theorem closed (sp : Sparse G) (hp : Best G p) (loc : Local G) {S : Finset V}
    (hs : RingSet G p S) {x y} (hx : x ∈ S) (hxy : link G p x y) : y ∈ S := by
  obtain ⟨y1, h1, z1, h2, l1, l2, hne⟩ := get_two (hs.2 x hx)
  obtain ⟨e1, b1, i1, j1, n1⟩ := l1
  obtain ⟨e2, b2, i2, j2, n2⟩ := l2
  obtain ⟨e, b, i, j, n⟩ := hxy
  by_cases c1 : e = e1
  · subst c1
    rw [tc_other i j j1 n n1]; exact h1
  by_cases c2 : e = e2
  · subst c2
    rw [tc_other i j j2 n n2]; exact h2
  have e12 : e1 ≠ e2 := by
    intro h; subst h
    exact hne (tc_other i1 j1 j2 n1 n2)
  have h3 := tc_three (P := BI G p x) c1 c2 e12 ⟨i, b⟩ ⟨i1, b1⟩ ⟨i2, b2⟩
  have h4 := b_bound sp hp loc x
  unfold degB at h4
  omega

theorem tc_markedlink (sp : Sparse G) (hp : Best G p) (loc : Local G) {S : Finset V}
    (hs : RingSet G p S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (l : link G p x y) :
    Mark G p x ∨ Mark G p y := by
  obtain ⟨e, hB, hx', hy', hne⟩ := l
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact absurd rfl hne
  · exact marked_edge sp hp loc hB (tc_deg2 hs hx) (tc_deg2 hs hy)
  · exact (marked_edge sp hp loc hB (tc_deg2 hs hy) (tc_deg2 hs hx)).symm
  · exact absurd rfl hne

theorem tc_both (sp : Sparse G) (hp : Best G p) (loc : Local G) {S : Finset V}
    (hs : RingSet G p S) (hm : marks G p S < 3) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (l : link G p x y) (mx : Mark G p x) (my : Mark G p y) : False := by
  obtain ⟨e, hB, hxe, hye, nxy⟩ := l
  have l := (⟨e, hB, hxe, hye, nxy⟩ : link G p x y)
  obtain ⟨y1, h1, z1, h2, l1, l2, hne⟩ := get_two (hs.2 x hx)
  have hz : ∃ z ∈ S, link G p x z ∧ z ≠ y := by
    by_cases hy1 : y1 = y
    · exact ⟨z1, h2, l2, fun h => hne (hy1.trans h.symm)⟩
    · exact ⟨y1, h1, l1, hy1⟩
  obtain ⟨z, hzS, lxz, nzy⟩ := hz
  obtain ⟨g, _, hxg, hzg, nxz⟩ := lxz
  have lxz : link G p x z := ⟨g, by assumption, hxg, hzg, nxz⟩
  have mz : ¬ Mark G p z := by
    intro mz
    have := tc_marks3 hx hy hzS nxy nxz (Ne.symm nzy) mx my mz
    omega
  have only : ∀ w, w ∈ S → Mark G p w → w = x ∨ w = y := by
    intro w hw mw
    by_contra h
    rw [not_or] at h
    have := tc_marks3 hx hy hw nxy (fun e => h.1 e.symm) (fun e => h.2 e.symm) mx my mw
    omega
  obtain ⟨u, hu, v, hv, lu, lv, huv⟩ := get_two (hs.2 z hzS)
  have mu : Mark G p u := by
    rcases tc_markedlink sp hp loc hs hzS hu lu with h | h
    · exact absurd h mz
    · exact h
  have mv : Mark G p v := by
    rcases tc_markedlink sp hp loc hs hzS hv lv with h | h
    · exact absurd h mz
    · exact h
  have ou := only u hu mu
  have ov := only v hv mv
  have lzy : link G p z y := by
    rcases ou with h | h <;> rcases ov with h' | h'
    · exact absurd (h.trans h'.symm) huv
    · rw [h'] at lv; exact lv
    · rw [h] at lu; exact lu
    · exact absurd (h.trans h'.symm) huv
  obtain ⟨f, _, hzf, hyf, _⟩ := lzy
  have gne : g ≠ e := by
    intro h; subst h
    exact nzy (tc_other hxg hye hzg nxy nxz).symm
  have fne : f ≠ e := by
    intro h; subst h
    exact nzy (tc_other hxe hye hzf nxy nxz).symm
  exact sp e x y hxe hye nxy g f gne fne hxg hyf ⟨z, hzg, hzf⟩

theorem few_marks (sp : Sparse G) (hp : Best G p) (loc : Local G) {S : Finset V}
    (hs : RingSet G p S) (hm : marks G p S < 3) : ∃ c, Proper G p S c := by
  refine ⟨fun x => decide (Mark G p x), ?_⟩
  intro x hx y hy l
  by_cases mx : Mark G p x <;> by_cases my : Mark G p y
  · exact absurd (tc_both sp hp loc hs hm hx hy l mx my) id
  · simp [mx, my]
  · simp [mx, my]
  · exfalso
    rcases tc_markedlink sp hp loc hs hx hy l with h | h <;> contradiction

end TC
