import LeanProofs.CubeTiling.Batch1
import LeanProofs.CubeTiling.RoundCost

/-!
# One batch: weights
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Rounding
open scoped Classical

theorem prod_unit_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    ∏ i ∈ s, t i ≤ 1 :=
  (Finset.prod_induction t (fun x => 0 ≤ x ∧ x ≤ 1) (fun _ _ ha hb =>
    ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩ fun i _ => h i).2

theorem one_sub_prod_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    1 - ∏ i ∈ s, t i ≤ ∑ i ∈ s, (1 - t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, t i := Finset.prod_nonneg fun i _ => (h i).1
    have h2 : ∏ i ∈ s, t i ≤ 1 := prod_unit_le s t h
    nlinarith [h a]

namespace Batch

variable {N : ℕ} [NeZero N] {I V : Type} [Fintype I] [Fintype V] {K0 : ℕ} (D : Batch N I V K0)

/-- The value `z` of the variable `i` is permitted. -/
def Perm (Q : Finset (ZMod N)) (X : I → Finset (ZMod N)) (p : I × ZMod N) : Prop :=
  p.2 ∉ X p.1 ∧ (∀ v, D.own v = p.1 → ev (D.x v) p.2 ∈ Q) ∧
    ∀ v u, D.own v = p.1 → D.own u = p.1 → ev (D.x v) p.2 = ev (D.x u) p.2 → v = u

theorem slope_x (v : V) : slope (D.x v).1 ≠ 0 := by
  rcases D.sign v with h | h <;> rw [h] <;> decide

theorem ev_x_inj (v : V) : Function.Injective (ev (D.x v)) := by
  intro z z' h
  unfold ev at h
  rcases D.sign v with g | g <;> rw [g] at h
  · simpa [s7] using h
  · simpa [s5] using h

variable (Q : Finset (ZMod N)) (X : I → Finset (ZMod N))

/-- The number of permitted values. -/
def num (i : I) : ℕ := #(univ.filter fun z => D.Perm Q X (i, z))

theorem num_ge {α ω : ℝ} (hQ : Spread Q α ω (2 * K0)) {K1 : ℕ} (hX : ∀ i, #(X i) ≤ K1) (i : I) :
    α ^ #(univ.filter fun v => D.own v = i) * N - ω * N - (K1 + 12 * K0 ^ 2) ≤ D.num Q X i := by
  let G := univ.filter fun v => D.own v = i
  have hG : ∀ v, v ∈ G ↔ D.own v = i := fun v => by simp [G]
  have hinj : Set.InjOn D.x G := fun v hv u hu h =>
    D.inj v u (((hG v).1 hv).trans ((hG u).1 hu).symm) h
  have h1 := hQ (G.image D.x) (by
    rw [Finset.card_image_of_injOn hinj]; have := D.size i; simp only [G]; omega) (by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_image.1 ha
    exact D.slope_x v)
  rw [Finset.card_image_of_injOn hinj] at h1
  let A := univ.filter fun z => ∀ a ∈ G.image D.x, ev a z ∈ Q
  let B := univ.filter fun z : ZMod N => ∃ q ∈ G ×ˢ G, q.1 ≠ q.2 ∧ ev (D.x q.1) z = ev (D.x q.2) z
  have hB : #B ≤ 12 * K0 ^ 2 := by
    have : B ⊆ (G ×ˢ G).biUnion fun q => univ.filter fun z =>
        q.1 ≠ q.2 ∧ ev (D.x q.1) z = ev (D.x q.2) z := by
      intro z hz
      obtain ⟨q, hq, h⟩ := (mem_filter.1 hz).2
      exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, h⟩⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 12 ?_).trans ?_)
    · rintro ⟨v, u⟩ hq
      obtain ⟨hv, hu⟩ := mem_product.1 hq
      by_cases hvu : v = u
      · simp [hvu]
      · have hne : D.x v ≠ D.x u := fun h => hvu (hinj hv hu h)
        by_cases hs : (D.x v).1 = (D.x u).1
        · refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)))
            (Nat.zero_le _)
          rintro z - ⟨-, h⟩
          simp only [ev, hs] at h
          exact hne (Prod.ext hs (add_left_cancel h))
        · have hsl : slope (D.x v).1 - slope (D.x u).1 ≠ 0 := by
            intro h; apply hs; apply Fin.ext; unfold slope at h; omega
          refine le_trans (Finset.card_le_card ?_)
            ((card_int_mul_eq hsl ((D.x u).2 - (D.x v).2)).trans ?_)
          · intro z hz
            simp only [mem_filter, mem_univ, true_and] at hz ⊢
            have := hz.2
            unfold ev at this
            push_cast; linear_combination this
          · unfold slope
            have := (D.x v).1.isLt; have := (D.x u).1.isLt; omega
    · rw [Finset.card_product]
      have := D.size i
      have : #G ≤ K0 := this
      nlinarith
  have hsub : A ⊆ (univ.filter fun z => D.Perm Q X (i, z)) ∪ (X i ∪ B) := by
    intro z hz
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    refine c1 (mem_filter.2 ⟨mem_univ _, c2, fun v hv => ?_, fun v u hv hu h => ?_⟩)
    · exact (mem_filter.1 hz).2 _ (mem_image_of_mem _ ((hG v).2 hv))
    · by_contra hne
      exact c3 (mem_filter.2 ⟨mem_univ _, (v, u), mem_product.2 ⟨(hG v).2 hv, (hG u).2 hu⟩, hne, h⟩)
  have h2 : #A ≤ D.num Q X i + (K1 + 12 * K0 ^ 2) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl
      ((Finset.card_union_le _ _).trans (add_le_add (hX i) hB))))
  have h3 : (#A : ℝ) ≤ D.num Q X i + (K1 + 12 * K0 ^ 2) := by exact_mod_cast h2
  linarith [(abs_le.1 h1).1]

/-- The permitted pairs. -/
abbrev Edge := {p : I × ZMod N // D.Perm Q X p}

variable {Q X}

/-- The positions used by an edge. -/
def pos (e : D.Edge Q X) : Finset (ZMod N) :=
  (univ.filter fun v => D.own v = e.1.1).image fun v => ev (D.x v) e.1.2

def vert (e : D.Edge Q X) : Finset (I ⊕ ZMod N) := insert (Sum.inl e.1.1) ((D.pos e).image Sum.inr)

theorem inl_vert {e : D.Edge Q X} {i : I} : Sum.inl i ∈ D.vert e ↔ e.1.1 = i := by
  simp [vert, eq_comm]

theorem inr_vert {e : D.Edge Q X} {s : ZMod N} : Sum.inr s ∈ D.vert e ↔ s ∈ D.pos e := by
  simp [vert]

theorem mem_pos {e : D.Edge Q X} {s : ZMod N} :
    s ∈ D.pos e ↔ ∃ v, D.own v = e.1.1 ∧ ev (D.x v) e.1.2 = s := by
  simp [pos]

theorem card_vert (e : D.Edge Q X) : #(D.vert e) ≤ K0 + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact Finset.card_image_le.trans (Finset.card_image_le.trans (D.size _))

/-- Sums over the edges at one variable. -/
theorem sum_edges (F : I × ZMod N → ℝ) :
    ∑ e : D.Edge Q X, F e.1 = ∑ i, ∑ z, if D.Perm Q X (i, z) then F (i, z) else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i z => if D.Perm Q X (i, z) then F (i, z) else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (univ.filter fun p => D.Perm Q X p) (fun p => by simp) F).symm

/-- The first weights: each variable distributes the weight one equally. -/
def w0 (e : D.Edge Q X) : ℝ := 1 / D.num Q X e.1.1

/-- The load of the first weights at a position. -/
def ld (Q : Finset (ZMod N)) (X : I → Finset (ZMod N)) (s : ZMod N) : ℝ :=
  ∑ e : D.Edge Q X, if s ∈ D.pos e then D.w0 e else 0

theorem w0_nonneg (e : D.Edge Q X) : 0 ≤ D.w0 e := by unfold w0; positivity

theorem ld_nonneg (s : ZMod N) : 0 ≤ D.ld Q X s :=
  Finset.sum_nonneg fun e _ => by split_ifs; exacts [D.w0_nonneg e, le_rfl]

/-- The load at `s` is at most the sum over the cells that can be placed at `s`. -/
theorem ld_le (s : ZMod N) : D.ld Q X s ≤ ∑ v, D.g Q v s / D.num Q X (D.own v) := by
  calc _ ≤ ∑ e : D.Edge Q X, ∑ v, if D.own v = e.1.1 ∧ ev (D.x v) e.1.2 = s then D.w0 e else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        have nn : ∀ v, 0 ≤ if D.own v = e.1.1 ∧ ev (D.x v) e.1.2 = s then D.w0 e else 0 := fun v => by
          split_ifs; exacts [D.w0_nonneg e, le_rfl]
        split_ifs with h
        · obtain ⟨v, hv⟩ := D.mem_pos.1 h
          refine le_trans (by rw [if_pos hv]) (Finset.single_le_sum (fun u _ => nn u) (mem_univ v))
        · exact Finset.sum_nonneg fun v _ => nn v
    _ = ∑ v, ∑ e : D.Edge Q X, if D.own v = e.1.1 ∧ ev (D.x v) e.1.2 = s then D.w0 e else 0 :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h : ∃ e : D.Edge Q X, D.own v = e.1.1 ∧ ev (D.x v) e.1.2 = s
        · obtain ⟨e, he1, he2⟩ := h
          rw [Finset.sum_eq_single e]
          · rw [if_pos ⟨he1, he2⟩]
            have hg : D.g Q v s = 1 := by
              unfold g
              rw [if_pos]
              intro a ha
              obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
              rw [← he2, D.ev_cmp]
              exact e.2.2.1 u ((mem_filter.1 hu).2.trans he1)
            rw [hg, w0, he1]
          · intro f _ hf
            refine if_neg fun h => hf (Subtype.ext (Prod.ext (h.1.symm.trans he1) ?_))
            exact D.ev_x_inj v (h.2.trans he2.symm)
          · simp
        · push Not at h
          rw [Finset.sum_eq_zero fun e _ => if_neg fun h' => h e h'.1 h'.2]
          exact div_nonneg (D.g_mem Q v s).1 (Nat.cast_nonneg _)

/-- The reduction factor at a position. -/
def cut (Q : Finset (ZMod N)) (X : I → Finset (ZMod N)) (s : ZMod N) : ℝ := 1 / max 1 (D.ld Q X s)

theorem cut_mem (s : ZMod N) : 0 ≤ D.cut Q X s ∧ D.cut Q X s ≤ 1 := by
  have : 1 ≤ max 1 (D.ld Q X s) := le_max_left _ _
  refine ⟨by unfold cut; positivity, ?_⟩
  unfold cut; rw [div_le_one (by linarith)]; exact this

theorem cut_ld (s : ZMod N) : D.cut Q X s * D.ld Q X s ≤ 1 := by
  have h : 1 ≤ max 1 (D.ld Q X s) := le_max_left _ _
  unfold cut; rw [one_div, inv_mul_le_iff₀ (by linarith), mul_one]; exact le_max_right _ _

theorem ld_cut (s : ZMod N) : (1 - D.cut Q X s) * D.ld Q X s = max (D.ld Q X s - 1) 0 := by
  unfold cut
  rcases le_total (D.ld Q X s) 1 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; simp
  · rw [max_eq_right h, max_eq_left (by linarith)]
    have : D.ld Q X s ≠ 0 := by linarith
    field_simp

/-- The final weights. -/
def w (e : D.Edge Q X) : ℝ := D.w0 e * ∏ s ∈ D.pos e, D.cut Q X s

theorem w_mem (e : D.Edge Q X) : 0 ≤ D.w e ∧ D.w e ≤ D.w0 e := by
  have h1 : 0 ≤ ∏ s ∈ D.pos e, D.cut Q X s := Finset.prod_nonneg fun s _ => (D.cut_mem s).1
  have h2 : ∏ s ∈ D.pos e, D.cut Q X s ≤ 1 :=
    prod_unit_le _ _ D.cut_mem
  exact ⟨mul_nonneg (D.w0_nonneg e) h1, mul_le_of_le_one_right (D.w0_nonneg e) h2⟩

theorem w_le_cut (e : D.Edge Q X) {s : ZMod N} (hs : s ∈ D.pos e) :
    D.w e ≤ D.cut Q X s * D.w0 e := by
  unfold w
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (D.w0_nonneg e)
  rw [← Finset.mul_prod_erase _ _ hs]
  exact mul_le_of_le_one_right (D.cut_mem s).1
    (prod_unit_le _ _ D.cut_mem)

theorem sum_w0 (h : ∀ i, 0 < D.num Q X i) : ∑ e : D.Edge Q X, D.w0 e = Fintype.card I := by
  unfold w0
  rw [D.sum_edges fun p => 1 / (D.num Q X p.1 : ℝ)]
  have : ∀ i, (∑ z, if D.Perm Q X (i, z) then 1 / (D.num Q X i : ℝ) else 0) = 1 := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (0 : ℝ) < D.num Q X i := by exact_mod_cast h i
    change (D.num Q X i : ℝ) * _ = 1
    field_simp
  simp only [this]; simp

theorem w0_var (h : ∀ i, 0 < D.num Q X i) (i : I) :
    ∑ e : D.Edge Q X, (if e.1.1 = i then D.w0 e else 0) = 1 := by
  unfold w0
  rw [D.sum_edges fun p => if p.1 = i then 1 / (D.num Q X p.1 : ℝ) else 0, Finset.sum_eq_single i]
  · simp only [if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (0 : ℝ) < D.num Q X i := by exact_mod_cast h i
    change (D.num Q X i : ℝ) * _ = 1
    field_simp
  · intro j _ hj; simp [hj]
  · simp

/-- The total loss in passing to the final weights. -/
theorem sum_w (h : ∀ i, 0 < D.num Q X i) :
    (Fintype.card I : ℝ) - ∑ s, max (D.ld Q X s - 1) 0 ≤ ∑ e : D.Edge Q X, D.w e := by
  have h1 : ∑ e : D.Edge Q X, (D.w0 e - D.w e) ≤ ∑ s, max (D.ld Q X s - 1) 0 := by
    calc _ ≤ ∑ e : D.Edge Q X, ∑ s, (1 - D.cut Q X s) * (if s ∈ D.pos e then D.w0 e else 0) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h2 := one_sub_prod_le (D.pos e) (D.cut Q X) D.cut_mem
          have h3 : ∑ s, (1 - D.cut Q X s) * (if s ∈ D.pos e then D.w0 e else 0) =
              D.w0 e * ∑ s ∈ D.pos e, (1 - D.cut Q X s) := by
            simp only [mul_ite, mul_zero]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => mul_comm _ _
          rw [h3]
          calc D.w0 e - D.w e = D.w0 e * (1 - ∏ s ∈ D.pos e, D.cut Q X s) := by unfold w; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (D.w0_nonneg e)
      _ = ∑ s, (1 - D.cut Q X s) * D.ld Q X s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => by rw [ld, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun s _ => D.ld_cut s
  rw [Finset.sum_sub_distrib, D.sum_w0 h] at h1
  linarith

theorem load_w (h : ∀ i, 0 < D.num Q X i) (u : I ⊕ ZMod N) :
    load D.vert (D.w (Q := Q) (X := X)) u ≤ 1 := by
  unfold load inc
  rcases u with i | s
  · refine le_trans (Finset.sum_le_sum fun e _ => ?_) (D.w0_var h i).le
    simp only [D.inl_vert]
    split_ifs
    · rw [mul_one]; exact (D.w_mem e).2
    · simp
  · refine le_trans ?_ (D.cut_ld (Q := Q) (X := X) s)
    rw [ld, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [D.inr_vert]
    split_ifs with hs
    · rw [mul_one]; exact D.w_le_cut e hs
    · simp

end Batch
end CubeTiling
