import LeanProofs.CubeTiling.Order3

/-!
# Few comparisons are equal (Section 11.3)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

/-- The number of children. -/
def chi (p : V → Option V) (a : V) : ℕ := #(univ.filter fun z => p z = some a)

/-- The number of descendants of the edges with the variable of `a`. -/
def below (p : V → Option V) (ax : V → I) (a : V) : ℕ :=
  ∑ y ∈ univ.filter (fun y => ax y = ax a), #(desc p y)

/-- The last ancestor in `S`. -/
def IsLast (p : V → Option V) (S : Finset V) (a v : V) : Prop :=
  Le p a v ∧ a ∈ S ∧ ∀ z, Le p a z → Le p z v → z ≠ a → z ∉ S

/-- The pairs of cells that lie below two pairs of opposite cells. -/
def cross (p : V → Option V) (opp : V → V) (S : Finset V) : Finset (V × V) :=
  univ.filter fun q => ∃ a z, IsLast p S a q.1 ∧ z ∉ S ∧ opp z ∉ S ∧ Le p z q.1 ∧ Le p (opp a) q.2 ∧
    Le p (opp z) q.2

namespace Axes
variable {p : V → Option V} {o : V} {opp : V → V} {ax : V → I} {e : W → V} {c : W → I → ℤ}
  (X : Axes p o opp ax e c) {S : Finset V} {K : ℕ}
include X

theorem coef_ne {w : W} {i : I} (h : c w i ≠ 0) : ∃ y, ax y = i ∧ Le p y (e w) := by
  by_contra hcon
  push Not at hcon
  exact h ((X.mem (univ.erase i) w).2 (fun z hz => by
    simpa using fun h' => hcon z h' hz) i (by simp))

/-- All cells of a component of the tree without `S` lie in one small set. -/
theorem comp (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) (u : V) :
    ∃ F : Finset V, #F ≤ K ∧ ∀ t, t ∉ S → Le p t u → desc p t ⊆ F := by
  by_cases h : ∃ t, t ∉ S ∧ Le p t u
  · obtain ⟨t1, h1⟩ := h
    obtain ⟨t0, ht0, hmin⟩ := (univ.filter fun t => t ∉ S ∧ Le p t u).exists_min_image (dep p)
      ⟨t1, by simpa using h1⟩
    simp only [mem_filter, mem_univ, true_and] at ht0 hmin
    refine ⟨desc p t0, hK t0 ht0.1, fun t g1 g2 => ?_⟩
    have h2 : Le p t0 t := by
      rcases ht0.2.total g2 with h | h
      · exact h
      · by_cases e : t = t0
        · rw [e]; exact Le.refl _
        · exact absurd (dep_lt X.tree h e) (not_lt.2 (hmin t ⟨g1, g2⟩))
    intro w hw
    simp only [desc, mem_filter, mem_univ, true_and] at hw ⊢
    exact h2.trans hw
  · push Not at h
    exact ⟨∅, by simp, fun t g1 g2 => absurd g2 (h t g1)⟩

variable (hopp : IsPairing opp) (oS : o ∈ S) (hK : ∀ v, v ∉ S → #(desc p v) ≤ K)
include hK

/-- Comparisons with sign `1` that equal a given one. -/
theorem eq_plus {CG : Finset (W × W)} {s : W × W → ℤ} (hCG : ∀ q ∈ CG, Compar p opp S ax e s q)
    (hinj : Function.Injective c) (q : W × W) (hq : q.1 ≠ q.2) (hs : s q = 1) :
    #(CG.filter fun q' => s q' = 1 ∧ frm c s q = frm c s q') ≤ 6 * K ^ 2 := by
  have h1 : c q.2 ≠ c q.1 := fun h => hq (hinj h).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
  choose F hF1 hF2 using X.comp hK
  have he2 : Function.Injective fun q : W × W => (e q.1, e q.2) := fun q q' h =>
    Prod.ext (X.inj (Prod.ext_iff.1 h).1) (X.inj (Prod.ext_iff.1 h).2)
  rw [← Finset.card_image_of_injective _ he2]
  have hsub : (CG.filter fun q' => s q' = 1 ∧ frm c s q = frm c s q').image (fun q => (e q.1, e q.2)) ⊆
      (univ.filter fun y => ax y = i).biUnion fun y => F y ×ˢ F y := by
    intro r hr
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hr
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hq'
    obtain ⟨-, z, z', a1, -, a3, a4, -, a6⟩ := hCG q' h2
    have hz : z = z' := by
      rcases a6 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [h3] at h; norm_num at h
    subst hz
    have h5 : c q'.2 i ≠ c q'.1 i := by
      have := congrFun h4 i
      simp only [frm, hs, h3, one_mul] at this
      intro h; rw [h, sub_self] at this; exact hi (by omega)
    obtain ⟨y, hy, hsep⟩ := X.ne i _ _ h5
    have hzy : Le p z y := by
      have hyz : ¬ Le p y z := fun h => hsep ⟨fun _ => h.trans a3, fun _ => h.trans a4⟩
      by_cases g : Le p y (e q'.2)
      · exact (a4.total g).resolve_right hyz
      · have g' : Le p y (e q'.1) := by_contra fun g' => hsep ⟨fun h => absurd h g, fun h => absurd h g'⟩
        exact (a3.total g').resolve_right hyz
    have h6 := hF2 y z a1 hzy
    exact mem_biUnion.2 ⟨y, by simp [hy], mem_product.2 ⟨h6 (by simp [desc, a3]), h6 (by simp [desc, a4])⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ (K ^ 2) fun y _ => ?_).trans
    (Nat.mul_le_mul_right _ (X.heads i)))
  rw [Finset.card_product, pow_two]; exact Nat.mul_le_mul (hF1 y) (hF1 y)

include hopp in
/-- Comparisons with sign `-1` that contain a given cell. -/
theorem minus_card {CG : Finset (W × W)} {s : W × W → ℤ} (hCG : ∀ q ∈ CG, Compar p opp S ax e s q)
    (v : V) : #(CG.filter fun q => s q = -1 ∧ e q.1 = v) ≤ K ^ 2 ∧
      #(CG.filter fun q => s q = -1 ∧ e q.2 = v) ≤ K ^ 2 := by
  obtain ⟨F, hF1, hF2⟩ := X.comp hK v
  have he2 : Function.Injective fun q : W × W => (e q.1, e q.2) := fun q q' h =>
    Prod.ext (X.inj (Prod.ext_iff.1 h).1) (X.inj (Prod.ext_iff.1 h).2)
  let B : Finset V := (F.filter fun z => opp z ∉ S).biUnion fun z => desc p (opp z)
  have hB : #B ≤ K ^ 2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ K fun z hz => hK _ (mem_filter.1 hz).2).trans ?_
    rw [pow_two]; exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hF1)
  constructor
  · refine le_trans ?_ hB
    rw [← Finset.card_image_of_injective _ he2]
    refine (Finset.card_le_card (t := B.image fun u => (v, u)) fun r hr => ?_).trans Finset.card_image_le
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    obtain ⟨-, z, z', a1, a2, a3, a4, -, a6⟩ := hCG q h1
    have hz : z' = opp z := by
      rcases a6 with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h2] at h; norm_num at h
      · exact h
    subst hz
    rw [h3] at a3
    refine mem_image.2 ⟨e q.2, mem_biUnion.2 ⟨z, mem_filter.2 ⟨hF2 z a1 a3 (by simp [desc, Le.refl]), a2⟩,
      by simp [desc, a4]⟩, by rw [h3]⟩
  · refine le_trans ?_ hB
    rw [← Finset.card_image_of_injective _ he2]
    refine (Finset.card_le_card (t := B.image fun u => (u, v)) fun r hr => ?_).trans Finset.card_image_le
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    obtain ⟨-, z, z', a1, a2, a3, a4, -, a6⟩ := hCG q h1
    have hz : z = opp z' := by
      rcases a6 with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h2] at h; norm_num at h
      · rw [h, hopp.invol]
    subst hz
    rw [h3] at a4
    refine mem_image.2 ⟨e q.1, mem_biUnion.2 ⟨z', mem_filter.2 ⟨hF2 z' a2 a4 (by simp [desc, Le.refl]), a1⟩,
      by simp [desc, a3]⟩, by rw [h3]⟩

include hopp oS in
/-- **Few comparisons are equal.** -/
theorem few_eq (hup : ∀ u v, Le p u v → v ∈ S → u ∈ S) {CG : Finset (W × W)} {s : W × W → ℤ} (hCG : ∀ q ∈ CG, Compar p opp S ax e s q)
    (hinj : Function.Injective c) (hroot : ∀ w, c w (ax o) = 1)
    (hcan : ∀ a v u, a ≠ o → ¬ Le p (opp a) a → Le p a (e v) → c v (ax a) + c u (ax a) = 0 →
      Le p (opp a) (e u))
    {B1 B2 B3 : ℕ} (h1 : ∑ a ∈ S, chi p a * below p ax a ≤ B1)
    (h2 : ∑ a ∈ S.filter (fun a => a = o ∨ Le p (opp a) a), chi p a ≤ B2)
    (h3 : #(cross p opp S) ≤ B3) :
    #(univ.filter fun q : CG × CG => dd c s CG q = 0) ≤
      #CG * (6 * K ^ 2) + 2 * K ^ 5 * B1 + (K ^ 3 * B2 + B3) * #CG := by
  have hlast : ∀ v, ∃ a, IsLast p S a v := fun v => by
    obtain ⟨t, g1, g2, g3⟩ := X.tree.deepest (fun z => z ∈ S) v ⟨o, X.tree.root_le _, oS⟩
    exact ⟨t, g1, g2, g3⟩
  choose l hl using hlast
  have he2 : Function.Injective fun q : W × W => (e q.1, e q.2) := fun q q' h =>
    Prod.ext (X.inj (Prod.ext_iff.1 h).1) (X.inj (Prod.ext_iff.1 h).2)
  have hsgn : ∀ q ∈ CG, s q = 1 ∨ s q = -1 := fun q hq => by
    obtain ⟨-, z, z', -, -, -, -, -, h⟩ := hCG q hq
    exact h.imp And.left And.left
  -- cells whose last ancestor in `S` is `a`
  have hfib : ∀ a ∈ S, #(univ.filter fun v => v ∉ S ∧ l v = a) ≤ K * chi p a := by
    intro a _
    have : (univ.filter fun v => v ∉ S ∧ l v = a) ⊆
        (univ.filter fun z => p z = some a ∧ z ∉ S).biUnion (desc p) := by
      intro v hv
      obtain ⟨-, g1, g2⟩ := mem_filter.1 hv
      obtain ⟨g3, g4, g5⟩ := hl v
      rw [g2] at g3 g4 g5
      obtain ⟨z, g6, g7⟩ := g3.child fun h => g1 (h ▸ g4)
      exact mem_biUnion.2 ⟨z, by simp [g6, g5 z (Le.parent g6) g7 (X.tree.ne_parent g6).symm],
        by simp [desc, g7]⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ K fun z hz =>
      hK z (mem_filter.1 hz).2.2).trans ?_)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1)
  -- the bad comparisons
  let bad : W × W → Prop := fun q => s q = -1 ∧ ((l (e q.1) = o ∨ Le p (opp (l (e q.1))) (l (e q.1))) ∨
    (e q.1, e q.2) ∈ cross p opp S)
  have hnS : ∀ q ∈ CG, e q.1 ∉ S := fun q hq hS => by
    obtain ⟨-, z, z', a1, -, a3, -⟩ := hCG q hq
    exact a1 (hup _ _ a3 hS)
  have hfr : ∀ q q', frm c s q = frm c s q' → s q = s q' := fun q q' h => by
    have := congrFun h (ax o)
    simp only [frm, hroot, mul_one] at this; omega
  have hper : ∀ q ∈ CG, #(CG.filter fun q' => frm c s q = frm c s q') ≤ 6 * K ^ 2 +
      (if s q = -1 then 2 * K ^ 2 * below p ax (l (e q.1)) else 0) + if bad q then #CG else 0 := by
    intro q hq
    rcases hsgn q hq with hs | hs
    · have := X.eq_plus hK hCG hinj q (hCG q hq).1 hs
      refine le_trans (Finset.card_le_card fun q' hq' => ?_) (this.trans (by omega))
      obtain ⟨g1, g2⟩ := mem_filter.1 hq'
      exact mem_filter.2 ⟨g1, by rw [← hfr _ _ g2, hs], g2⟩
    by_cases hb : bad q
    · rw [if_pos hb]
      have := Finset.card_filter_le CG fun q' => frm c s q = frm c s q'
      omega
    rw [if_pos hs, if_neg hb]
    simp only [bad, hs, true_and, not_or] at hb
    obtain ⟨⟨b1, b2⟩, b3⟩ := hb
    obtain ⟨g3, g4, g5⟩ := hl (e q.1)
    have hne : frm c s q (ax (l (e q.1))) ≠ 0 := by
      intro h
      simp only [frm, hs] at h
      refine b3 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      obtain ⟨-, z, z', a1, a2, a3, a4, -, a6⟩ := hCG q hq
      have hz : z' = opp z := by
        rcases a6 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hs] at h; norm_num at h
        · exact h
      subst hz
      exact ⟨_, z, hl _, a1, a2, a3, hcan _ q.1 q.2 b1 b2 g3 (by linarith), a4⟩
    have hsub : (CG.filter fun q' => frm c s q = frm c s q') ⊆
        (univ.filter fun y => ax y = ax (l (e q.1))).biUnion fun y => (desc p y).biUnion fun v =>
          (CG.filter fun q => s q = -1 ∧ e q.1 = v) ∪ (CG.filter fun q => s q = -1 ∧ e q.2 = v) := by
      intro q' hq'
      obtain ⟨k1, k2⟩ := mem_filter.1 hq'
      have hs' : s q' = -1 := by rw [← hfr _ _ k2, hs]
      rw [k2] at hne
      simp only [frm, hs'] at hne
      have : c q'.1 (ax (l (e q.1))) ≠ 0 ∨ c q'.2 (ax (l (e q.1))) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [hcon.1, hcon.2] at hne; exact hne (by norm_num)
      rcases this with h | h
      · obtain ⟨y, hy, hle⟩ := X.coef_ne h
        exact mem_biUnion.2 ⟨y, by simp [hy], mem_biUnion.2 ⟨e q'.1, by simp [desc, hle],
          mem_union_left _ (mem_filter.2 ⟨k1, hs', rfl⟩)⟩⟩
      · obtain ⟨y, hy, hle⟩ := X.coef_ne h
        exact mem_biUnion.2 ⟨y, by simp [hy], mem_biUnion.2 ⟨e q'.2, by simp [desc, hle],
          mem_union_right _ (mem_filter.2 ⟨k1, hs', rfl⟩)⟩⟩
    have h5 : #(CG.filter fun q' => frm c s q = frm c s q') ≤ 2 * K ^ 2 * below p ax (l (e q.1)) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      rw [below, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Nat.mul_comm]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ => (Finset.card_union_le _ _).trans ?_
      have := X.minus_card hopp hK hCG v
      omega
    omega
  have hfibc : ∀ f : V → ℕ, ∑ q ∈ CG.filter (fun q => s q = -1), f (l (e q.1)) ≤
      K ^ 3 * ∑ a ∈ S, chi p a * f a := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (t := univ.filter fun v => v ∉ S) (g := fun q => e q.1)
      (fun q hq => by simpa using hnS q (mem_filter.1 hq).1)]
    have g1 : ∀ v ∈ univ.filter (fun v => v ∉ S),
        ∑ q ∈ (CG.filter fun q => s q = -1).filter (fun q => e q.1 = v), f (l (e q.1)) ≤
          K ^ 2 * f (l v) := by
      intro v _
      rw [Finset.sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2], Finset.sum_const, smul_eq_mul,
        Finset.filter_filter]
      exact Nat.mul_le_mul_right _ (X.minus_card hopp hK hCG v).1
    refine (Finset.sum_le_sum g1).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := l) (fun v _ => (hl v).2.1), Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], Finset.sum_const, smul_eq_mul,
      Finset.filter_filter]
    calc _ ≤ K * chi p a * (K ^ 2 * f a) := Nat.mul_le_mul_right _ (hfib a ha)
      _ = _ := by ring
  have hbad : #(CG.filter bad) ≤ K ^ 3 * B2 + B3 := by
    have g1 : CG.filter bad ⊆ ((CG.filter fun q => s q = -1).filter fun q => l (e q.1) = o ∨
        Le p (opp (l (e q.1))) (l (e q.1))) ∪
        CG.filter fun q => (e q.1, e q.2) ∈ cross p opp S := by
      intro q hq
      obtain ⟨k1, k2, k3⟩ := mem_filter.1 hq
      rcases k3 with k3 | k3
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨k1, k2⟩, k3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨k1, k3⟩)
    refine (Finset.card_le_card g1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · rw [Finset.card_filter]
      refine (hfibc fun a => if a = o ∨ Le p (opp a) a then 1 else 0).trans (Nat.mul_le_mul_left _ ?_)
      refine le_trans (le_of_eq ?_) h2
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    · refine le_trans ?_ h3
      rw [← Finset.card_image_of_injective _ he2]
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
      exact (mem_filter.1 hq).2
  have hcount : #(univ.filter fun q : CG × CG => dd c s CG q = 0) ≤
      ∑ q ∈ CG, #(CG.filter fun q' => frm c s q = frm c s q') := by
    have hi : Function.Injective fun q : CG × CG => ((q.1 : W × W), (q.2 : W × W)) := fun q q' h =>
      Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Subtype.ext (Prod.ext_iff.1 h).2)
    rw [← Finset.card_image_of_injective _ hi]
    refine (Finset.card_le_card (t := CG.biUnion fun q => (CG.filter fun q' =>
      frm c s q = frm c s q').image fun q' => (q, q')) fun r hr => ?_).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le))
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    exact mem_biUnion.2 ⟨q.1, q.1.2, mem_image.2 ⟨q.2, mem_filter.2 ⟨q.2.2,
      sub_eq_zero.1 (mem_filter.1 hq).2⟩, rfl⟩⟩
  refine hcount.trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  have g1 := Nat.mul_le_mul_left (2 * K ^ 2) ((hfibc (below p ax)).trans (Nat.mul_le_mul_left _ h1))
  have g2 := Nat.mul_le_mul_right #CG hbad
  have g3 : 2 * K ^ 2 * (K ^ 3 * B1) = 2 * K ^ 5 * B1 := by ring
  exact Nat.add_le_add (Nat.add_le_add le_rfl (g1.trans g3.le)) g2

end Axes
end CubeTiling
