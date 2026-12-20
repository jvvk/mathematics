import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
open LinearMap Module Submodule

namespace Genus
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]

/-- Vanishing on all subfamilies of size at most four detects zero. -/
def Four (Z : Finset ι → Submodule ℚ V) : Prop :=
  ∀ B : LinearMap.BilinForm ℚ V, B.IsAlt →
  (∀ s : Finset ι, s.card ≤ 4 → ∀ x ∈ Z s, ∀ y ∈ Z s, B x y = 0) →
  ∀ x y, B x y = 0

variable {B : LinearMap.BilinForm ℚ V} {U : Submodule ℚ V}

theorem enlarge (alt : B.IsAlt) (nd : Disjoint U (B.orthogonal U))
    {x y : V} (hx : x ∈ B.orthogonal U) (hy : y ∈ B.orthogonal U)
    (nz : B x y ≠ 0) :
    let W := U ⊔ ℚ ∙ x ⊔ ℚ ∙ y
    Disjoint W (B.orthogonal W) ∧ U < U ⊔ ℚ ∙ x ∧ U ⊔ ℚ ∙ x < W := by
  have ny : B y x ≠ 0 := by rw [← alt.neg_eq]; exact neg_ne_zero.mpr nz
  have kill : ∀ z ∈ U ⊔ ℚ ∙ x, B z x = 0 := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
    simp [map_add, map_smul, LinearMap.BilinForm.mem_orthogonal_iff.mp hx u hu, alt x]
  let W := U ⊔ ℚ ∙ x ⊔ ℚ ∙ y
  have mx : x ∈ U ⊔ ℚ ∙ x := mem_sup_right (mem_span_singleton_self x)
  have my : y ∈ W := mem_sup_right (mem_span_singleton_self y)
  refine ⟨?_,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge le_sup_left ?_⟩
  · apply Submodule.disjoint_def.mpr
    intro z hz h
    have he := LinearMap.BilinForm.mem_orthogonal_iff.mp h
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
    have bx := he x (mem_sup_left mx)
    have xu : B x u = 0 := by rw [← alt.neg_eq, kill u hu, neg_zero]
    simp [xu, nz] at bx
    subst b
    simp only [zero_smul, add_zero] at he ⊢
    obtain ⟨w,hw,v,hv,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
    have ay := he y my
    have yw : B y w = 0 := by
      rw [← alt.neg_eq, LinearMap.BilinForm.mem_orthogonal_iff.mp hy w hw, neg_zero]
    simp [yw, ny] at ay
    subst a
    simp only [zero_smul, add_zero] at he ⊢
    exact Submodule.disjoint_def.mp nd w hw (LinearMap.BilinForm.mem_orthogonal_iff.mpr
      (fun v hv => he v (mem_sup_left (mem_sup_left hv))))
  · intro le
    exact nz (LinearMap.BilinForm.mem_orthogonal_iff.mp hy x (le mx))
  · intro le
    exact ny (kill y (le my))

variable [FiniteDimensional ℚ V]

theorem grow [DecidableEq ι] {Z : Finset ι → Submodule ℚ V}
    (mono : Monotone Z) (four : Four Z) (alt : B.IsAlt)
    (h : ℕ) (rank : 2*h ≤ finrank ℚ (LinearMap.range B)) :
    ∃ s : Finset ι, s.card ≤ 4*h ∧ ∃ U : Submodule ℚ V, U ≤ Z s ∧
       Disjoint U (B.orthogonal U) ∧ 2*h ≤ finrank ℚ U := by
  induction h with
  | zero => exact ⟨∅,by simp,⊥,bot_le,disjoint_bot_left,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,U,hU,nd,d⟩ := ih (by omega)
    by_cases done : 2*(n+1) ≤ finrank ℚ U
    · exact ⟨s,by omega,U,hU,nd,done⟩
    have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint alt.isRefl).mpr nd
    let p := (B.orthogonal U).projection U c.symm
    have pm (v : V) : p v ∈ B.orthogonal U := projection_apply_mem c.symm v
    have rem (v : V) : v - p v ∈ U := sub_projection_mem c.symm v
    have exists_pair : ∃ t : Finset ι, t.card ≤ 4 ∧
        ∃ a ∈ Z t, ∃ b ∈ Z t, B (p a) (p b) ≠ 0 := by
      by_contra! none
      have zero := four (B.comp p p) (fun v => alt (p v)) none
      have sub : B.orthogonal U ≤ LinearMap.ker B := by
        intro v hv
        apply LinearMap.mem_ker.mpr
        ext w
        change B v w = 0
        have eq : p v = v := by
          have t := Submodule.disjoint_def.mp nd _ (rem v) ((B.orthogonal U).sub_mem hv (pm v))
          exact (sub_eq_zero.mp t).symm
        have vw : B v (p w) = 0 := by
          have z : B (p v) (p w) = 0 := zero v w
          rwa [eq] at z
        have q := LinearMap.BilinForm.mem_orthogonal_iff.mp hv _ (rem w)
        rw [map_sub, LinearMap.sub_apply, ← alt.neg_eq v w, ← alt.neg_eq v (p w), vw] at q
        simpa using q
      have k := Submodule.finrank_mono sub
      have l := B.finrank_range_add_finrank_ker
      have j := Submodule.finrank_add_eq_of_isCompl c
      omega
    obtain ⟨t,ht,a,ha,b,hb,hab⟩ := exists_pair
    obtain ⟨nw,l,r⟩ := enlarge alt nd (pm a) (pm b) hab
    have u : U ≤ Z (s ∪ t) := hU.trans (mono Finset.subset_union_left)
    have incl (v : V) (hv : v ∈ Z t) : ℚ ∙ p v ≤ Z (s ∪ t) := by
      apply (span_singleton_le_iff_mem _ _).mpr
      have m := (Z (s ∪ t)).sub_mem (mono Finset.subset_union_right hv) (u (rem v))
      simpa using m
    refine ⟨s ∪ t,?_,_,sup_le (sup_le u (incl a ha)) (incl b hb),nw,?_⟩
    · have := Finset.card_union_le s t
      omega
    · have l' := finrank_lt_finrank_of_lt l
      have r' := finrank_lt_finrank_of_lt r
      omega

theorem rank_witness {Z : Finset ι → Submodule ℚ V}
    (mono : Monotone Z) (four : Four Z) (alt : B.IsAlt)
    (h : ℕ) (rank : 2*h ≤ finrank ℚ (LinearMap.range B)) :
    ∃ s : Finset ι, s.card ≤ 4*h ∧
       2*h ≤ finrank ℚ (LinearMap.range (B.restrict (Z s))) := by
  classical
  obtain ⟨s,hs,U,hU,nd,d⟩ := grow mono four alt h rank
  let f := LinearMap.comp (B.restrict (Z s)) (Submodule.inclusion hU)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    apply Subtype.ext
    apply Submodule.disjoint_def.mp nd x x.property
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have e : B x y = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨y,hU hy⟩ : Z s)
    rw [← alt.neg_eq, e, neg_zero]
  refine ⟨s,hs,d.trans ?_⟩
  rw [← LinearMap.finrank_range_of_inj inj]
  exact finrank_mono (LinearMap.range_comp_le_range _ _)

end Genus
