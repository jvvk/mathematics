import Euler
namespace Genus
open Module LinearMap Submodule

/-- Division by two in the Euler formula is exact. -/
theorem rank_even (n : ℕ) : ∀ {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V), B.IsAlt →
    finrank ℚ (LinearMap.range B) = n → Even n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ B alt eq
    by_cases z : ∀ x y, B x y = 0
    · have em : B = 0 := LinearMap.ext (fun x => LinearMap.ext (z x))
      have hr : LinearMap.range B = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨x,rfl⟩
        rw [em]; exact zero_mem _
      rw [hr, finrank_bot] at eq
      rw [← eq]
      exact ⟨0,rfl⟩
    push Not at z
    obtain ⟨x,y,nz⟩ := z
    have orth : ∀ a, a ∈ B.orthogonal ⊥ := by
      intro a; apply LinearMap.BilinForm.mem_orthogonal_iff.mpr; simp
    have aug := enlarge alt (U:=⊥) disjoint_bot_left (orth x) (orth y) nz
    simp only [bot_sup_eq] at aug
    let U := ℚ ∙ x ⊔ ℚ ∙ y
    have u : finrank ℚ U = 2 := by
      have a : x ≠ 0 := by intro e; simp [e] at nz
      have b : y ≠ 0 := by intro e; simp [e] at nz
      have low := Submodule.finrank_lt_finrank_of_lt aug.2.2
      have high := Submodule.finrank_sup_add_finrank_inf_eq (ℚ ∙ x) (ℚ ∙ y)
      rw [finrank_span_singleton a,finrank_span_singleton b] at high
      rw [finrank_span_singleton a] at low
      unfold U; omega
    let K := B.orthogonal U
    have c : IsCompl U K := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint alt.isRefl).mpr aug.1
    let D := B.restrict K
    let f := LinearMap.comp K.subtype (LinearMap.ker D).subtype
    have inj : Function.Injective f :=
      K.subtype_injective.comp (LinearMap.ker D).subtype_injective
    have same : LinearMap.range f = LinearMap.ker B := by
      apply le_antisymm
      · rintro _ ⟨v,rfl⟩
        apply LinearMap.mem_ker.mpr
        ext a
        have m : a ∈ U ⊔ K := by rw [c.sup_eq_top]; exact mem_top
        obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp m
        have vt : B (f v) t = 0 :=
          LinearMap.congr_fun (LinearMap.mem_ker.mp v.property) (⟨t,ht⟩ : K)
        have wv : B w (f v) = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp v.val.property w hw
        rw [map_add,vt,← alt.neg_eq,wv]; simp
      · intro x hx
        have z := LinearMap.mem_ker.mp hx
        have m : x ∈ K := by
          apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
          intro a _
          rw [← alt.neg_eq,z]; simp
        have dz : (⟨x,m⟩ : K) ∈ LinearMap.ker D := by
          apply LinearMap.mem_ker.mpr
          exact LinearMap.ext (fun a => LinearMap.congr_fun z a.val)
        exact ⟨⟨⟨x,m⟩,dz⟩,rfl⟩
    have d := Submodule.finrank_add_eq_of_isCompl c
    have a := B.finrank_range_add_finrank_ker
    rw [← same,LinearMap.finrank_range_of_inj inj] at a
    have b := D.finrank_range_add_finrank_ker
    have step : finrank ℚ (LinearMap.range D) + 2 = n := by omega
    obtain ⟨k,hk⟩ := ih _ (by omega) D (fun v => alt v) rfl
    exact ⟨k+1,by omega⟩

namespace Rotation
variable {ι X E : Type} [Fintype E] [DecidableEq E] [DecidableEq X] [Fintype X]
theorem twice (G : Rotation ι X E) (s : Finset ι) :
    2*G.ribbonGenus s + Fintype.card X + Nat.card (G.Face s) =
    G.edges s + 2*Nat.card (G.Component s) := by
  have h := G.euler_rank s
  obtain ⟨k,hk⟩ := rank_even _ (G.form s) (fun v => G.alt v) rfl
  rw [← G.bridge]
  change 2*(finrank ℚ (LinearMap.range (G.form s)) / 2) + _ + _ = _
  omega
end Rotation
end Genus
#print axioms Genus.Rotation.twice
