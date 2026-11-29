import LeanProofs.FourColours.RWiener

/-!
# Lemma R, unit R4: the Kronecker group `K` and Weyl equidistribution

For a countable family `ψ : ι → ℚ̂` of characters (the atoms of a spectral measure), `ρ d = (ψ a (d))_a` embeds
`ℚ` into `ι → ℝ/ℤ`, and `K` is the closure of its image: a compact second-countable abelian group with Haar
probability `haarK`.

* `no_proper_open`: `K` has no proper open subgroup. An open subgroup `H` has finite index `m` (compact, discrete
  quotient), so `ρ d = m • ρ (d/m) ∈ H` for all `d`; `H` is closed, hence `H = K`. This is the elementary
  substitute for "K is connected" (no Pontryagin duality).
* `weyl`: for continuous `f : K → ℂ`, the `F_n`-averages of `f ∘ ρ` tend to `∫ f dHaar` (Stone–Weierstrass on the
  coordinate monomials, which separate points; each monomial pulls back to a character of `ℚ`).
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Classical

namespace Erdos189Par.RGroup

open RDual RHerglotz RWiener

set_option linter.unusedSectionVars false

variable {ι : Type} [Countable ι] (ψ : ι → QD)

/-- The embedding `ℚ → ι → ℝ/ℤ`. -/
def rho : ℚ →+ (ι → T) where
  toFun d a := (ψ a).1 d
  map_zero' := by funext a; exact eval_zero (ψ a)
  map_add' x y := by funext a; exact eval_add (ψ a) x y

/-- The Kronecker group: closure of `ρ(ℚ)`. -/
def Kgrp : AddSubgroup (ι → T) := (rho ψ).range.topologicalClosure

abbrev KK := ↥(Kgrp ψ)

instance : CompactSpace (KK ψ) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.isClosed_topologicalClosure _).isCompact

instance : SecondCountableTopology (KK ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology ((Kgrp ψ : Set (ι → T)))

instance : MeasurableSpace (KK ψ) := borel (KK ψ)

instance : BorelSpace (KK ψ) := ⟨rfl⟩

/-- Haar probability on `K`. -/
noncomputable def haarK : Measure (KK ψ) := Measure.addHaarMeasure ⊤

instance : (haarK ψ).IsAddHaarMeasure := by unfold haarK; infer_instance

instance : IsProbabilityMeasure (haarK ψ) := by
  constructor
  unfold haarK
  have h := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (KK ψ)))
  simpa using h

/-- `ρ` into `K`. -/
def rhoK (d : ℚ) : KK ψ := ⟨rho ψ d, AddSubgroup.le_topologicalClosure _ ⟨d, rfl⟩⟩

lemma rhoK_add (x y : ℚ) : rhoK ψ (x + y) = rhoK ψ x + rhoK ψ y := Subtype.ext ((rho ψ).map_add x y)

lemma rhoK_nsmul (m : ℕ) (x : ℚ) : rhoK ψ (m • x) = m • rhoK ψ x := Subtype.ext (map_nsmul (rho ψ) m x)

lemma dense_range_rhoK : DenseRange (rhoK ψ) := by
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro z
  have hz : (z : ι → T) ∈ closure (Set.range (rho ψ)) := by
    have := z.2
    unfold Kgrp at this
    rwa [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, AddMonoidHom.coe_range] at this
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  show (z : ι → T) ∈ closure (Subtype.val '' Set.range (rhoK ψ))
  have e : Subtype.val '' Set.range (rhoK ψ) = Set.range (rho ψ) := by
    ext w; constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, rfl⟩
    · rintro ⟨d, rfl⟩; exact ⟨rhoK ψ d, ⟨d, rfl⟩, rfl⟩
  rw [e]; exact hz

/-- **`K` has no proper open subgroup.** -/
theorem no_proper_open (H : AddSubgroup (KK ψ)) (hH : IsOpen (H : Set (KK ψ))) : H = ⊤ := by
  have := QuotientAddGroup.discreteTopology hH
  have : Finite (KK ψ ⧸ H) := finite_of_compact_of_discrete
  have := AddSubgroup.finiteIndex_of_finite_quotient (H := H)
  set m := H.index
  have hm : m ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hrho : ∀ d, rhoK ψ d ∈ H := by
    intro d
    have : rhoK ψ d = m • rhoK ψ (d / m) := by
      rw [← rhoK_nsmul]; congr 1
      rw [nsmul_eq_mul]; field_simp
    rw [this]; exact H.nsmul_index_mem _
  have hclosed : IsClosed (H : Set (KK ψ)) := AddSubgroup.isClosed_of_isOpen H hH
  have hsub : Set.range (rhoK ψ) ⊆ H := by rintro _ ⟨d, rfl⟩; exact hrho d
  have := (dense_range_rhoK ψ).closure_eq ▸ hclosed.closure_subset_iff.mpr hsub
  exact eq_top_iff.mpr fun z _ => this (Set.mem_univ z)

/-! ### Monomials in the coordinates -/

/-- `Σ m_a z_a`. -/
noncomputable def mon (m : ι →₀ ℤ) (z : KK ψ) : T := m.sum fun a k => k • z.1 a

lemma mon_add (m m' : ι →₀ ℤ) (z : KK ψ) : mon ψ (m + m') z = mon ψ m z + mon ψ m' z :=
  Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)

lemma mon_neg (m : ι →₀ ℤ) (z : KK ψ) : mon ψ (-m) z = -mon ψ m z := by
  unfold mon
  rw [Finsupp.sum_neg_index (fun a => zero_zsmul _)]
  simp only [neg_zsmul, Finsupp.sum, Finset.sum_neg_distrib]

lemma mon_zero (z : KK ψ) : mon ψ 0 z = 0 := Finsupp.sum_zero_index

lemma mon_add_arg (m : ι →₀ ℤ) (z w : KK ψ) : mon ψ m (z + w) = mon ψ m z + mon ψ m w := by
  unfold mon
  rw [← Finsupp.sum_add]
  congr 1; funext a k
  show k • (z.1 a + w.1 a) = _
  rw [zsmul_add]

lemma continuous_mon (m : ι →₀ ℤ) : Continuous (mon ψ m) := by
  unfold mon Finsupp.sum
  exact continuous_finset_sum _ fun a _ => ((continuous_apply a).comp continuous_subtype_val).zsmul _

/-- The character of `ℚ` it pulls back to. -/
noncomputable def chr (m : ι →₀ ℤ) : QD := m.sum fun a k => k • ψ a

lemma mon_rhoK (m : ι →₀ ℤ) (d : ℚ) : mon ψ m (rhoK ψ d) = (chr ψ m).1 d := by
  unfold mon chr Finsupp.sum
  rw [AddSubgroup.val_finset_sum, Finset.sum_apply]
  rfl

lemma mon_single (a : ι) (z : KK ψ) : mon ψ (Finsupp.single a 1) z = z.1 a := by
  unfold mon; rw [Finsupp.sum_single_index (zero_zsmul _), one_zsmul]

/-- The monomial character `z ↦ e(Σ m_a z_a)`. -/
noncomputable def monC (m : ι →₀ ℤ) : C(KK ψ, ℂ) := ⟨fun z => ec (mon ψ m z), continuous_ec.comp (continuous_mon ψ m)⟩

lemma monC_mul (m m' : ι →₀ ℤ) : monC ψ m * monC ψ m' = monC ψ (m + m') := by
  ext z; show ec (mon ψ m z) * ec (mon ψ m' z) = ec (mon ψ (m + m') z); rw [mon_add, ec_add]

lemma star_monC (m : ι →₀ ℤ) : star (monC ψ m) = monC ψ (-m) := by
  ext z; show conj (ec (mon ψ m z)) = ec (mon ψ (-m) z); rw [conj_ec, mon_neg]

lemma monC_zero : monC ψ 0 = 1 := by
  ext z; show ec (mon ψ 0 z) = 1; rw [mon_zero]; unfold ec; rw [AddCircle.toCircle_zero]; rfl

/-! ### Weyl equidistribution -/

/-- The Weyl property of a continuous function on `K`. -/
def Weyl (f : C(KK ψ, ℂ)) : Prop :=
  Tendsto (fun n => avgF n fun d => f (rhoK ψ d)) atTop (𝓝 (∫ z, f z ∂haarK ψ))

lemma weyl_monC (m : ι →₀ ℤ) : Weyl ψ (monC ψ m) := by
  unfold Weyl
  have hpt : ∀ d, monC ψ m (rhoK ψ d) = ec ((chr ψ m).1 d) := fun d => by
    show ec (mon ψ m (rhoK ψ d)) = _; rw [mon_rhoK]
  simp_rw [hpt]
  have hlim := tendsto_avg_ec (chr ψ m)
  by_cases h : chr ψ m = 0
  · rw [if_pos h] at hlim
    have hone : ∀ z, monC ψ m z = 1 := by
      have hcl : IsClosed {z : KK ψ | monC ψ m z = 1} := isClosed_eq (monC ψ m).continuous continuous_const
      have hsub : Set.range (rhoK ψ) ⊆ {z | monC ψ m z = 1} := by
        rintro _ ⟨d, rfl⟩
        show monC ψ m (rhoK ψ d) = 1
        rw [hpt, h]; show ec 0 = 1; unfold ec; rw [AddCircle.toCircle_zero]; rfl
      have := (dense_range_rhoK ψ).closure_eq ▸ hcl.closure_subset_iff.mpr hsub
      exact fun z => this (Set.mem_univ z)
    simp_rw [hone, integral_const, probReal_univ, one_smul]
    exact hlim
  · rw [if_neg h] at hlim
    obtain ⟨t, ht⟩ : ∃ t, (chr ψ m).1 t ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Subtype.ext (funext hc))
    set c := ec ((chr ψ m).1 t)
    have hc : c ≠ 1 := fun h1 => ht ((ec_eq_one_iff _).mp h1)
    have hinv := integral_add_right_eq_self (μ := haarK ψ) (fun z => monC ψ m z) (rhoK ψ t)
    have e : (fun z => monC ψ m (z + rhoK ψ t)) = fun z => c * monC ψ m z := by
      funext z
      show ec (mon ψ m (z + rhoK ψ t)) = c * ec (mon ψ m z)
      rw [mon_add_arg, ec_add, mon_rhoK, mul_comm]
    rw [e, integral_const_mul] at hinv
    have h0 : ∫ z, monC ψ m z ∂haarK ψ = 0 := by
      have : (c - 1) * ∫ z, monC ψ m z ∂haarK ψ = 0 := by rw [sub_mul, hinv, one_mul, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)
    rw [h0]; exact hlim

lemma integrable_cmap (f : C(KK ψ, ℂ)) : Integrable (fun z => f z) (haarK ψ) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma weyl_add {f g : C(KK ψ, ℂ)} (hf : Weyl ψ f) (hg : Weyl ψ g) : Weyl ψ (f + g) := by
  unfold Weyl at *
  have e : ∀ n, (avgF n fun d => (f + g) (rhoK ψ d)) = (avgF n fun d => f (rhoK ψ d)) + avgF n fun d => g (rhoK ψ d) := by
    intro n; unfold avgF; simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
  simp_rw [e]
  rw [show (∫ z, (f + g) z ∂haarK ψ) = (∫ z, f z ∂haarK ψ) + ∫ z, g z ∂haarK ψ from
    integral_add (integrable_cmap ψ f) (integrable_cmap ψ g)]
  exact hf.add hg

lemma weyl_smul (c : ℂ) {f : C(KK ψ, ℂ)} (hf : Weyl ψ f) : Weyl ψ (c • f) := by
  unfold Weyl at *
  have e : ∀ n, (avgF n fun d => (c • f) (rhoK ψ d)) = c * avgF n fun d => f (rhoK ψ d) := by
    intro n; unfold avgF; simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  simp_rw [e]
  rw [show (∫ z, (c • f) z ∂haarK ψ) = c * ∫ z, f z ∂haarK ψ by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]]
  exact hf.const_mul c

lemma weyl_zero : Weyl ψ 0 := by
  unfold Weyl
  simp only [ContinuousMap.zero_apply, integral_zero]
  have : ∀ n, (avgF n fun _ => (0 : ℂ)) = 0 := fun n => by unfold avgF; simp
  simp_rw [this]; exact tendsto_const_nhds

/-- The span of the monomials. -/
noncomputable def monSpan : Submodule ℂ C(KK ψ, ℂ) := Submodule.span ℂ (Set.range (monC ψ))

lemma weyl_of_mem_span {f : C(KK ψ, ℂ)} (hf : f ∈ monSpan ψ) : Weyl ψ f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact weyl_monC ψ m
  | zero => exact weyl_zero ψ
  | add x y _ _ hx hy => exact weyl_add ψ hx hy
  | smul c x _ hx => exact weyl_smul ψ c hx

lemma mul_mem_span {f g : C(KK ψ, ℂ)} (hf : f ∈ monSpan ψ) (hg : g ∈ monSpan ψ) : f * g ∈ monSpan ψ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy => obtain ⟨m', rfl⟩ := hy; rw [monC_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

lemma star_mem_span {f : C(KK ψ, ℂ)} (hf : f ∈ monSpan ψ) : star f ∈ monSpan ψ := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; rw [star_monC]; exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma adjoin_le_span {f : C(KK ψ, ℂ)} (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range (monC ψ))) : f ∈ monSpan ψ := by
  induction hf using StarAlgebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← monC_zero]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  | add x y _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_span ψ h1 h2
  | star x _ h => exact star_mem_span ψ h

lemma separates : (StarAlgebra.adjoin ℂ (Set.range (monC ψ))).SeparatesPoints := by
  intro x y hxy
  obtain ⟨a, ha⟩ : ∃ a, x.1 a ≠ y.1 a := by
    by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
  refine ⟨monC ψ (Finsupp.single a 1), ⟨monC ψ (Finsupp.single a 1),
    StarAlgebra.subset_adjoin ℂ _ ⟨_, rfl⟩, rfl⟩, ?_⟩
  show ec (mon ψ (Finsupp.single a 1) x) ≠ ec (mon ψ (Finsupp.single a 1) y)
  rw [mon_single, mon_single]
  intro h
  apply ha
  have := (ec_eq_one_iff (x.1 a - y.1 a)).mp (by
    rw [sub_eq_add_neg, ec_add, ← conj_ec, h, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ec]; simp)
  exact sub_eq_zero.mp this

/-- **Weyl equidistribution on `K`.** -/
theorem weyl (f : C(KK ψ, ℂ)) : Weyl ψ f := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separates ψ)
  have hf : f ∈ (StarAlgebra.adjoin ℂ (Set.range (monC ψ))).topologicalClosure := by rw [htop]; trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  unfold Weyl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgA, hfg⟩ := hf (ε / 3) (by positivity)
  have hg := weyl_of_mem_span ψ (adjoin_le_span ψ hgA)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hpt : ∀ z, ‖f z - g z‖ ≤ dist f g := fun z => by
    rw [dist_eq_norm, ← ContinuousMap.sub_apply]; exact ContinuousMap.norm_coe_le_norm _ z
  have h1 : dist (avgF n fun d => f (rhoK ψ d)) (avgF n fun d => g (rhoK ψ d)) ≤ dist f g := by
    rw [dist_eq_norm]
    unfold avgF
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ (card_JF_pos n)]
    calc ‖∑ j ∈ JF n, (f (rhoK ψ (pt n j)) - g (rhoK ψ (pt n j)))‖ ≤ ∑ j ∈ JF n, dist f g :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpt _)
      _ = dist f g * (JF n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : dist (∫ z, g z ∂haarK ψ) (∫ z, f z ∂haarK ψ) ≤ dist f g := by
    rw [dist_eq_norm, ← integral_sub (integrable_cmap ψ g) (integrable_cmap ψ f)]
    calc ‖∫ z, (g z - f z) ∂haarK ψ‖ ≤ dist f g * (haarK ψ).real univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by rw [norm_sub_rev]; exact hpt z)
      _ = dist f g := by rw [probReal_univ, mul_one]
  calc dist (avgF n fun d => f (rhoK ψ d)) (∫ z, f z ∂haarK ψ)
      ≤ dist (avgF n fun d => f (rhoK ψ d)) (avgF n fun d => g (rhoK ψ d)) +
        dist (avgF n fun d => g (rhoK ψ d)) (∫ z, g z ∂haarK ψ) + dist (∫ z, g z ∂haarK ψ) (∫ z, f z ∂haarK ψ) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have := hN n hn
        linarith [h1, h2, hfg.le]
    _ = ε := by ring

end Erdos189Par.RGroup
