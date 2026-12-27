import LeanProofs.CubeTiling.ShapeLimit

/-!
# Theorem 1.2: almost every shape, and the number of shapes
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real Filter Topology
open scoped Classical

variable {d : ℕ}

theorem shapes_mul (d : ℕ) : (numShapes facetOpp (facetTrees d) : ℝ) * (2 ^ d * d.factorial) = allS d := by
  have h := numShapes_mul (opp := facetOpp (d := d)) legal_inv
  rw [card_syms, sum_auts] at h
  unfold allS tr
  exact_mod_cast h

/-- The number of unfoldings of the `d`-cube up to its symmetries, in the limit. -/
def netFormula (d : ℕ) : ℝ :=
  exp (-1 + exp (-2) / 2 + exp (-4) / 4) * (2 * d) ^ (2 * d - 2) / (2 ^ d * d.factorial)

/-- **Theorem 1.2, second part.** The number of unfoldings of the `d`-cube, counted up to the symmetries of the
cube, is `(1 + o(1)) exp(-1 + e⁻² / 2 + e⁻⁴ / 4) (2 d) ^ (2 d - 2) / (2 ^ d d!)`. -/
theorem number_of_shapes :
    Tendsto (fun d => (numShapes facetOpp (facetTrees d) : ℝ) / netFormula d) atTop (𝓝 1) := by
  have h := lim_all.div_const (exp (-1 + exp (-2) / 2 + exp (-4) / 4))
  rw [div_self (exp_pos _).ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hf : (0 : ℝ) < 2 ^ d * d.factorial := by positivity
  have hT := allT_pos hd
  rw [← shapes_mul, netFormula, show ((2 : ℝ) * d) ^ (2 * d - 2) = allT d from rfl]
  field_simp

theorem inv_filter {S : Finset (SimpleGraph (Facet d))} (hS : SymInv facetOpp S) {A : SimpleGraph (Facet d) → Prop}
    (hA : ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), A T → A (act γ T)) : SymInv facetOpp (S.filter A) :=
  fun T hT γ hγ => mem_filter.2 ⟨hS T (mem_filter.1 hT).1 γ hγ, hA T γ hγ (mem_filter.1 hT).2⟩

/-- **Lemma 12.2.** A property that few trees have is a property of few shapes. -/
theorem few_shapes {A : (d : ℕ) → SimpleGraph (Facet d) → Prop}
    (hA : ∀ d, ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), A d T → A d (act γ T))
    (h : ∀ ε > (0 : ℝ), ∃ d0 : ℕ, ∀ d ≥ d0, (#((facetTrees d).filter (A d)) : ℝ) ≤ ε * #(facetTrees d)) :
    ∀ ε > (0 : ℝ), ∃ d0 : ℕ, ∀ d ≥ d0, (numShapes facetOpp ((facetTrees d).filter (A d)) : ℝ) ≤
      ε * numShapes facetOpp (facetTrees d) := by
  intro ε hε
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < exp (-1 + exp (-2) / 2 + exp (-4) / 4) :=
    ⟨_, half_pos (exp_pos _), half_lt_self (exp_pos _)⟩
  obtain ⟨k, d1, h1⟩ := tail_small (ε := ε * c / 4) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (4 * k) ^ (4 * k) := ⟨_, rfl⟩
  obtain ⟨d2, h2⟩ := h (ε * c / (2 * (K + 1))) (by positivity)
  obtain ⟨d3, h3⟩ := eventually_atTop.1 ((lim_all.eventually (eventually_ge_nhds hc)).and (eventually_ge_atTop 1))
  refine ⟨max d1 (max d2 d3), fun d hd => ?_⟩
  have h1 := h1 d (by omega)
  have h2 := h2 d (by omega)
  obtain ⟨h3, hd1⟩ := h3 d (by omega)
  have hT := allT_pos hd1
  rw [le_div_iff₀ hT] at h3
  have hf : (0 : ℝ) < 2 ^ d * d.factorial := by positivity
  refine le_of_mul_le_mul_right ?_ hf
  rw [mul_assoc, shapes_mul]
  -- the trees with the property, counted with their automorphisms
  have e1 : (numShapes facetOpp ((facetTrees d).filter (A d)) : ℝ) * (2 ^ d * d.factorial) =
      ∑ T ∈ (facetTrees d).filter (A d), (#(auts facetOpp T) : ℝ) := by
    have h := numShapes_mul (opp := facetOpp (d := d)) (inv_filter legal_inv (hA d))
    rw [card_syms] at h; exact_mod_cast h
  have e2 : ∑ T ∈ (facetTrees d).filter (A d), (#(auts facetOpp T) : ℝ) ≤
      ∑ T ∈ (facetTrees d).filter (A d), (2 * (#((auts facetOpp T).filter fun γ => k ≤ #(moved γ)) : ℝ) + K) := by
    refine Finset.sum_le_sum fun T _ => ?_
    rw [hK]; exact_mod_cast auts_le T k
  have e3 : ∑ T ∈ facetTrees d, (#((auts facetOpp T).filter fun γ => k ≤ #(moved γ)) : ℝ) =
      ∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => k ≤ #(moved γ)), tr facetOpp γ := by
    unfold tr
    have : ∑ T ∈ facetTrees d, #((auts facetOpp T).filter fun γ => k ≤ #(moved γ)) =
        ∑ γ ∈ (syms (facetOpp (d := d))).filter (fun γ => k ≤ #(moved γ)), #((facetTrees d).filter fun T => act γ T = T) := by
      simp only [auts, Finset.filter_comm (fun γ => act γ _ = _), Finset.card_filter _ (_ : Finset _)]
      exact Finset.sum_comm
    exact_mod_cast this
  have e4 : ∑ T ∈ (facetTrees d).filter (A d), (#((auts facetOpp T).filter fun γ => k ≤ #(moved γ)) : ℝ) ≤
      ε * c / 4 * allT d :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans
      (e3.le.trans h1)
  have e5 : (#(facetTrees d) : ℝ) ≤ allT d := by
    have h1 : #(facetTrees d) ≤ #(trees (Facet d)) :=
      Finset.card_le_card fun T hT => mem_trees.2 (mem_legal.1 hT).tree
    rw [trees_card (by rw [card_facet]; omega), card_facet] at h1
    unfold allT; exact_mod_cast h1
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have e6 : (#((facetTrees d).filter (A d)) : ℝ) * K ≤ ε * c / 2 * allT d := by
    calc _ ≤ (ε * c / (2 * (K + 1)) * #(facetTrees d)) * (K + 1) := by gcongr; linarith
      _ = ε * c / 2 * #(facetTrees d) := by field_simp
      _ ≤ _ := by gcongr
  rw [e1]
  refine e2.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  nlinarith

theorem numShapes_filter (d : ℕ) {A : SimpleGraph (Facet d) → Prop}
    (hA : ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), A T → A (act γ T)) :
    numShapes facetOpp ((facetTrees d).filter A) + numShapes facetOpp ((facetTrees d).filter fun T => ¬ A T) =
      numShapes facetOpp (facetTrees d) := by
  have hA' : ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), ¬ A T → ¬ A (act γ T) := fun T γ hγ h h' => h (by
    have := hA _ _ (syms_inv hγ) h'
    rwa [← act_mul, inv_mul_cancel, act_one] at this)
  have h1 := numShapes_mul (opp := facetOpp (d := d)) (S := (facetTrees d).filter A) (inv_filter legal_inv hA)
  have h2 := numShapes_mul (opp := facetOpp (d := d)) (S := (facetTrees d).filter fun T => ¬ A T)
    (fun T hT γ hγ => mem_filter.2 ⟨legal_inv T (mem_filter.1 hT).1 γ hγ, hA' T γ hγ (mem_filter.1 hT).2⟩)
  have h3 := numShapes_mul (opp := facetOpp (d := d)) (S := facetTrees d) legal_inv
  have hp : 0 < #(syms (facetOpp (d := d))) := Finset.card_pos.2 ⟨1, syms_one⟩
  refine Nat.eq_of_mul_eq_mul_right hp ?_
  have h4 : ∑ T ∈ (facetTrees d).filter A, #(auts facetOpp T) +
      ∑ T ∈ (facetTrees d).filter (fun T => ¬ A T), #(auts facetOpp T) = ∑ T ∈ facetTrees d, #(auts facetOpp T) := by
    convert Finset.sum_filter_add_sum_filter_not (facetTrees d) A fun T => #(auts facetOpp T)
  rw [add_mul, h3, ← h4]
  exact congrArg₂ (· + ·) h1 h2

/-- The proportion of the shapes with a property that almost every tree has tends to one. -/
theorem shapes_ratio {A : (d : ℕ) → SimpleGraph (Facet d) → Prop}
    (hA : ∀ d, ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), A d T → A d (act γ T))
    (h : ∀ ε > (0 : ℝ), ∃ d0 : ℕ, ∀ d ≥ d0, (#((facetTrees d).filter fun T => ¬ A d T) : ℝ) ≤ ε * #(facetTrees d)) :
    Tendsto (fun d => (numShapes facetOpp ((facetTrees d).filter (A d)) : ℝ) / numShapes facetOpp (facetTrees d))
      atTop (𝓝 1) := by
  have hA' : ∀ d, ∀ T, ∀ γ ∈ syms (facetOpp (d := d)), ¬ A d T → ¬ A d (act γ T) := fun d T γ hγ h h' => h (by
    have := hA d _ _ (syms_inv hγ) h'
    rwa [← act_mul, inv_mul_cancel, act_one] at this)
  have h1 := few_shapes (A := fun d T => ¬ A d T) hA' fun ε hε => by
    obtain ⟨d0, h⟩ := h ε hε
    exact ⟨d0, fun d hd => by convert h d hd⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨d0, h0⟩ := h1 (ε / 2) (by positivity)
  obtain ⟨d1, h2⟩ := eventually_atTop.1 facetTrees_pos
  refine ⟨max d0 d1, fun d hd => ?_⟩
  have h3 : (numShapes facetOpp ((facetTrees d).filter fun T => ¬ A d T) : ℝ) ≤
      ε / 2 * numShapes facetOpp (facetTrees d) := by convert h0 d (by omega)
  have h4 : (0 : ℝ) < numShapes facetOpp (facetTrees d) := by
    exact_mod_cast Finset.card_pos.2 ((Finset.card_pos.1 (h2 d (by omega))).image _)
  have h5 : (numShapes facetOpp ((facetTrees d).filter (A d)) : ℝ) +
      numShapes facetOpp ((facetTrees d).filter fun T => ¬ A d T) = numShapes facetOpp (facetTrees d) := by
    exact_mod_cast numShapes_filter d (hA d)
  have h6 : (0 : ℝ) ≤ numShapes facetOpp ((facetTrees d).filter fun T => ¬ A d T) := Nat.cast_nonneg _
  rw [Real.dist_eq, div_sub_one h4.ne', abs_div, abs_of_pos h4, div_lt_iff₀ h4, abs_lt]
  have h7 := mul_pos hε h4
  constructor <;> linarith

/-- **Theorem 1.2, first part.** Counted up to the symmetries of the cube, almost every unfolding has a labelling
modulo `4 d` that meets every slot exactly once. -/
theorem almost_every_shape_has_labelling :
    Tendsto (fun d => (numShapes facetOpp ((facetTrees d).filter (HasLabelling (Fin (d - 1)) (4 * d) facetOpp)) : ℝ) /
      numShapes facetOpp (facetTrees d)) atTop (𝓝 1) := by
  refine shapes_ratio (A := fun d => HasLabelling (Fin (d - 1)) (4 * d) facetOpp)
    (fun d T γ hγ hT => act_labelling hγ hT) fun ε hε => ?_
  obtain ⟨d0, h⟩ := labelling_eps hε
  exact ⟨d0, fun d hd => h d hd (card_facet d) facetOpp_pairing⟩

/-- **Theorem 1.2, first part.** Counted up to the symmetries of the cube, almost every unfolding `P` tiles
`ℝ ^ (d - 1)` by translates of `P` and `-P`. -/
theorem almost_every_shape_tiles :
    Tendsto (fun d => (numShapes facetOpp ((facetTrees d).filter (TreeTiles (Fin (d - 1)) facetOpp)) : ℝ) /
      numShapes facetOpp (facetTrees d)) atTop (𝓝 1) := by
  refine shapes_ratio (A := fun d => TreeTiles (Fin (d - 1)) facetOpp)
    (fun d T γ hγ hT => act_tiles hγ hT) fun ε hε => ?_
  obtain ⟨d0, h⟩ := labelling_eps hε
  refine ⟨d0, fun d hd => le_trans (Nat.cast_le.2 (Finset.card_le_card fun T hT => ?_))
    (h d hd (card_facet d) facetOpp_pairing)⟩
  obtain ⟨a, b⟩ := mem_filter.1 hT
  refine mem_filter.2 ⟨a, fun hL => b fun R => ?_⟩
  obtain ⟨c, φ, hs⟩ := hL R
  exact tiles_of_slotOnce ⟨2 * d, by ring⟩ R.pos c φ hs

end CubeTiling
