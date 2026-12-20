import ConfinedLoop
open Set MeasureTheory Filter Finset
noncomputable section
namespace Corner.Bands
theorem thin_loop {p q : Bias} {B : ℝ} {M k T j : ℕ} (v : config p q B M)
    (pk : 0 < k) (h : 1 ≤ T) (r : M*T^2*j ≤ k) :
    (law p q).real (long origin (16*k) ∩ shallow T) ≤
      4 * tailProb p q k * (1/4096:ℝ)^j := by
  apply le_trans (measureReal_mono (trapped pk r v.1) (measure_ne_top (law p q) _))
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply le_trans (b:=∑ _z : Bool × Bool, tailProb p q k * (1/4096:ℝ)^j)
  · apply sum_le_sum
    intro z _
    rw [disjoint_factor p q (long_meas ..) (bundle_data ..).1 (local_exit _) (bundle_data ..).2 ?_]
    · exact mul_le_mul_of_nonneg_left (bundle_prob v h _ (by unfold base; split <;> omega) j)
        measureReal_nonneg
    · apply Set.disjoint_left.mpr
      rintro i m ⟨_,l,u⟩
      change i.2.natAbs ≤ k at m
      have d : (↑(M*T^2):ℤ)*j ≤ k := by exact_mod_cast r
      rw [mul_assoc] at u
      unfold base at l u
      by_cases hz : z.2 = true
      · rw [ite_eq_left hz] at l; omega
      · rw [ite_eq_right hz] at u; omega
  · simp [Fintype.card_prod,mul_assoc]
lemma mass_heights (p q : Bias) (s : Finset ℕ) :
    (law p q).real (⋃ i ∈ s, atHeight origin i) = (∑ i ∈ s, pop p q i)/4 := by
  have d : (↑s : Set ℕ).PairwiseDisjoint (atHeight origin) := by
    intro k _ j _ e
    exact Set.disjoint_left.mpr fun _ a b => e ((height_partition b).2.2 k a)
  rw [measureReal_biUnion_finset d (fun i _ => height_meas ..)]
  simp only [pop,←mul_sum]; ring
lemma high_upper (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, (law p q).real (shallow T)ᶜ * (T:ℝ)^alpha ≤ C := by
  obtain ⟨C,h,e⟩ := Mesh.origin_bound p q
  refine ⟨C,h,?_⟩
  filter_upwards [e,eventually_ge_atTop 1] with T v t
  have m : MeasurableSet (shallow T) := MeasurableSet.biUnion (countable_coe_iff.mp
    (by infer_instance : Countable (range (T+1)))) (fun i _ => height_meas ..)
  rw [measureReal_compl m,probReal_univ,shallow,mass_heights]
  have a : 0 < T := by omega
  apply (le_div_iff₀ (by positivity : 0 < (T:ℝ)^alpha)).mp
  rw [sum_range_succ]
  linarith [v.2,pop_nonneg p q T,show 0 < C/(T:ℝ)^alpha by positivity]
#print axioms thin_loop
end Corner.Bands

