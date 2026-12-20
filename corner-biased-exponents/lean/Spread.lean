import MarkedCells
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
def stratum (k j : ℕ) := {h : ℕ | 0 < h ∧ k / h^2 = j}
variable {h k j i n : ℕ}
lemma stratum_step (t : h ∈ stratum k j) (s : i ≤ k / (100*(j+1))) :
    i=0 ∨ 10≤h ∧ i ≤ h^2 := by
  obtain ⟨u,rfl⟩ := t
  have m := (Nat.le_div_iff_mul_le (by positivity)).mp s
  have d : 100*i < h^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (k / h^2 + 1))
    have q := Nat.lt_mul_div_succ k (show 0 < h^2 by positivity)
    nlinarith only [m,q]
  by_cases a : i=0
  · exact Or.inl a
  exact Or.inr ⟨by by_contra! e; nlinarith [show 1 ≤ i by omega],by omega⟩
lemma spread (p q : Bias) (o : Mark) (k j n : ℕ) (a : 16*k < n) :
    Real.exp (-512) * (law p q).real (cells o n (stratum k j)) * k ≤
      400 * ((j:ℝ)+1) * (law p q).real (beyond o (16*k) (stratum k j)) := by
  let S := stratum k j
  let r := k / (100*(j+1)) + 1
  let A := fun i : ℕ => cells o (n+2*i) S
  have u : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ e
    apply disjoint_left.mpr
    intro w t b
    obtain ⟨_,_,v⟩ := cell_mem.mp t
    obtain ⟨_,_,z⟩ := cell_mem.mp b
    have := (record_unique v z).1
    exact e (by omega)
  have v : (⋃ i ∈ Finset.range r, A i) ⊆ beyond o (16*k) S := by
    intro w b
    obtain ⟨i,_,t⟩ := mem_iUnion₂.mp b
    exact ⟨n+2*i,by omega,t⟩
  have z := measureReal_mono v (measure_ne_top (law p q) _)
  rw [measureReal_biUnion_finset u (fun _ _ => cells_meas ..)] at z
  let L := Real.exp (-512) * (law p q).real (cells o n S)
  have t : (r:ℝ)*L ≤ 4*(law p q).real (beyond o (16*k) S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum, ←Finset.card_range r, ←nsmul_eq_mul, ←Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i e
    have f : i ≤ k / (100*(j+1)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp e)
    unfold L A
    rw [show (-512:ℝ) = -(256*2) by norm_num]
    apply cells_forward p q o (by omega) (by omega) (by norm_num)
    intro h b
    rcases stratum_step b f with rfl | ⟨g,y⟩
    · left; simp
    · right; refine ⟨g,?_⟩
      push_cast
      have m : (i:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast y
      linarith
  have d : (k:ℝ) ≤ 100*((j:ℝ)+1)*r := by
    exact_mod_cast (Nat.lt_mul_div_succ k (show 0 < 100*(j+1) by positivity)).le
  have pos : 0 ≤ L := mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  exact (mul_le_mul_of_nonneg_left d pos).trans (by
    change L * _ ≤ _ * (law p q).real (beyond o (16*k) S)
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 100*((j:ℝ)+1) by positivity)])
#print axioms spread
end Corner.Duration

