import ThinLoop
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
lemma tail_step {p q : Bias} {B : ℝ} {M n k T : ℕ} (v : config p q B M)
    (a : 16*k ≤ n) (pk : 0 < k) (h : 1 ≤ T) (r : M*T^2 ≤ k) :
    tailProb p q n ≤ tailProb p q k / 1024 + (law p q).real (shallow T)ᶜ := by
  have e : long origin n ⊆ long origin (16*k) ∩ shallow T ∪ (shallow T)ᶜ := by
    rintro w ⟨x,y,i,j,t⟩
    by_cases g : w ∈ shallow T
    · exact Or.inl ⟨⟨x,y,i,j,by omega⟩,g⟩
    · exact Or.inr g
  apply le_trans (measureReal_mono e (measure_ne_top (law p q) _))
  apply le_trans (measureReal_union_le _ _)
  apply add_le_add_left
  have d := thin_loop v pk h (j:=1) (by simpa)
  rw [pow_one] at d; linarith
lemma scale_pick {M k N : ℕ} (m : 0 < M) (a : 1 ≤ N) (r : M*N^2 ≤ k) :
    ∃ T ≥ N, M*T^2 ≤ k ∧ k ≤ 4*M*T^2 := by
  let T := (k/M).sqrt
  have y : N ≤ T := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le m).mpr (by nlinarith))
  have z : T*T*M ≤ k := (Nat.le_div_iff_mul_le m).mp (Nat.sqrt_le _)
  have u : k < (T+1)*(T+1)*M := (Nat.div_lt_iff_lt_mul m).mp (Nat.lt_succ_sqrt _)
  refine ⟨T,y,by nlinarith,le_trans u.le ?_⟩
  have g : (T+1)*(T+1) ≤ 4*T^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right M g]
lemma gamma_bound {n k A : ℕ} (a : 1 ≤ A) (e : n ≤ A*k) :
    (n:ℝ)^gamma ≤ A * (k:ℝ)^gamma := by
  have g : 0 ≤ gamma ∧ gamma ≤ 1 := by unfold gamma; constructor <;> linarith [alpha_bounds]
  have b : (n:ℝ) ≤ (A:ℝ)*k := by exact_mod_cast e
  refine (Real.rpow_le_rpow (by positivity) b g.1).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast a : (1:ℝ) ≤ A) g.2).trans_eq (Real.rpow_one _)) (by positivity)
lemma gamma_square (T : ℕ) : ((T^2:ℕ):ℝ)^gamma = (T:ℝ)^alpha := by
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
  congr 1; unfold gamma; norm_num; ring
end Corner.Bands

