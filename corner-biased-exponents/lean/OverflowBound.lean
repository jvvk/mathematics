import ShellCost
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
lemma overflow_one (p q : Bias) {H : ℝ} (u : 0 < H) :
    (law p q).real (overflow 1 H) * H ≤ 2 := by
  by_cases h : H ≤ 2
  · exact (mul_le_of_le_one_left u.le measureReal_le_one).trans h
  have z : overflow 1 H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨i,k,_,d⟩
    have t (r : Ray) : |trail w r 2| ≤ 2 := by
      rw [abs_le,trail_step,trail_step,trail_zero]
      have := step_size w r 0
      have := step_size w r 1
      omega
    have b : |altitude w true (2*i)| ≤ 2 := by
      rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
      · exact t (true,false)
      · simp
      · exact t (true,true)
    exact h (d.trans (by unfold drift; exact_mod_cast b))
  simp [z]
lemma scale_growth (k : ℕ) :
    ((↑(256*k:ℕ):ℝ)^gamma) ≤ 4*(k:ℝ)^gamma := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have u : gamma ≤ (4:ℝ)⁻¹ := by unfold gamma; linarith [alpha_bounds]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 256) u).trans
  rw [show (256:ℝ) = 4^(4:ℕ) by norm_num,←Real.rpow_natCast_mul (by norm_num)]
  norm_num
theorem overflow_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ H : ℝ, 0 < H →
      (law p q).real (overflow (R^2) H) * H * (R:ℝ)^alpha ≤ C*R := by
  obtain ⟨D,d,t⟩ := diameter_upper p q
  let A := 2+256*Real.exp 8*D
  have a : 0 < A := by unfold A; positivity
  have f (j : ℕ) (H : ℝ) (h : 0 < H) :
      (law p q).real (overflow ((16^j)^2) H)*H*(↑(16^j:ℕ):ℝ)^alpha ≤ A*↑(16^j:ℕ) := by
    induction j generalizing H with
    | zero =>
      simp only [pow_zero,one_pow,Nat.cast_one,Real.one_rpow,mul_one]
      exact (overflow_one p q h).trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      let R := 16^j
      have r : 0 < R := by unfold R; positivity
      have m : (16^(j+1):ℕ) = 16*R := pow_succ' _ _
      rw [m,←gamma_square,show (16*R)^2 = 256*R^2 by ring]
      have v := overflow_step p q (k:=R^2) (n:=256*R^2) (R:=16*↑R)
        (by positivity) (by omega) (by exact_mod_cast (by omega : 1 ≤ 16*R))
        (by push_cast; ring) h
      have g := mul_le_mul v (scale_growth (R^2)) (by positivity)
        (by apply le_trans (mul_nonneg measureReal_nonneg h.le) v)
      have e := ih (H/2) (by positivity)
      rw [←gamma_square] at e
      change _ ≤ A*(R:ℝ) at e
      change (law p q).real (overflow (R^2) (H/2)) * _ * (↑(R^2:ℕ):ℝ)^gamma ≤ _ at e
      apply g.trans
      rw [Nat.cast_mul 16 R,Nat.cast_ofNat]
      have l := mul_le_mul_of_nonneg_right (t (R^2)) (show 0 ≤ Real.exp 8*R by positivity)
      unfold A at *
      linarith
  refine ⟨16*A,by positivity,?_⟩
  intro R r H h
  obtain ⟨j,l,b⟩ := exists_nat_pow_near (show 1 ≤ R by omega) (by decide : 1 < (16:ℕ))
  have e : overflow (R^2) H ⊆ overflow ((16^(j+1))^2) H := by
    rintro w ⟨i,k,z⟩
    exact ⟨i,k.trans (Nat.pow_le_pow_left b.le _),z⟩
  apply le_trans _ ((f (j+1) H h).trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (measureReal_mono e) h.le)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast b.le) alpha_bounds.1.le)
      (by positivity) (mul_nonneg measureReal_nonneg h.le)
  · rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (show (↑(16^j:ℕ):ℝ) ≤ R by exact_mod_cast l) a.le]
#print axioms overflow_bound
end Corner.Bands

