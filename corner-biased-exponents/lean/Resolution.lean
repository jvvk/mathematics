import TileMatch
open Filter Set MeasureTheory
noncomputable section
namespace Corner.Bands
def factor (B : ℝ) := charge B * (1+ceilingCost)^2
def config (p q : Bias) (B : ℝ) (M : ℕ) :=
  1 ≤ B ∧ 64 ≤ M ∧ factor B ≤ 1/4096 ∧
  ∀ b (T : ℕ), 1 ≤ T → 2 / smooth (rate p q b) (squared B T) (M*T^2) ≤ Real.exp (-B)
lemma config_exists (p q : Bias) : ∃ B M, config p q B M := by
  have k : Tendsto (fun x => factor x) atTop (nhds 0) := by
    simpa [factor,charge] using! ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
      (2+4*ceilingCost)).mul_const ((1+ceilingCost)^2)
  obtain ⟨B,r,d⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (k.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4096)))).exists
  have v : 0 < B := by linarith
  let C : ℝ := (1024*B)^2
  have cp : 0 < C := by unfold C; positivity
  have l : Tendsto (fun M : ℕ => Real.log ((M:ℝ)/C)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const cp)
  have t (b : Bool) : ∀ᶠ M : ℕ in atTop,
      2 / Real.exp (-B) ≤ rate p q b/128*Real.log ((M:ℝ)/C) :=
    (l.const_mul_atTop (div_pos (rate_bounds p q b).1 (by norm_num : (0:ℝ)<128))).eventually
      (eventually_ge_atTop _)
  obtain ⟨M,h,y⟩ := ((eventually_ge_atTop 64).and (Filter.eventually_all.mpr t)).exists
  refine ⟨B,M,r,h,d.le,?_⟩
  intro b T ht
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have m0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have g : (M:ℝ)/C ≤ (squared B T + 128*↑(M*T^2))/squared B T := by
    rw [show squared B T = C*(T:ℝ)^2 by unfold squared C; ring,Nat.cast_mul,Nat.cast_pow]
    field_simp; linarith
  have u := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) g)
    (div_pos (rate_bounds p q b).1 (by norm_num : (0:ℝ)<128)).le
  have j : 2 / Real.exp (-B) ≤ smooth (rate p q b) (squared B T) (M*T^2) :=
    (y b).trans (u.trans (le_add_of_nonneg_left zero_le_one))
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) j)).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ (Real.exp_pos _)).mp j)
#print axioms config_exists
end Corner.Bands

