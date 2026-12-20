import OriginMass
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k : ℕ} {B C : ℝ}
lemma origin_bin (v : config p q B M) (pk : 0<k) (j : ℕ) :
    (law p q).real (beyond none (16*k) (narrow k M j)) ≤ 4*tailProb p q k*(1/2:ℝ)^j := by
  have t : 0 ≤ tailProb p q k := measureReal_nonneg
  by_cases a : j=0
  · subst j
    have sub : beyond none (16*k) (narrow k M 0) ⊆ beyond none k univ :=
      beyond_mono (by omega) fun _ _ _ => mem_univ _
    have h := measureReal_mono sub (measure_ne_top (law p q) _)
    rw [origin_tail] at h
    rw [pow_zero]; linarith
  let T := (k/(M*j)).sqrt
  have pm := v.2.1
  have pj : 0<M*j := Nat.mul_pos (by omega) (by omega)
  have ub (h : ℕ) (e : h ∈ narrow k M j) : h ≤ T := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le pj).mpr
    rw [show h*h*(M*j)=M*h^2*j by ring]; exact e.2
  by_cases g : (beyond none (16*k) (narrow k M j)).Nonempty
  · have u : 1 ≤ T := by
      obtain ⟨_,_,_,z⟩ := g
      obtain ⟨h,x,_⟩ := cell_mem.mp z
      exact x.1.trans_le (ub h x)
    have r : M*T^2*j ≤ k := by
      rw [show M*T^2*j=T*T*(M*j) by ring]
      exact (Nat.le_div_iff_mul_le pj).mp (Nat.sqrt_le _)
    have sub : beyond none (16*k) (narrow k M j) ⊆ long origin (16*k) ∩ shallow T := by
      rintro w ⟨n,b,z⟩
      obtain ⟨h,x,y⟩ := cell_mem.mp z
      exact ⟨(origin_info y).2.2 _ b,mem_iUnion₂.mpr
        ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le (ub h x)),(origin_info y).1⟩⟩
    exact ((measureReal_mono sub (measure_ne_top _ _)).trans (thin_loop v pk u r)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  · rw [Set.not_nonempty_iff_eq_empty.mp g,measureReal_empty]; positivity
lemma origin_upper (p q : Bias) : UpperMass p q none gamma := by
  obtain ⟨B,M,v⟩ := config_exists p q
  obtain ⟨_,C,_,c,g⟩ := sharp_diameter p q
  have := v.2.1
  refine ⟨M,4*C,by omega,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_pow_atTop (by decide : (2:ℕ)≠0) |>.eventually g] with L b t
  have x := (t trivial).2
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)] at x
  intro j
  have h := origin_bin v (show 0<L^2 by positivity) j
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (↑(L^2):ℝ)^gamma by positivity),
    mul_le_mul_of_nonneg_right x (show 0 ≤ (1/2:ℝ)^j by positivity)]
end Corner.Duration
