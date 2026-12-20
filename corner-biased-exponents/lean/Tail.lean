import FiniteLoops
import Diameter
open MeasureTheory Filter Set
open scoped Topology
namespace Corner
variable {p q : Bias}
lemma diam_anti (x : Site) : Antitone (long x) := by
  rintro m n h w ⟨y,z,u,v,e⟩
  exact ⟨y,z,u,v,h.trans_lt e⟩
lemma tail_zero (p q : Bias) : Tendsto (tailProb p q) atTop (𝓝 0) := by
  have z : law p q (⋂ n, long origin n) = 0 := by
    apply bad_null (MeasurableSet.iInter (long_meas origin))
    intro w hw fin
    obtain ⟨n,hn⟩ := (finite_iff w origin).mp fin
    exact hn (mem_iInter.mp hw n)
  have l := tendsto_measure_iInter_atTop (μ:=law p q)
    (fun i => (long_meas origin i).nullMeasurableSet) (diam_anti origin)
    ⟨0,measure_ne_top _ _⟩
  rw [z] at l
  simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal (by simp)).comp l
lemma diff_occ (p q : Bias) (n : ℕ) :
    occupied p q (n+1) = tailProb p q n - tailProb p q (n+1) := by
  unfold occupied exactDiam tailProb
  rw [Nat.add_sub_cancel,measureReal_sdiff (diam_anti _ (Nat.le_succ _)) (long_meas _ _)]
lemma occ_even (p q : Bias) {n : ℕ} (h : ¬Odd n) : occupied p q n = 0 := by
  have e : exactDiam origin n = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ u => h (exact_odd u)
  simp [occupied,e]
lemma paired_occ (p q : Bias) (n : ℕ) :
    ∃ k, n < k ∧ k ≤ n+2 ∧ Odd k ∧
      tailProb p q n - tailProb p q (n+2) = occupied p q k := by
  have a := diff_occ p q n
  have b := diff_occ p q (n+1)
  by_cases e : Odd (n+1)
  · have f : ¬Odd (n+2) := by rw [Nat.odd_iff] at *; omega
    have := occ_even p q f
    exact ⟨n+1,by omega,by omega,e,by linarith⟩
  · have f : Odd (n+2) := by simp only [Nat.odd_iff] at *; omega
    have := occ_even p q e
    exact ⟨n+2,by omega,by omega,f,by linarith⟩
lemma interval_mass (s : Scale (occupied p q) (delta-5/2) Odd) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(-gamma) ≤ tailProb p q n - tailProb p q (3*n) ∧
      tailProb p q n - tailProb p q (3*n) ≤ C*(n:ℝ)^(-gamma) := by
  have e : delta-5/2 = -gamma-1 := by unfold delta gamma; ring
  rw [e] at s
  obtain ⟨c,C,hc,hC,r⟩ := s
  obtain ⟨N,hN⟩ := eventually_atTop.1 r
  let t := -gamma-1
  have tn : t ≤ 0 := by unfold t gamma; linarith [alpha_bounds.1]
  refine ⟨c*3^t,C,by positivity,hC,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have hn' : 0 < (n:ℝ) := by positivity
  let f (i : ℕ) := tailProb p q (n+2*i)
  have bound (i : ℕ) (hi : i ∈ Finset.range n) :
      c * (3*(n:ℝ))^t ≤ f i - f (i+1) ∧ f i - f (i+1) ≤ C * (n:ℝ)^t := by
    have := Finset.mem_range.mp hi
    obtain ⟨k,g,u,hk,d⟩ := paired_occ p q (n+2*i)
    unfold f
    rw [show n+2*(i+1) = n+2*i+2 by omega,d]
    have l := hN k (by omega) hk
    have a : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show n ≤ k by omega)
    have b : (k:ℝ) ≤ 3*n := by exact_mod_cast (show k ≤ 3*n by omega)
    exact ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hn'.trans_le a) b tn) hc.le).trans l.1,
      l.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' a tn) hC.le)⟩
  have l := Finset.sum_le_sum (s:=Finset.range n) fun i hi => (bound i hi).1
  have u := Finset.sum_le_sum (s:=Finset.range n) fun i hi => (bound i hi).2
  have sum : ∑ i ∈ Finset.range n, (f i - f (i+1)) = tailProb p q n - tailProb p q (3*n) := by
    rw [Finset.sum_range_sub']
    simp [f,show n+2*n=3*n by omega]
  have eq : (n:ℝ)^t = (n:ℝ)^(-gamma)/n := by rw [show t = -gamma-1 from rfl,
    Real.rpow_sub hn',Real.rpow_one]
  simp only [sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hn'.le,eq] at l u
  constructor
  · refine le_trans (le_of_eq ?_) l; field_simp
  · refine le_trans u (le_of_eq ?_); field_simp
#print axioms interval_mass
end Corner
