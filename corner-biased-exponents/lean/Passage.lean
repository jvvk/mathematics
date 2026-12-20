import Conductance
open Filter
open scoped Topology
noncomputable section
namespace Corner
set_option maxHeartbeats 1500000
variable {p : ℝ} {H i : ℤ}
def miss (p : ℝ) (H : ℤ) (t : ℕ) (i : ℤ) :=
  resistance p i - resistance p H * success p H t i
lemma success_error (hp : 0 < p ∧ p < 1) (hh : 0 < H) (hi : 0 ≤ i) (u : i ≤ H) (t : ℕ) :
    0 ≤ miss p H t i ∧
    (t:ℝ) * (2*flux p) * miss p H t i ≤ resistance p H * barrierMass p H i := by
  have pos := resistance_pos hp hh
  have lower : 0 ≤ resistance p i := by simpa using (resistance_inc hp).monotone hi
  have upper := (resistance_inc hp).monotone u
  have B : 0 ≤ barrierMass p H i := mul_nonneg lower (sub_nonneg.mpr upper)
  induction t generalizing i with
  | zero =>
    simp only [miss,success,Nat.cast_zero,zero_mul]
    refine ⟨?_,mul_nonneg pos.le B⟩
    split <;> first | simp [show i = H by omega] | simpa using lower
  | succ t ih =>
    by_cases e : H ≤ i
    · rw [show i=H by omega]; simp [miss,success,barrierMass]
    by_cases z : i ≤ 0
    · rw [show i=0 by omega]; simp [miss,success,barrierMass,hh.not_ge]
    have useIH (j : ℤ) (a : 0 ≤ j) (b : j ≤ H) :
        0 ≤ miss p H t j ∧
        (t:ℝ) * (2*flux p) * miss p H t j ≤ resistance p H * barrierMass p H j := by
      have l : 0 ≤ resistance p j := by simpa using (resistance_inc hp).monotone a
      have k := (resistance_inc hp).monotone b
      apply ih a b <;> first | exact l | exact k | exact mul_nonneg l (sub_nonneg.mpr k)
    obtain ⟨r,r'⟩ := useIH (i+1) (by omega) (by omega)
    obtain ⟨s,s'⟩ := useIH (i-1) (by omega) (by omega)
    have a : 0 ≤ upProb p i := by unfold upProb; split <;> linarith
    have b : 0 ≤ 1-upProb p i := by unfold upProb; split <;> linarith
    have m : miss p H (t+1) i = upProb p i * miss p H t (i+1) +
        (1-upProb p i)*miss p H t (i-1) := by
      unfold miss
      rw [success,ite_eq_right e,ite_eq_right z]
      linear_combination -harmonic p i
    have k : miss p H (t+1) i ≤ resistance p H :=
      le_trans (sub_le_self _ (mul_nonneg pos.le (success_bound hp _ _ _).1)) upper
    refine ⟨by rw [m]; exact add_nonneg (mul_nonneg a r) (mul_nonneg b s),?_⟩
    rw [Nat.cast_succ,add_mul,add_mul]
    have g := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * flux p from
      mul_nonneg (by norm_num) (flux_pos hp).le)
    rw [one_mul]
    apply le_trans (add_le_add le_rfl g)
    rw [m]
    linear_combination (mul_le_mul_of_nonneg_left r' a) + (mul_le_mul_of_nonneg_left s' b) +
      resistance p H * barrier_shift p H i
lemma success_limit (hp : 0 < p ∧ p < 1) (hh : 0 < H) (hi : 0 ≤ i) (u : i ≤ H) :
    Tendsto (fun t => success p H t i) atTop (𝓝 (resistance p i / resistance p H)) := by
  have pos := resistance_pos hp hh
  have fp := flux_pos hp
  have L : Tendsto (fun t : ℕ => miss p H t i) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => (success_error hp hh hi u t).1)
      ?_ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < 2*flux p by positivity)) (a:=resistance p H * barrierMass p H i))
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (success_error hp hh hi u t).2)
  have r := ((tendsto_const_nhds (x:=resistance p i)).sub L).div_const (resistance p H)
  simpa [miss,mul_div_cancel_left₀ _ pos.ne'] using r
#print axioms success_limit
end Corner
