import Concentration
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def mg (s : ℝ) (t : ℕ) (x : ℝ) := Real.exp (s*x + 8*s^2*t)
lemma mg_step {s a : ℝ} (h : |2*s| ≤ 1) (ha : 0 < a) (hb : a ≤ 1) (t : ℕ) (x : ℝ) :
    avg a (mg s t) x ≤ mg s (t+1) x := by
  have k := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  have l := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by simpa using h : |-(2*s)| ≤ 1))).2
  have g : 1+a*(Real.exp (2*s)+Real.exp (-(2*s))-2) ≤ Real.exp (8*s^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left
      (show Real.exp (2*s)+Real.exp (-(2*s))-2 ≤ 8*s^2 by nlinarith) ha.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg s)]
  have u := mul_le_mul_of_nonneg_left g (Real.exp_pos (s*x+8*s^2*t)).le
  unfold avg mg
  rw [show s*(x+2)+8*s^2*t=s*x+8*s^2*t+2*s by ring,
    show s*(x-2)+8*s^2*t=s*x+8*s^2*t+ -(2*s) by ring,
    show s*x+8*s^2*↑(t+1)=s*x+8*s^2*t+8*s^2 by push_cast; ring,
    Real.exp_add _ (2*s),Real.exp_add _ (-(2*s)),Real.exp_add _ (8*s^2)]
  linarith
def hit (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) :=
  {w : Pattern | ∃ j : ℕ, j ≤ t ∧ R ≤ s*((altitude w b (x+2*j):ℝ)-altitude w b x)}
lemma alt_real (b : Bool) (x : ℤ) : Measurable (fun w => (altitude w b x:ℝ)) :=
  (measurable_of_countable (fun a : ℤ => (a:ℝ))).comp (altitude_meas b x)
lemma hit_meas (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) : MeasurableSet (hit b x t s R) := by
  simp only [hit,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_const.mul
      ((alt_real b (x+2*j)).sub (alt_real b x))))
lemma peak_cap {p q : Bias} {b : Bool} {E : Set Pattern} (m : MeasurableSet E) {s : ℝ}
    (h : |2*s| ≤ 1) (t : ℕ) {x : ℤ} (e : x%2=0) {r : Pins} (l : ahead r b x) (z R : ℝ)
    (v : ∀ w ∈ E, w ∈ r.area → ∃ j : ℕ, j ≤ t ∧
      R ≤ s*(z+((altitude w b (x+2*j):ℝ)-altitude w b x))) :
    Cap p q E r (mg s t z / Real.exp R) := by
  have u := rate_bounds p q b
  have one (k : R ≤ s*z) : 1 ≤ mg s t z / Real.exp R := by
    rw [le_div_iff₀ (Real.exp_pos _),one_mul,mg,Real.exp_le_exp]
    exact k.trans (le_add_of_nonneg_right (by positivity))
  induction t generalizing x r z with
  | zero =>
    refine cap_terminal (by unfold mg; positivity) (fun w k g => one ?_)
    obtain ⟨j,hj,a⟩ := v w k g
    simpa [show j=0 by omega] using a
  | succ t ih =>
    by_cases g : R ≤ s*z
    · exact cap_terminal (by unfold mg; positivity) fun _ _ _ => one g
    have y : avg (rate p q b) (fun y => mg s t y / Real.exp R) z ≤
        mg s (t+1) z / Real.exp R := by
      apply le_trans _ (div_le_div_of_nonneg_right (mg_step h u.1 u.2 t z) (Real.exp_pos R).le)
      unfold avg; apply le_of_eq; ring
    apply cap_weaken _ y
    refine cap_pair m l _ _ fun i j => ih (by omega) (ahead_pair l i j) _ ?_ ?_
    case refine_2 =>
      intro k
      rw [le_div_iff₀ (Real.exp_pos _),one_mul,mg,Real.exp_le_exp]
      exact k.trans (le_add_of_nonneg_right (by positivity))
    intro w k f
    obtain ⟨a,c⟩ := pin_change l e f
    obtain ⟨n,hn,b'⟩ := v w k a
    cases n with
    | zero => exact (g (by simpa using b')).elim
    | succ n =>
      refine ⟨n,by omega,?_⟩
      rw [show x+2*↑(n+1)=x+2+2*↑n by omega] at b'
      rw [c]; push_cast
      convert b' using 2; ring
#print axioms peak_cap
end Corner.Bands

