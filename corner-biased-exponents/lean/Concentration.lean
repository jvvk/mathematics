import Pairs
open MeasureTheory Set
noncomputable section
namespace Corner.Bands
variable {a D : ℝ}
lemma major_init (x : ℝ) (hd : 128 ≤ D) (hx : x^2 ≤ D) :
    1 ≤ major a D 0 x := by
  have := show 0 < D by linarith
  simp only [major,smooth,kernel,Nat.cast_zero,mul_zero,add_zero,div_self (by positivity : D≠0),
    Real.log_one,div_one]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith
lemma cap_terminal {p q : Bias} {D : Set Pattern} {s : Pins} {x : ℝ}
    (h : 0 ≤ x) (v : ∀ w ∈ D, w ∈ s.area → 1 ≤ x) : Cap p q D s x := by
  by_cases z : (D ∩ s.area).Nonempty
  · obtain ⟨w,j,t⟩ := z
    exact (measureReal_mono inter_subset_right).trans
      (le_mul_of_one_le_left measureReal_nonneg (v w j t))
  · rw [Cap,Set.not_nonempty_iff_eq_empty.mp z,measureReal_empty]
    exact mul_nonneg h measureReal_nonneg
lemma concentrate {p q : Bias} {b : Bool} {D : ℝ} {E : Set Pattern}
    (m : MeasurableSet E) (hd : 128 ≤ D) (t : ℕ) {x : ℤ} (e : x%2=0)
    {s : Pins} (h : ahead s b x) (z : ℝ)
    (l : ∀ w ∈ E, w ∈ s.area →
      (z + ((altitude w b (x+2*t):ℝ) - altitude w b x))^2 ≤ D) :
    Cap p q E s (major (rate p q b) D t z) := by
  have hp := rate_bounds p q b
  have d : 0 < D := by linarith
  induction t generalizing x s z with
  | zero =>
    have y := lt_of_lt_of_le zero_lt_one (smooth_one hp.1 d 0)
    refine cap_terminal (by unfold major kernel; positivity) (fun w k v => major_init z hd ?_)
    simpa using l w k v
  | succ t ih =>
    apply cap_weaken _ (major_step hp.1 hp.2 hd t z)
    refine cap_pair m h _ _ fun u v => ih (by omega) (ahead_pair h u v) _ ?_
    intro w k g
    obtain ⟨j,r⟩ := pin_change h e g
    have a := l w k j
    rw [show x+2*↑(t+1)=x+2+2*↑t by omega] at a
    rw [r]
    push_cast
    convert a using 2
    ring
def narrow (b : Bool) (x : ℤ) (t : ℕ) (z D : ℝ) :=
  {w : Pattern | (z+((altitude w b (x+2*t):ℝ)-altitude w b x))^2 ≤ D}
lemma narrow_meas (b : Bool) (x : ℤ) (t : ℕ) (z D : ℝ) : MeasurableSet (narrow b x t z D) := by
  have g (i : ℤ) : Measurable (fun w => (altitude w b i:ℝ)) :=
    (measurable_of_countable (fun a : ℤ => (a:ℝ))).comp (altitude_meas b i)
  exact measurableSet_le ((measurable_const.add
    ((g (x+2*t)).sub (g x))).pow_const 2) measurable_const
theorem interval_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0)
    (t : ℕ) (z : ℝ) (hd : 128 ≤ D) :
    (law p q).real (narrow b x t z D) ≤ 2 / smooth (rate p q b) D t := by
  have l := concentrate (p:=p) (q:=q) (narrow_meas b x t z D) hd t e (b:=b)
    (s:=Pins.blank) (by simp [ahead,Pins.blank]) z (fun _ k _ => k)
  have h : 0 < D := by linarith
  have k : kernel (D+128*t) z ≤ 1 := by
    rw [kernel,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have j : (law p q).real (narrow b x t z D) ≤ major (rate p q b) D t z := by
    simpa [Cap,Pins.area,Pins.blank] using l
  exact j.trans (div_le_div_of_nonneg_right (by linarith)
    (zero_le_one.trans (smooth_one (rate_bounds ..).1 h t)))
#print axioms interval_bound
end Corner.Bands

