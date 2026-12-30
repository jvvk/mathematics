import LeanProofs.NgonHalfDisc.Bounds
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {z : ℝ}

-- Layer integration for an arbitrary C¹ test function.
lemma test_tail (hz : 0 ≤ z) (hu : z < 1) (d : ℕ) (f : Vec k → ℝ)
    (hi' : Integrable f (law k)) (hf : ∀ c x, f (c • x) = c^d*f x)
    (u v : ℝ → ℝ) (hc : ContinuousOn v (Icc z 1))
    (hd : ∀ t ∈ Icc z 1, HasDerivAt u (v t) t) :
    (∫ y, above z u (X y 0) * f y ∂law k) =
    (u z*(1-z)^(k+d) + ∫ s in z..1, v s * (1-s)^(k+d)) * ∫ y, f y ∂law k := by
  let g := fun s : ℝ => {y : Vec k | s < X y 0}.indicator (fun y => v s * f y)
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioo z 1)).prod (law k)) := by
    have h : IntegrableOn v (Ioo z 1) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hm : MeasurableSet {p : ℝ × Vec k | p.1 < X p.2 0} :=
      measurableSet_lt measurable_fst (((continuous_full 0).div_const turn).measurable.comp
        measurable_snd)
    exact (h.integrable.mul_prod hi').indicator hm
  have hs : (∫ s in Ioo z 1, ∫ y, g s y ∂law k) =
      (∫ s in z..1, v s*(1-s)^(k+d))*∫ y, f y ∂law k := by
    rw [intervalIntegral.integral_of_le hu.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s h
    unfold g
    dsimp only
    rw [integral_indicator (show MeasurableSet {y : Vec k | s < X y 0} from
      measurableSet_lt measurable_const ((continuous_full 0).div_const turn).measurable),
      integral_const_mul,homogeneous_tail f d hf (hz.trans h.1.le) h.2,mul_assoc]
  have hm : MeasurableSet {y : Vec k | z < X y 0} :=
    measurableSet_lt measurable_const ((continuous_full 0).div_const turn).measurable
  have he : u z*(1-z)^(k+d)*(∫ y, f y ∂law k) =
      ∫ y, {y : Vec k | z < X y 0}.indicator (fun y => u z*f y) y ∂law k := by
    rw [integral_indicator hm,integral_const_mul,homogeneous_tail f d hf hz hu,mul_assoc]
  rw [add_mul,he,← hs,integral_integral_swap hi]
  have hj : Integrable (fun y => ∫ s in Ioo z 1, g s y) (law k) := hi.integral_prod_right
  rw [← integral_add ((hi'.const_mul _).indicator hm) hj]
  apply integral_congr_ae
  filter_upwards [ae_simplex] with y hy
  have eq : (fun s => g s y) = (Iio (X y 0)).indicator (fun s => v s*f y) := by
    ext s; simp [g,indicator]
  have hx := (X_unit hy 0).2
  have ht : Ioo z 1 ∩ Iio (X y 0) = Ioo z (X y 0) := by
    ext s; simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hx⟩,h.2⟩⟩
  rw [eq,setIntegral_indicator measurableSet_Iio,ht,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  by_cases h : z < X y 0
  · have hsub : uIcc z (X y 0) ⊆ Icc z 1 := by
      rw [uIcc_of_le h.le]; exact Icc_subset_Icc le_rfl hx
    rw [← intervalIntegral.integral_of_le h.le,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hd t (hsub ht)) (hc.mono hsub).intervalIntegrable,
      above,indicator_of_mem (show X y 0 ∈ Ioi z from h),
      indicator_of_mem (show y ∈ {x | z < X x 0} from h)]
    ring
  simp [above,indicator,h]

def capPower (k : ℕ) (t : ℝ) := (2/(1+t))^(k+1)
theorem cap_exact (k : ℕ) (hz : 0 ≤ z) (hu : z < 1) :
    (∫ y, above z (capPower k) (X y 0) ∂law k) = (1-z)^k*(2/(1+z))^k := by
  let v := fun t : ℝ => (k+1:ℝ)*(2/(1+t))^k*(-2/(1+t)^2)
  have hv : ContinuousOn v (Icc z 1) := by
    unfold v; fun_prop (disch := intro x hx; have hx₁ := hz.trans hx.1; positivity)
  have hd (t : ℝ) (ht : t ∈ Icc z 1) : HasDerivAt (capPower k) (v t) t := by
    have hp : 0 < 1+t := by linarith [ht.1]
    unfold capPower v
    convert ((hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id' t).const_add 1) hp.ne').pow (k+1) using 1
    norm_num
  have h := test_tail hz hu 0 (fun _ : Vec k => 1) (integrable_const _) (by simp)
    (capPower k) v hv hd
  simp only [mul_one,integral_const,probReal_univ,one_smul,Nat.add_zero] at h
  let F := fun t : ℝ => (2:ℝ)^k*((1-t)/(1+t))^(k+1)
  have hF (t : ℝ) (ht : t ∈ uIcc z 1) : HasDerivAt F (v t*(1-t)^k) t := by
    rw [uIcc_of_le hu.le] at ht
    have hp : 0 < 1+t := by linarith [ht.1]
    have hh := hasDerivAt_id' t
    unfold F v
    convert ((((hh.const_sub 1).div (hh.const_add 1) hp.ne').pow (k+1)).const_mul
      ((2:ℝ)^k)) using 1
    norm_num [div_pow]; ring
  have hc : ContinuousOn (fun t => v t*(1-t)^k) (uIcc z 1) := by
    rw [uIcc_of_le hu.le]; exact hv.mul (by fun_prop)
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  unfold F capPower
  rw [sub_self,zero_div,zero_pow (by omega),mul_zero,pow_succ,pow_succ,div_pow,div_pow]
  field_simp; ring

def boost (m : ℕ) (x : ℝ) := ca m+2*cb m*x^3+3*cc m*x^6
def gainAvg (m k : ℕ) (z : ℝ) := ca m+2*cb m*tilted k 3 z+3*cc m*tilted k 6 z
def gain (k : ℕ) (z : ℝ) :=
  avgMajor (k+1) (tilted k 3 z) (tilted k 6 z) (tilted k 9 z) - (2/(1+z))^k +
  (1-z)^3*gainAvg (k+1) (k+3) z * (6/den ((k:ℝ)+1) 2 - xp k 3)

lemma above_base (k : ℕ) (hz : 0 ≤ z) (hu : z < 1) (f : ℝ → ℝ) :
    (∫ y, above z f (X y 0) ∂law k) = (1-z)^k * ∫ y, f (z+(1-z)*X y 0) ∂law k := by
  have e : (fun y : Vec k => above z f (X y 0)) =
      {y | z < X y 0}.indicator (fun y => f (X y 0)) := by
    ext y; simp [above,indicator]
  rw [e,integral_indicator (show MeasurableSet {y : Vec k | z < X y 0} from
    measurableSet_lt measurable_const ((continuous_full 0).div_const _).measurable),
    cap_scale hz hu]

lemma expected_boost (m k : ℕ) (hz : 0 ≤ z) (hu : z < 1) :
    (∫ y, above z (boost m) (X y 0) ∂law k) = (1-z)^k * gainAvg m k z := by
  have h₁ : Integrable (fun y => ca m+2*cb m*(z+(1-z)*X y 0)^3) (law k) :=
    (integrable_const _).add ((int_tilted k 3 z).const_mul _)
  rw [above_base k hz hu, gainAvg]
  unfold boost
  rw [integral_add h₁ ((int_tilted k 6 z).const_mul _),
    integral_add (integrable_const _) ((int_tilted k 3 z).const_mul _),
    integral_const_mul,integral_const_mul,mean_tilted,mean_tilted,
    integral_const,probReal_univ,one_smul]

lemma weighted_boost (m k : ℕ) (hz : 0 ≤ z) (hu : z < 1) :
    (∫ y, above z (boost m) (X y 0)*(S 3 y-X y 0^3) ∂law k) =
    (1-z)^(k+3)*gainAvg m (k+3) z*(6/den ((k:ℝ)+1) 2 - xp k 3) := by
  let v := fun t : ℝ => 2*cb m*(3*t^2)+3*cc m*(6*t^5)
  have hc : ContinuousOn v (Icc z 1) := by unfold v; fun_prop
  have hd (t) (_ : t ∈ Icc z 1) : HasDerivAt (boost m) (v t) t := by
    unfold boost v
    convert (((hasDerivAt_pow 3 t).const_mul (2*cb m)).const_add (ca m)).add
      ((hasDerivAt_pow 6 t).const_mul (3*cc m)) using 1
  have hi := (int_S 3 k).sub (int_X 3 0)
  have hf (c : ℝ) (y : Vec k) : S 3 (c • y)-X (c • y) 0^3 = c^3*(S 3 y-X y 0^3) := by
    have he (x : Vec k) : S 3 x-X x 0^3 = ∑ i, (x i / turn)^3 := by
      rw [S,Fin.sum_univ_succ]; simp [X,full,join]
    rw [he,he,Finset.mul_sum]
    simp [mul_div_assoc,mul_pow]
  have h := test_tail hz hu 0 (fun _ : Vec (k+3) => 1) (integrable_const _) (by simp)
    (boost m) v hc hd
  simp only [mul_one,integral_const,probReal_univ,one_smul,Nat.add_zero] at h
  rw [test_tail hz hu 3 (fun y => S 3 y-X y 0^3) hi hf _ v hc hd,← h,
    expected_boost m (k+3) hz hu,integral_sub (int_S 3 k) (int_X 3 0),
    moment_formula k 2,mean_power]
  norm_num [Nat.factorial]
end Ngon
