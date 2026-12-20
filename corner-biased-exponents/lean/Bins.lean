import Spread
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def narrow (k M j : ℕ) := {h : ℕ | 0<h ∧ M*h^2*j ≤ k}
def DecayAt (p q : Bias) (o : Mark) (s C : ℝ) (M k : ℕ) :=
  ∀ j : ℕ, (law p q).real (beyond o (16*k) (narrow k M j)) * (k:ℝ)^s ≤ C*(1/2:ℝ)^j
variable {p q : Bias} {o : Mark} {k M n : ℕ} {s C : ℝ}
lemma beyond_mono {i j : ℕ} {S T : Set ℕ} (a : j ≤ i)
    (b : ∀ h ∈ S, 0<h → h ∈ T) : beyond o i S ⊆ beyond o j T := by
  rintro w ⟨m,u,v⟩
  obtain ⟨h,x,y⟩ := cell_mem.mp v
  exact ⟨m,a.trans_lt u,cell_mem.mpr ⟨h,b h x (record_valid y).2,y⟩⟩
lemma DecayAt.total (d : DecayAt p q o s C M k) :
    (law p q).real (beyond o (16*k) univ) * (k:ℝ)^s ≤ C := by
  have v := d 0
  rw [pow_zero,mul_one] at v
  refine le_trans (mul_le_mul_of_nonneg_right (measureReal_mono ?_ (measure_ne_top _ _)) (by positivity)) v
  exact beyond_mono le_rfl fun h _ x => ⟨x,by simp⟩
lemma geom_cost (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j:ℝ)+1)*(1/2:ℝ)^j ≤ 4 := by
  let f := fun j : ℕ => (2*(j:ℝ)+4)*(1/2:ℝ)^j
  have e (j : ℕ) : ((j:ℝ)+1)*(1/2:ℝ)^j = f j - f (j+1) := by
    unfold f
    rw [pow_succ]; push_cast; ring
  simp_rw [e]
  rw [Finset.sum_range_sub']
  have v : 0 ≤ f N := by unfold f; positivity
  exact (sub_le_self _ v).trans (by norm_num [f])
lemma bin_est (d : DecayAt p q o s C M k) (a : 16*k<n)
    {j t : ℕ} (b : t < M) :
    (law p q).real (cells o n (stratum k (M*j+t))) *
      (Real.exp (-512) * k * (k:ℝ)^s) ≤ 400*M*C*(((j:ℝ)+1)*(1/2:ℝ)^j) := by
  have sub : beyond o (16*k) (stratum k (M*j+t)) ⊆ beyond o (16*k) (narrow k M j) := by
    apply beyond_mono le_rfl
    rintro h ⟨u,v⟩ _
    refine ⟨u,?_⟩
    rw [show M*h^2*j=M*j*h^2 by ring]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
  have v := spread p q o k (M*j+t) n a
  have x : ((↑(M*j+t):ℝ)+1) ≤ M*((j:ℝ)+1) := by
    exact_mod_cast (show M*j+t+1 ≤ M*(j+1) by rw [Nat.mul_add]; omega)
  rw [show 400*(M:ℝ)*C*(((j:ℝ)+1)*(1/2:ℝ)^j)=
      400*(M*((j:ℝ)+1))*(C*(1/2:ℝ)^j) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left (d j) (by positivity))
  have z := mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ)≤400))
    (measureReal_mono sub (measure_ne_top (law p q) _)) measureReal_nonneg (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (v.trans z) (show 0 ≤ (k:ℝ)^s by positivity)]
end Corner.Duration
