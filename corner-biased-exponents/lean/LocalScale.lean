import Bulk
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def UpperMass (p q : Bias) (o : Mark) (s : ℝ) :=
  ∃ (M : ℕ) (C : ℝ), 0<M ∧ 0<C ∧ ∀ᶠ L : ℕ in atTop, DecayAt p q o s C M (L^2)
def LowerMass (p q : Bias) (o : Mark) (s : ℝ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ L : ℕ in atTop,
    c ≤ (law p q).real (beyond o (16*L^2) univ) * ((↑(L^2):ℝ)^s)
def Up (f : ℕ → ℝ) (s : ℝ) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, Odd n → f n ≤ C*(n:ℝ)^(-(s+1))
def Down (f : ℕ → ℝ) (s : ℝ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, Odd n → c*(n:ℝ)^(-(s+1)) ≤ f n
lemma pick_lim {B : ℕ} (p : 0<B) : Tendsto (fun n : ℕ => (n/B).sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m*m*B)] with n h
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le p).mpr h)
variable {p q : Bias} {o : Mark} {s : ℝ}
lemma up_of_decay (d : UpperMass p q o s) (hs : 0<s) : Up (mass p q o) s := by
  obtain ⟨M,C,u,v,d⟩ := d
  refine ⟨1600*M^2*C/Real.exp (-512)*(68:ℝ)^(s+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 17,(pick_lim (by decide : 0<17)).eventually d] with n b e _
  let k := (n/17).sqrt^2
  obtain ⟨x,y⟩ := square_pick (by decide : 0<17) b
  have h := bin_sum e (n:=n) (by omega) u v
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have w : (n:ℝ)^(s+1) ≤ (68:ℝ)^(s+1)*((k:ℝ)^s*k) := by
    have a : (n:ℝ) ≤ 68*k := by exact_mod_cast y
    have z : 0 < k := by unfold k; omega
    rw [←Real.rpow_add_one (by positivity),←Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) a (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left w (show 0 ≤ mass p q o n from measureReal_nonneg))
  rw [mul_comm ((68:ℝ)^_),←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)
lemma choose_window {c C : ℝ} (hc : 0<c) (hs : 0<s) :
    ∃ R J : ℕ, 0<R ∧ C*(1/2:ℝ)^J ≤ c/4 ∧ C ≤ c/4 * ((R:ℝ)^2)^s := by
  have t : Tendsto (fun n : ℕ => ((n:ℝ)^2)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨R,x,y⟩ := ((eventually_gt_atTop 0).and (t.eventually (eventually_ge_atTop (C/(c/4))))).exists
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul C
  obtain ⟨J,z⟩ := (f.eventually (gt_mem_nhds (by linarith : C*0<c/4))).exists
  exact ⟨R,J,x,z.le,(div_le_iff₀' (by positivity)).mp y⟩
end Corner.Duration
