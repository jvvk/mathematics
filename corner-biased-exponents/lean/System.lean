import Sums
noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1500000
lemma abs_mul_of_nonneg_right (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : |a*b| = |a| * b := by rw [abs_mul,abs_of_nonneg hb]
lemma expansion {n : ℝ} (hn : 1 ≤ n) (j : ℕ) :
    let u := n/(n+1)
    0 ≤ n^2*(u^j-1)+n*j ∧ n^2*(u^j-1)+n*j ≤ (j:ℝ)^2 ∧
      0 ≤ n*(1-u^j) ∧ n*(1-u^j) ≤ j := by
  intro u
  have hn0 : 0 < n := by linarith
  have a : 0 ≤ u := by unfold u; positivity
  have b : u ≤ 1 := by unfold u; rw [div_le_one (by positivity)]; linarith
  have v : n*(1-u) = u := by unfold u; field_simp; ring
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    have h : n*(1-u^(j+1)) = n*(1-u^j) + u^(j+1) := by
      rw [pow_succ]; linear_combination u^j*v
    have l : 0 ≤ n*(1-u^(j+1)) := mul_nonneg hn0.le (sub_nonneg.mpr (pow_le_one₀ a b))
    have t : n*(1-u^(j+1)) ≤ (j:ℝ)+1 := by rw [h]; gcongr; exact ih.2.2.2; exact pow_le_one₀ a b
    have e : n^2*(u^(j+1)-1)+n*(j+1:ℝ) = (n^2*(u^j-1)+n*j)+n*(1-u^(j+1)) := by
      linear_combination -n*h
    rw [e]
    exact ⟨add_nonneg ih.1 l,by nlinarith [ih.2.1],l,t⟩

lemma component_error {n x w k : ℝ} {j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 5)
    (hx : 0 ≤ x) (hk : x ≤ k) :
    |(n/(n+1))^j*(x+w)-x-(4/15*k-j*x)/n| ≤
      (|n^2*w-4/15*n*k| + 30*k)/n^2 := by
  have h0 : 0 < n := by linarith
  have j5 : (j:ℝ) ≤ 5 := by exact_mod_cast hj
  have kp := hx.trans hk
  let u := n/(n+1)
  obtain ⟨a,b,c,d⟩ := expansion hn j
  have eq : ((n/(n+1))^j*(x+w)-x-(4/15*k-j*x)/n)*n^2 =
      u^j*(n^2*w-4/15*n*k)+(n^2*(u^j-1)+n*j)*x-(n*(1-u^j))*(4/15*k) := by
    change (u^j*(x+w)-x-(4/15*k-j*x)/n)*n^2 = _
    field_simp; ring
  have up : 0 ≤ u^j := pow_nonneg (by unfold u; positivity) _
  have ul : u^j ≤ 1 := pow_le_one₀ (by unfold u; positivity)
    (by unfold u; rw [div_le_one (by positivity)]; linarith)
  rw [le_div_iff₀ (by positivity),←abs_mul_of_nonneg_right _ (sq_nonneg n),eq]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg up,abs_of_nonneg (mul_nonneg a hx),
    abs_of_nonneg (mul_nonneg c (by positivity : 0 ≤ 4/15*k))]
  have j25 : (j:ℝ)^2 ≤ 25 := by nlinarith
  linarith [mul_le_of_le_one_left (abs_nonneg (n^2*w-4/15*n*k)) ul,
    mul_le_mul (b.trans j25) hk hx (by norm_num : (0:ℝ) ≤ 25),
    mul_le_mul_of_nonneg_right (d.trans j5) kp]

variable {w : ℕ → ℝ}
lemma res_bound (h : Rec w) {n : ℕ} (hn : 0 < n) :
    smallVec (residual (running w) n)
      ((|defect w n|+30*massSum w n)/(n:ℝ)^2) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ⟨⟨_,b,c,d⟩,pos,_⟩ := running_bound h n
  have step (j : ℕ) (hj : j ≤ 5) (hb : |moment w j n| ≤ massSum w n) :
      |moment w j (n+1) - moment w j n - (4/15*massSum w n - j*moment w j n)/n| ≤
        (|defect w n|+30*massSum w n)/(n:ℝ)^2 := by
    rw [moment_step n j hn]
    exact component_error hn1 hj (mom_bds h j n).1 ((le_abs_self _).trans hb)
  refine ⟨?_,by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 2 (by decide) b,
    by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 3 (by decide) c,
    by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 5 (by decide) d⟩
  change |(4 - ∑ i ∈ Finset.range (n+1), w i) - (4 - ∑ i ∈ Finset.range n, w i) -
    (-4/15*massSum w n)/n| ≤ _
  rw [Finset.sum_range_succ,le_div_iff₀ (by positivity),
    ←abs_mul_of_nonneg_right _ (sq_nonneg _)]
  refine le_trans (b:=|defect w n|) ?_ (le_add_of_nonneg_right (by positivity))
  apply le_of_eq
  conv => rhs; rw [←abs_neg]
  congr 1
  unfold defect
  field_simp; ring
lemma first_system (h : Rec w) : Syst (running w) (fun _ => 1) := by
  obtain ⟨C,hp,B⟩ := h.estimate
  refine ⟨C*33+30*28,by positivity,?_⟩
  filter_upwards [B,eventually_gt_atTop 0] with n hn hn0
  have b := (running_bound h n).2.2
  have t : (|defect w n|+30*massSum w n)/(n:ℝ)^2 ≤ (C*33+30*28)*1/(n:ℝ)^2 := by
    gcongr
    nlinarith [budget_bound h n hn0]
  obtain ⟨a,b,c,d⟩ := res_bound h hn0
  exact ⟨a.trans t,b.trans t,c.trans t,d.trans t⟩
end Corner

