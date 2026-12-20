import Tail
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias}
lemma tail_of_occupied (s : Scale (occupied p q) (delta-5/2) Odd) :
    Scale (tailProb p q) (-gamma) (fun _ => True) := by
  obtain ⟨c,C,hc,hC,b⟩ := interval_mass s
  obtain ⟨N,hN⟩ := eventually_atTop.1 b
  have hg : 0 < gamma := half_pos alpha_bounds.1
  have r : (3:ℝ)^(-gamma) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K := C / (1-3^(-gamma))
  have k : 0 < K := div_pos hC (by linarith)
  have eq : K - K*3^(-gamma) = C := by
    rw [←mul_one K, mul_assoc K,one_mul,←mul_sub]
    exact div_mul_cancel₀ C (ne_of_gt (sub_pos.mpr r))
  refine ⟨c,K,hc,k,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  intro _
  constructor
  · exact (hN n hn).1.trans (sub_le_self _ measureReal_nonneg)
  have step (m : ℕ) (hm : n ≤ m) :
      tailProb p q m - K*(m:ℝ)^(-gamma) ≤ tailProb p q (3*m) - K*((3*m:ℕ):ℝ)^(-gamma) := by
    have h := (hN m (hn.trans hm)).2
    rw [←eq] at h
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
    linarith
  have many (j : ℕ) : ∃ m : ℕ, n ≤ m ∧ j ≤ m ∧
      tailProb p q n - K*(n:ℝ)^(-gamma) ≤ tailProb p q m - K*(m:ℝ)^(-gamma) := by
    induction j with
    | zero => exact ⟨n,le_rfl,Nat.zero_le _,le_rfl⟩
    | succ j ih =>
      obtain ⟨m,hm,u,v⟩ := ih
      exact ⟨3*m,by omega,by omega,v.trans (step _ hm)⟩
  by_contra! a
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((tail_zero p q).eventually
    (gt_mem_nhds (sub_pos.mpr a)))
  obtain ⟨m,_,u,v⟩ := many j
  exact (hj m u).not_ge (v.trans (sub_le_self _ (by positivity)))
theorem reduce_to_local (ho : Scale (occupied p q) (delta-5/2) Odd)
    (hi : Scale (intensity p q) (-5/2) Odd) : Result p q :=
  conclude (tail_of_occupied ho) ho hi
#print axioms reduce_to_local
end Corner
