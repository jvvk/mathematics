import CountGrid
open Set Filter MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
lemma larger {p q : Bias} {B : ℝ} {M L : ℕ} (v : config p q B M) (u : M ≤ L) :
    config p q B L := by
  refine ⟨v.1,v.2.1.trans u,v.2.2.1,?_⟩
  intro b T ht
  have z : 0 < B := by linarith [v.1]
  have d : 0 < squared B T := by unfold squared; positivity
  have e := rate_bounds p q b
  apply le_trans _ (v.2.2.2 b T ht)
  apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le zero_lt_one (smooth_one e.1 d _))
  unfold smooth
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (div_pos e.1 (by norm_num)).le
  apply Real.log_le_log (by positivity)
  gcongr
lemma tuning {M L : ℕ} (h : 1 ≤ M) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∀ J ≤ L,
      ∃ t : ℕ, 1 ≤ t ∧ (n:ℝ)^2=4*↑(M^2:ℕ)*t^2*(16:ℝ)^J := by
  let n := (N+1)*(2*M*4^L)
  have a : 0 < 2*M*4^L := by positivity
  have g : N+1 ≤ n := Nat.le_mul_of_pos_right (N+1) a
  refine ⟨n,by omega,by omega,fun J t => ⟨(N+1)*4^(L-J),by exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩⟩
  unfold n
  push_cast
  rw [show (4:ℝ)^L = 4^(L-J)*4^J by rw [←pow_add,Nat.sub_add_cancel t],
    show (16:ℝ)^J = (4^J)^2 by rw [←pow_mul,mul_comm J,pow_mul]; norm_num]
  ring
lemma tail_sum (a : ℝ) (ha : 0 ≤ a) (J L : ℕ) :
    (∑ i ∈ Finset.Icc J L, a*(1/16:ℝ)^i) ≤ 2*a*(1/16:ℝ)^J := by
  let r := (1/16:ℝ)
  have t := (hasSum_geometric_of_lt_one (r:=r) (by norm_num [r]) (by norm_num [r])).mul_left (a*r^J)
  by_cases k : J ≤ L
  · have v : (∑ i ∈ Finset.Icc J L, a*(1/16:ℝ)^i) =
        ∑ i ∈ Finset.range (L-J+1), a*r^J*r^i := by
      refine Finset.sum_bij' (fun i _ => i-J) (fun i _ => J+i) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.mem_Icc,Finset.mem_range]; intros; omega
      · simp only [Finset.mem_Icc,Finset.mem_range]; intros; omega
      · simp only [Finset.mem_Icc]; intros; omega
      · intros; omega
      · intro i hi
        rw [mul_assoc,←pow_add,Nat.add_sub_of_le (Finset.mem_Icc.mp hi).1]
    rw [v]
    apply le_trans (t.summable.sum_le_tsum _ (fun _ _ => by unfold r; positivity))
    rw [t.tsum_eq]
    unfold r
    nlinarith [mul_nonneg ha (show 0 ≤ (1/16:ℝ)^J by positivity)]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge k),Finset.sum_empty]; positivity
#print axioms tuning
end Corner.Bands

