import LeanProofs.NgonHalfDisc.Cap
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ}
def monoX (e : Fin (k+1) → ℕ) (y : Vec k) := ∏ i, X y i ^ e i

lemma cont_mono (e : Fin (k+1) → ℕ) : Continuous (monoX e) :=
  continuous_finsetProd _ fun i _ => ((continuous_full i).div_const _).pow _

lemma int_mono (e : Fin (k+1) → ℕ) : Integrable (monoX e) (law k) := by
  apply (integrable_const (1:ℝ)).mono' (cont_mono e).aestronglyMeasurable
  filter_upwards [ae_simplex] with y hy
  rw [Real.norm_eq_abs,monoX,Finset.abs_prod]
  apply le_trans (Finset.prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun i _ => abs_nonneg _) ?_)
  · simp
  intro i _
  rw [abs_of_nonneg (pow_nonneg (X_nonneg hy i) _)]
  exact pow_le_one₀ (X_unit hy i).1 (X_unit hy i).2

lemma den_add (k d j : ℕ) : den (k:ℝ) (d+j) = den k d * den (↑(k+d):ℝ) j := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    rw [← Nat.add_assoc,den,ih,den.eq_2 _ j]; push_cast; ring

lemma mono_step (e : Fin (k+1) → ℕ) (h : e 0 ≠ 0) :
    let v := Function.update e 0 0
    den k (∑ i, e i) * (∫ y, monoX e y ∂law k) =
      (e 0).factorial * (den k (∑ i, v i) * ∫ y, monoX v y ∂law k) := by
  let v := Function.update e 0 0
  let d := ∑ i, v i
  have hv (x : Vec k) : monoX v x = ∏ i : Fin k, (x i/turn)^e i.succ := by
    simp [monoX,v,Fin.prod_univ_succ,X,full,join]
  have hom (c : ℝ) (x : Vec k) : monoX v (c • x) = c^d*monoX v x := by
    have hd : d = ∑ i : Fin k, e i.succ := by simp [d,v,Fin.sum_univ_succ]
    rw [hv,hv,hd,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    simp [mul_div_assoc,mul_pow]
  have he (x : Vec k) : monoX e x = X x 0 ^ e 0 * monoX v x := by
    rw [hv,monoX,Fin.prod_univ_succ]; simp [X,full,join]
  have hd : ∑ i, e i = d + e 0 := by simp [d,v,Fin.sum_univ_succ,add_comm]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
  change _ = (e 0).factorial * (den k d * ∫ y, monoX v y ∂law k)
  simp_rw [hd,he,hj]
  rw [weighted_beta j d _ (int_mono v) hom,den_add,← den_step,Nat.factorial_succ]
  have hb := beta_formula (k+d) j
  rw [eq_div_iff (ne_of_gt (lt_of_lt_of_le (by positivity) (den_ge (by positivity) j)))] at hb
  rw [Nat.cast_mul,Nat.cast_succ,← hb]; ring

lemma mono_swap (e : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    (∫ y, monoX (e ∘ Equiv.swap 0 i) y ∂law k) = ∫ y, monoX e y ∂law k := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have h := integral_map (μ := law k) (exchange_law i).measurable.aemeasurable
      (cont_mono e).aestronglyMeasurable
    rw [(exchange_law i).map_eq] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards with y
    rw [monoX,← Equiv.prod_comp (Equiv.swap 0 i.succ) (fun j => X y j ^
      (e ∘ Equiv.swap 0 i.succ) j)]
    simp [monoX,X,full_exchange]

theorem dirichlet_moment (e : Fin (k+1) → ℕ) :
    den k (∑ i, e i) * (∫ y, monoX e y ∂law k) = ∏ i, ((e i).factorial : ℝ) := by
  suffices ∀ n : ℕ, ∀ a : Fin (k+1) → ℕ, ∑ i, a i = n →
      den k n * (∫ y, monoX a y ∂law k) = ∏ i, ((a i).factorial : ℝ) from this _ e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha
    by_cases h : ∑ i, a i = 0
    · have he (i) := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (a i))).mp h
        i (Finset.mem_univ _)
      simp [← ha,monoX,he,den]
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    let b := a ∘ Equiv.swap 0 i
    let v := Function.update b 0 0
    have hb : ∑ j, b j = n := (Equiv.sum_comp _ a).trans ha
    have h₀ : b 0 ≠ 0 := by simpa [b] using hi
    have hv : ∑ j, v j < n := by
      rw [← hb]
      simp [v,Fin.sum_univ_succ,Nat.pos_of_ne_zero h₀]
    have hs := mono_step b h₀
    change _ = (b 0).factorial * (den k (∑ j, v j) * ∫ y, monoX v y ∂law k) at hs
    rw [hb,ih _ hv v rfl] at hs
    rw [← mono_swap a i,← Equiv.prod_comp (Equiv.swap 0 i) (fun j => ((a j).factorial:ℝ))]
    change den k n * (∫ y, monoX b y ∂law k) = ∏ j, ((b j).factorial : ℝ)
    rw [hs]
    simp [Fin.prod_univ_succ,v]

def powers {h : ℕ} (d : Fin h → ℕ) (f : Fin h → Fin (k+1)) (j : Fin (k+1)) :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = j), d i

theorem power_sum_moment (k h : ℕ) (d : Fin h → ℕ) :
    den k (∑ i, d i) * (∫ y, ∏ i, S (d i) y ∂law k) =
      ∑ f : Fin h → Fin (k+1), ∏ j, ((powers d f j).factorial : ℝ) := by
  have he (y : Vec k) : ∏ i, S (d i) y = ∑ f : Fin h → Fin (k+1), monoX (powers d f) y := by
    unfold S
    rw [Fintype.prod_sum (κ := fun _ => Fin (k+1)) (fun i j => X y j ^ d i)]
    apply Finset.sum_congr rfl; intro f _
    rw [← Finset.prod_fiberwise Finset.univ f (fun i => X y (f i)^d i)]
    apply Finset.prod_congr rfl; intro j _
    rw [powers,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [he]
  rw [integral_finsetSum _ (fun f _ => int_mono _),Finset.mul_sum]
  apply Finset.sum_congr rfl; intro f _
  have ht : ∑ j, powers d f j = ∑ i, d i := Finset.sum_fiberwise _ f d
  rw [← ht,dirichlet_moment]
end Ngon
