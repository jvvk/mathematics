import Mathlib
open Finset
namespace OrderedCuts
set_option maxHeartbeats 800000
variable {E : Type*} [Fintype E] [Nonempty E]

theorem no_zero {q z c₀ c m : ℝ} (hp : 0 < c₀) (hc : c₀ ≤ c)
    (hz : 0 ≤ z) (hq : 0 ≤ q)
    (htest : q * (1 + z*(1+1/(2*c₀))) < 1)
    (hmax : m ≤ c+1/2+q*m) (hmin : c ≤ z*(q*m)) : False := by
  have hq' : q < 1 := lt_of_le_of_lt
    (le_mul_of_one_le_right hq (le_add_of_nonneg_right (by positivity))) htest
  have h₁ : c₀ * (1-q) > z*q*(c₀+1/2) := by
    field_simp at htest
    linarith
  have h₂ : 0 < (1-q)-z*q := by
    by_contra! h
    nlinarith [mul_nonneg hz hq, mul_nonpos_of_nonneg_of_nonpos hp.le h]
  have h₃ : c*(1-q) > z*q*(c+1/2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) h₂.le]
  nlinarith [mul_le_mul_of_nonneg_left hmax (mul_nonneg hz hq),
    mul_le_mul_of_nonneg_right hmin (sub_nonneg.mpr hq'.le)]

omit [Nonempty E] in
lemma sum_upper {x f : E → ℝ} {M : ℝ} (h : ∀ e, x e ≤ M) (hf : ∀ i, 0 ≤ f i) :
    ∑ j, f j*x j ≤ (∑ j, f j)*M := by
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hf i)

-- The equation is divided by h, with x(e) = (L+sρ(e))g(e).
structure Equation (x : E → ℝ) (q z t c₀ : ℝ) where
  a : E → ℝ
  P : E → E → ℝ
  Q : E → E → ℝ
  R : E → E → ℝ
  b : E → ℝ
  c : ℝ
  lower : c₀ ≤ c
  posP : ∀ i j, 0 ≤ P i j
  posQ : ∀ i j, 0 ≤ Q i j
  posR : ∀ i j, 0 ≤ R i j
  bnd : ∀ i, b i ∈ Set.Icc (0:ℝ) (1/2)
  diag : ∀ i, t + (∑ j, P i j) ≤ a i
  loss : ∀ i, (∑ j, Q i j) ≤ t*q
  avg : ∀ i, (∑ j, R i j) ≤ t*q
  eqn : ∀ i, a i * x i = (∑ j, P i j * x j) + c + b i +
    (∑ j, R i j * x j) - z * (∑ j, Q i j * x j)

theorem strict {x : E → ℝ} {q z t c₀ : ℝ} (hp : 0 < c₀) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (htest : q * (1 + z*(1+1/(2*c₀))) < 1)
    (H : Equation x q z t c₀) (hx : ∀ i, 0 ≤ x i) (i : E) : 0 < x i := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ x univ_nonempty
  have h : ∀ j, x j ≤ x k := fun j => hk j (mem_univ _)
  have pos (f : E → ℝ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ ∑ j, f j*x j :=
    sum_nonneg fun j _ => mul_nonneg (hf j) (hx j)
  by_contra! hn
  have hi := le_antisymm hn (hx i)
  apply no_zero (m:=t*x k) hp H.lower hz hq htest
  · have P := sum_upper h (H.posP k)
    have R := (sum_upper h (H.posR k)).trans (mul_le_mul_of_nonneg_right (H.avg k) (hx k))
    have D := mul_le_mul_of_nonneg_right (H.diag k) (hx k)
    rw [H.eqn k] at D
    linarith [mul_nonneg hz (pos _ (H.posQ k)), (H.bnd k).2]
  · have K := H.eqn i
    rw [hi,mul_zero] at K
    have Q := (sum_upper h (H.posQ i)).trans (mul_le_mul_of_nonneg_right (H.loss i) (hx k))
    linarith [mul_le_mul_of_nonneg_left Q hz, (H.bnd i).1,
      pos _ (H.posP i), pos _ (H.posR i)]

theorem interpolate {x : ℝ → E → ℝ} {q z c₀ : ℝ}
    (hp : 0 < c₀) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (htest : q * (1 + z*(1+1/(2*c₀))) < 1)
    (h0 : ∀ i, 0 < x 0 i)
    (hcont : ∀ i, ContinuousOn (fun t => x t i) (Set.Icc 0 1))
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ i, 0 ≤ x t i) → Nonempty (Equation (x t) q z t c₀))
    (i : E) : 0 < x 1 i := by
  let m := fun t => univ.inf' univ_nonempty (x t)
  have hm : ContinuousOn m (Set.Icc (0:ℝ) 1) :=
    ContinuousOn.finset_inf'_apply (f := fun i t => x t i) univ_nonempty fun i _ => hcont i
  have hm0 : 0 < m 0 := (lt_inf'_iff _).mpr fun j _ => h0 j
  by_contra! hi
  have hm1 : m 1 ≤ 0 := (inf'_le _ (mem_univ i)).trans hi
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' zero_le_one hm (show (0:ℝ) ∈ Set.Icc (m 1) (m 0) from ⟨hm1,hm0.le⟩)
  have hx : ∀ j, 0 ≤ x t j := fun j => h ▸ (show m t ≤ x t j from inf'_le _ (mem_univ j))
  obtain ⟨A⟩ := H t ht hx
  have hp' : 0 < m t := (lt_inf'_iff _).mpr fun j _ => strict hp hz hq htest A hx j
  exact hp'.ne h.symm
omit [Nonempty E] in
theorem exchange [DecidableEq E] (u : E) (P : E → E → ℝ)
    (sym : ∀ i j, P i j = P j i) (diag : ∀ i, P i i = 0) (v : E → ℝ) :
    let h : ℝ := Fintype.card E
    let B := fun i => v i + ∑ j, P i j
    let g := fun i => 1 + h*v i - B i
    let G := 1 + h*v u - ∑ i, v i
    h*g u - ∑ i, g i = h*G - (∑ i ∈ univ.erase u, (1+h*P i u-B i)) - g u := by
  intro h B g G
  let f := fun i => 1+h*P i u-B i
  have ht : (∑ i ∈ univ.erase u, (1+h*P i u-B i)) = (∑ i, f i) - f u :=
    eq_sub_of_add_eq (sum_erase_add _ f (mem_univ u))
  rw [ht]
  have hv : (∑ i, P i u) = ∑ i, P u i := sum_congr rfl (fun i _ => sym i u)
  dsimp only [f,g,G]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, hv, diag, sum_const, card_univ, nsmul_eq_mul]
  unfold B h
  ring

omit [Nonempty E] in
theorem row_identity {J : Type*} [Fintype J] (u : E)
    (p : J → ℝ) (X : J → E → ℝ) (Y : J → ℝ) (loss : E → ℝ)
    (G C D r : ℝ)
    (col : ∀ i, ∑ j, p j * X j i = C - loss i)
    (inc : loss u = r*G+D)
    (swap : ∀ j, (Fintype.card E : ℝ) * X j u - ∑ i, X j i =
      (Fintype.card E : ℝ) * G - Y j - X j u) :
    let h : ℝ := Fintype.card E
    (h * (∑ j, p j) + (h+1)*r)*G =
        (∑ j, p j*Y j) + C + (∑ i, loss i) - (h+1)*D := by
  intro h
  have W : (∑ j, (h * (p j * X j u) - ∑ i, p j * X j i)) =
      ∑ j, (p j * (h*G) - p j * Y j - p j * X j u) := by
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    unfold h
    linear_combination p j * swap j
  simp only [sum_sub_distrib] at W
  rw [← mul_sum,sum_comm, ← sum_mul] at W
  simp only [col, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at W
  rw [inc] at W
  unfold h at *
  linear_combination -W
#print axioms exchange
#print axioms row_identity
#print axioms interpolate
end OrderedCuts
