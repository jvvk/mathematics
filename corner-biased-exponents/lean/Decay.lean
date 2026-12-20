import Target
noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1200000
def decay (x : ℕ → ℝ) (r : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |x n| ≤ C / (n:ℝ)^r
def linearDecay (x : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |x n| ≤ C / (n:ℝ)
def modeError (x : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  x (n+1) - (1-r/(n:ℝ))*x n
def Approx (x : ℕ → ℝ) (r : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |modeError x r n| ≤ K/(n:ℝ)^2

lemma lowerRatio {n r : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (n-1)^r ≤ n^r*(1-r/n) := by
  have n0 : 0 < n := by linarith
  have t : -1 ≤ -1/n := by rw [le_div_iff₀ n0]; linarith
  have a := rpow_one_add_le_one_add_mul_self t hr hu
  rw [show n-1=n*(1+ -1/n) by field_simp; ring,
    Real.mul_rpow n0.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (by convert a using 1; ring) (by positivity)

lemma upperRatio {n r : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (n+1)^r * (1-r/n) ≤ n^r := by
  have n0 : 0 < n := by linarith
  have t : -1 ≤ 1/n := by linarith [show 0 < 1/n by positivity]
  have a := rpow_one_add_le_one_add_mul_self t hr hu
  have p : 0 ≤ 1-r/n := sub_nonneg.mpr ((div_le_one n0).mpr (by linarith))
  rw [show n+1=n*(1+1/n) by field_simp,Real.mul_rpow n0.le (by positivity),mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_right a p).trans ?_)
  rw [←mul_div_assoc,mul_one]
  nlinarith [sq_nonneg (r/n)]

lemma barrier {n r K : ℝ} (hn : 4 ≤ n) (hr : r ≤ 1/2) (hp : 0 < K) :
    4*K/(n+1)+K/n^2 ≤ (1-r/n)*(4*K/n) := by
  have n0 : 0 < n := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ n+1 by linarith)]

lemma abs_step {x : ℕ → ℝ} {r K : ℝ} {n : ℕ} (hn : 5 ≤ (n:ℝ)) (hr : r ≤ 5)
    (h : |modeError x r n| ≤ K/(n:ℝ)^2) :
    |x (n+1)| ≤ (1-r/n)*|x n|+K/(n:ℝ)^2 := by
  have t : 0 ≤ 1-r/n := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  have b := abs_add_le ((1-r/n)*x n) (modeError x r n)
  rw [show (1-r/n)*x n + modeError x r n = x (n+1) by unfold modeError; ring,
    abs_mul,abs_of_nonneg t] at b
  exact b.trans (by gcongr)

lemma slow_bound {x : ℕ → ℝ} {r : ℝ} (h : Approx x r) (hr : alpha ≤ r) (hu : r ≤ 5) :
    decay x alpha := by
  obtain ⟨K,hp,B⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  let C := ((N:ℝ)^alpha)*(|x N|+4*K/N)+1
  refine ⟨C,by unfold C; positivity,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn
  have st (i : ℕ) (hi : N ≤ i) : 5 ≤ (i:ℝ) := by exact_mod_cast (hN i hi).2
  have aux : (n:ℝ)^alpha * (|x n|+4*K/n) ≤ C := by
    induction n,hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hn ih =>
      have h4 := st n hn
      have h0 : 0 < (n:ℝ) := by linarith
      have step : |x (n+1)| ≤ (1-alpha/n)*|x n|+K/(n:ℝ)^2 := by
        refine (abs_step h4 hu (hN n hn).1).trans ?_
        gcongr
      rw [Nat.cast_succ]
      refine le_trans ?_ ih
      have b : |x (n+1)|+4*K/(n+1:ℝ) ≤ (1-alpha/n)*(|x n|+4*K/n) := by
        linarith [barrier (by linarith : 4 ≤ (n:ℝ)) up hp]
      refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((n:ℝ)+1)^alpha)).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (upperRatio (by linarith) lo.le (by linarith)) (by positivity)
  have h0 : 0 < (n:ℝ) := by linarith [st n hn]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) aux
end Corner

