import PassageOrder
noncomputable section
namespace Corner.Duration
def speed (p : ℝ) (H : ℤ) := 1-32/(resistance p H)^2
def shield (p : ℝ) (H i : ℤ) := (barrierMass p H i)^2
variable {p : ℝ} {H i : ℤ}
lemma shield_pos (hp : 0 < p ∧ p < 1) (l : 0 < i) (r : i < H) :
    0 < shield p H i := by
  exact pow_pos (mul_pos (resistance_pos hp l) (sub_pos.mpr (resistance_inc hp r))) _
lemma speed_pos (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) : 0 < speed p H := by
  have e : (8:ℝ) ≤ resistance p H :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  rw [speed,sub_pos,div_lt_iff₀ (by nlinarith : 0 < resistance p H^2)]
  nlinarith
lemma parabola (S x d : ℝ) (h : d^2 ≤ 4) :
    (S-2*x)^2*d^2/2 - 4*d^2 ≤
      ((x+d)*(S-(x+d))-x*(S-x))^2 := by
  linear_combination d^2*h +
    (1/2)*sq_nonneg ((S-2*x)*d-2*d^2)
lemma shield_step (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (i : ℤ) :
    speed p H * shield p H i ≤
      upProb p i * shield p H (i+1) + (1-upProb p i)*shield p H (i-1) := by
  let S := resistance p H
  let B := barrierMass p H i
  have e : (8:ℝ) ≤ S :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  obtain ⟨x,y⟩ := up_valid hp i
  have z : 0 < 1-upProb p i := by linarith
  obtain ⟨l,r⟩ := resistance_diff p i
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have b : flux p ≤ 1 := by unfold flux; nlinarith [sq_nonneg (2*p-1)]
  have m := parabola S (resistance p i) (2*(1-upProb p i)) (by nlinarith)
  have n := parabola S (resistance p i) (-2*upProb p i) (by nlinarith)
  rw [show resistance p i + 2*(1-upProb p i) = resistance p (i+1) by linarith] at m
  rw [show resistance p i + -2*upProb p i = resistance p (i-1) by linarith] at n
  have u : B^2 + flux p * (S^2 - 8*B - 8) ≤
      upProb p i * shield p H (i+1) + (1-upProb p i)*shield p H (i-1) := by
    have t := barrier_shift p H i
    rw [f] at t ⊢
    unfold B S shield barrierMass at *
    linear_combination (upProb p i)*m + (1-upProb p i)*n -
      2*(resistance p i * (resistance p H - resistance p i))*t
  apply le_trans _ u
  change (1-32/S^2)*B^2 ≤ _
  have g := flux_pos hp
  have d : 0 < S^2 := by nlinarith
  have j : 16 ≤ S^2 := by nlinarith
  field_simp
  linear_combination 32*B^2*b + (flux p/2)*sq_nonneg (S^2-8*B) +
    (flux p*S^2/2)*j
#print axioms shield_step
end Corner.Duration

