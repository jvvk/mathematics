/-
Petal area of a pentagram inscribed in the unit circle, from coordinates (MO 470132).

Points `P θ = (cos 2θ, sin 2θ)` at half-angles `φ_k = π (g_0 + ... + g_{k-1})`, half-gaps `a b c d e` summing to 1.
The petal at `P_0` is the triangle `P_0 X Y`, where `X = P_0P_2 ∩ P_1P_4` and `Y = P_0P_3 ∩ P_1P_4`.
`petal_area` proves `area(P_0 X Y) = 2 s(a)^2 s(e)^2 s(c) / (s(b+e) s(a+d))`, the formula `Pentagram.area`
used in `Reduction.lean`. The key step is the chord cross product
`cross(P β - P α, P δ - P γ) = 4 sin(β-α) sin(δ-γ) sin(γ+δ-α-β)`.
-/
import LeanProofs.Pentagram.Reduction

open Real

noncomputable section

namespace Pentagram

/-- 2-D cross product. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Point on the unit circle at angle `2θ`. -/
def P (θ : ℝ) : ℝ × ℝ := (Real.cos (2 * θ), Real.sin (2 * θ))

lemma four_sines (x y z : ℝ) :
    Real.sin (2 * y + 2 * z) - Real.sin (2 * z) - Real.sin (2 * x + 2 * y + 2 * z) + Real.sin (2 * x + 2 * z) =
      4 * Real.sin x * Real.sin y * Real.sin (x + y + 2 * z) := by
  have h1 : Real.sin (2 * y + 2 * z) - Real.sin (2 * z) = 2 * Real.sin y * Real.cos (y + 2 * z) := by
    rw [Real.sin_sub_sin, show (2 * y + 2 * z - 2 * z) / 2 = y by ring,
      show (2 * y + 2 * z + 2 * z) / 2 = y + 2 * z by ring]
  have h2 : Real.sin (2 * x + 2 * z) - Real.sin (2 * x + 2 * y + 2 * z) =
      -(2 * Real.sin y * Real.cos (2 * x + y + 2 * z)) := by
    rw [Real.sin_sub_sin, show (2 * x + 2 * z - (2 * x + 2 * y + 2 * z)) / 2 = -y by ring,
      show (2 * x + 2 * z + (2 * x + 2 * y + 2 * z)) / 2 = 2 * x + y + 2 * z by ring, Real.sin_neg]
    ring
  have h3 : Real.cos (y + 2 * z) - Real.cos (2 * x + y + 2 * z) = 2 * Real.sin (x + y + 2 * z) * Real.sin x := by
    rw [Real.cos_sub_cos, show (y + 2 * z + (2 * x + y + 2 * z)) / 2 = x + y + 2 * z by ring,
      show (y + 2 * z - (2 * x + y + 2 * z)) / 2 = -x by ring, Real.sin_neg]
    ring
  linear_combination h1 + h2 + 2 * Real.sin y * h3

lemma cross_P (x y : ℝ) : cross (P x) (P y) = Real.sin (2 * y - 2 * x) := by
  unfold cross P; simp only; rw [Real.sin_sub]; ring

/-- Chord cross product on the unit circle. -/
theorem chord_cross (α β γ δ : ℝ) :
    cross (P β - P α) (P δ - P γ) = 4 * Real.sin (β - α) * Real.sin (δ - γ) * Real.sin (γ + δ - α - β) := by
  have hbil : cross (P β - P α) (P δ - P γ) =
      cross (P β) (P δ) - cross (P β) (P γ) - cross (P α) (P δ) + cross (P α) (P γ) := by
    unfold cross; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [hbil, cross_P, cross_P, cross_P, cross_P]
  have := four_sines (β - α) (δ - γ) (γ - β)
  rw [show γ + δ - α - β = (β - α) + (δ - γ) + 2 * (γ - β) by ring]
  rw [← this]
  ring_nf

lemma sin_pi_mul_one_sub (x : ℝ) : Real.sin (π * (1 - x)) = s x := s_one_sub x

/-- The petal area formula. -/
theorem petal_area (a b c d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hsum : a + b + c + d + e = 1) :
    let P0 := P 0
    let P1 := P (π * a)
    let P2 := P (π * (a + b))
    let P3 := P (π * (a + b + c))
    let P4 := P (π * (a + b + c + d))
    let lam := cross (P1 - P0) (P4 - P1) / cross (P2 - P0) (P4 - P1)
    let mu := cross (P1 - P0) (P4 - P1) / cross (P3 - P0) (P4 - P1)
    let X := P0 + lam • (P2 - P0)
    let Y := P0 + mu • (P3 - P0)
    cross (X - P1) (P4 - P1) = 0 ∧ cross (Y - P1) (P4 - P1) = 0 ∧
      |cross (X - P0) (Y - P0)| / 2 = area a b c d e := by
  intro P0 P1 P2 P3 P4 lam mu X Y
  have sp : ∀ x, 0 < x → x < 1 → 0 < s x := fun x h0 h1 => s_pos h0 h1
  -- the four chord cross products
  have c1 : cross (P1 - P0) (P4 - P1) = 4 * s a * s (a + e) * s e := by
    simp only [P0, P1, P4]; rw [chord_cross]
    rw [show π * a - 0 = π * a by ring, show π * (a + b + c + d) - π * a = π * (1 - (a + e)) by
      rw [← hsum]; ring, show π * a + π * (a + b + c + d) - 0 - π * a = π * (1 - e) by rw [← hsum]; ring]
    rw [sin_pi_mul_one_sub, sin_pi_mul_one_sub]; rfl
  have c2 : cross (P2 - P0) (P4 - P1) = 4 * s (a + b) * s (a + e) * s (b + e) := by
    simp only [P0, P2, P1, P4]; rw [chord_cross]
    rw [show π * (a + b) - 0 = π * (a + b) by ring, show π * (a + b + c + d) - π * a = π * (1 - (a + e)) by
      rw [← hsum]; ring, show π * a + π * (a + b + c + d) - 0 - π * (a + b) = π * (1 - (b + e)) by
      rw [← hsum]; ring]
    rw [sin_pi_mul_one_sub, sin_pi_mul_one_sub]; rfl
  have c3 : cross (P3 - P0) (P4 - P1) = 4 * s (d + e) * s (a + e) * s (a + d) := by
    simp only [P0, P3, P1, P4]; rw [chord_cross]
    rw [show π * (a + b + c) - 0 = π * (1 - (d + e)) by rw [← hsum]; ring,
      show π * (a + b + c + d) - π * a = π * (1 - (a + e)) by rw [← hsum]; ring,
      show π * a + π * (a + b + c + d) - 0 - π * (a + b + c) = π * (a + d) by ring]
    rw [sin_pi_mul_one_sub, sin_pi_mul_one_sub]; rfl
  have c4 : cross (P2 - P0) (P3 - P0) = 4 * s (a + b) * s (d + e) * s c := by
    simp only [P0, P2, P3]; rw [chord_cross]
    rw [show π * (a + b) - 0 = π * (a + b) by ring, show π * (a + b + c) - 0 = π * (1 - (d + e)) by
      rw [← hsum]; ring, show 0 + π * (a + b + c) - 0 - π * (a + b) = π * c by ring]
    rw [sin_pi_mul_one_sub]; rfl
  have pa := sp a ha (by linarith); have pe := sp e he (by linarith); have pc := sp c hc (by linarith)
  have pab := sp (a + b) (by linarith) (by linarith); have pae := sp (a + e) (by linarith) (by linarith)
  have pbe := sp (b + e) (by linarith) (by linarith); have pde := sp (d + e) (by linarith) (by linarith)
  have pad := sp (a + d) (by linarith) (by linarith)
  have n2 : cross (P2 - P0) (P4 - P1) ≠ 0 := by rw [c2]; positivity
  have n3 : cross (P3 - P0) (P4 - P1) ≠ 0 := by rw [c3]; positivity
  -- bilinearity facts
  have lin : ∀ (A B : ℝ × ℝ) (t : ℝ), cross (A + t • B) (P4 - P1) = cross A (P4 - P1) + t * cross B (P4 - P1) := by
    intro A B t; unfold cross; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have neg : cross (P0 - P1) (P4 - P1) = -cross (P1 - P0) (P4 - P1) := by
    unfold cross; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · have : X - P1 = (P0 - P1) + lam • (P2 - P0) := by simp only [X]; abel
    rw [this, lin, neg]; simp only [lam]; field_simp; ring
  · have : Y - P1 = (P0 - P1) + mu • (P3 - P0) := by simp only [Y]; abel
    rw [this, lin, neg]; simp only [mu]; field_simp; ring
  · have hXY : cross (X - P0) (Y - P0) = lam * mu * cross (P2 - P0) (P3 - P0) := by
      simp only [X, Y, add_sub_cancel_left]; unfold cross
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hXY]
    simp only [lam, mu]
    rw [c1, c2, c3, c4]
    unfold area
    rw [abs_of_pos (by positivity)]
    field_simp
    ring

end Pentagram
