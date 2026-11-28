import Mathlib
import LeanProofs.Staircase.CFBound
import LeanProofs.Staircase.ThreeLines

/-!
# Lemma `lem:threelines`: the tilted characteristic-function bound (the bridge)

Composes Theorem `thm:cf` (`CFBound.cf_bound`) with the abstract three-lines transfer (`Staircase.lemmaB`).
With `f(z) = ∑_{l ∈ DL n} e^{z J(l)}` and `φ_s(θ) = f(s + iθ)/f(s)`, for `n ≥ 1`, `s > 0`, `4s ≤ |θ₀| ≤ π`:
  `|φ_s(θ₀)| ≤ √C₁ (𝔼 e^{2sJ})^{1/2} exp(-(c₁/4) n (|θ₀|/2)^{2/3})`,  `C₁ = 2^{25}`, `c₁ = 2^{-(E+13)}`.

Steps, as in the paper:
* `0 ≤ J ≤ n²` on Dyck words (`J_nonneg`, `J_le`), so `f = expPoly (n²) b` with `b_j = #{l : J(l) = j}`;
* on `y ∈ [θ₀/2, 3θ₀/2]`, `|f(iy)| ≤ C₁ C_n e^{-c₁ n (θ₀/2)^{2/3}}`: Theorem `thm:cf` at `y` if `y ≤ π`, and at
  `y - 2π` otherwise (`J` is an integer, so `f(iy)` is `2π`-periodic);
* `lemmaB` gives `|f(s + iθ₀)| ≤ √(C₁ C_n f(2s)) e^{-K/4}`, and `f(s) ≥ C_n` because `J ≥ 0`.
-/

open Finset Complex Staircase.ListSwap Staircase.Useful Staircase.Reflection Staircase.QChain

namespace Staircase.TiltedCF

/-! ## `0 ≤ J ≤ n²` on Dyck words -/

lemma two_ups (l : List Bool) : ∀ h : ℤ, 2 * (ups l : ℤ) = l.length + endpt h l - h := by
  induction l with
  | nil => intro h; simp [ups, endpt]
  | cons b l ih =>
    intro h
    have := ih (h + step b)
    cases b <;> simp_all [ups, endpt, step] <;> linarith

/-- The quadratic bound behind `W ≤ n²`: with `e` the end height and `K = length - h - e`. -/
noncomputable def R (K h e : ℤ) : ℤ := 2 * K * h + K ^ 2 + 4 * e * h + 4 * e * K + 2 * e ^ 2 + 2 * e + 2 * h ^ 2 - 2 * h

lemma W_bound (l : List Bool) : ∀ h : ℤ, nnB h l = true →
    4 * W l ≤ R (l.length - h - endpt h l) h (endpt h l) := by
  induction l with
  | nil => intro h _; simp only [W, endpt, R, List.length_nil]; push_cast; nlinarith
  | cons b l ih =>
    intro h hn
    simp only [nnB, Bool.and_eq_true, decide_eq_true_eq] at hn
    have hih := ih _ hn.2
    have hu := two_ups l (h + step b)
    cases b
    · -- a down step: needs `h ≥ 1`
      have h1 := nnB_start hn.2
      simp only [step, Bool.false_eq_true, ite_false] at hih hu h1 ⊢
      simp only [W, endpt, step, Bool.false_eq_true, ite_false, List.length_cons, R] at hih ⊢
      push_cast at hih hu ⊢
      nlinarith
    · simp only [step, ite_true] at hih hu ⊢
      simp only [W, endpt, step, ite_true, List.length_cons, R] at hih ⊢
      push_cast at hih hu ⊢
      nlinarith

lemma W_nonneg (l : List Bool) : 0 ≤ W l := by
  induction l with
  | nil => simp [W]
  | cons b l ih => simp only [W]; split_ifs <;> positivity

lemma mem_DL {n : ℕ} {l : List Bool} (hl : l ∈ QCompare.DL n) :
    l.length = 2 * n ∧ nnB 0 l = true ∧ endpt 0 l = 0 := by
  unfold QCompare.DL at hl
  rw [mem_filter, mem_words] at hl
  exact ⟨hl.1, hl.2.1, hl.2.2⟩

lemma J_nonneg {n : ℕ} {l : List Bool} (hl : l ∈ QCompare.DL n) : 0 ≤ J n l := by
  obtain ⟨h1, h2, h3⟩ := mem_DL hl
  have := W_bound l 0 h2
  rw [h3, h1] at this
  simp only [R] at this
  unfold J; push_cast at this; nlinarith

lemma J_le (n : ℕ) (l : List Bool) : J n l ≤ (n : ℤ) ^ 2 := by
  unfold J; linarith [W_nonneg l]

/-! ## `f` as an exponential polynomial -/

/-- `b_j = #{l ∈ DL n : J(l) = j}`. -/
noncomputable def b (n : ℕ) (j : ℕ) : ℝ := ((QCompare.DL n).filter (fun l => (J n l).toNat = j)).card

lemma maps_to (n : ℕ) : ∀ l ∈ QCompare.DL n, (J n l).toNat ∈ range (n ^ 2 + 1) := by
  intro l _
  rw [mem_range]
  have := J_le n l
  have h2 : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; ring
  omega

lemma cast_toNat {n : ℕ} {l : List Bool} (hl : l ∈ QCompare.DL n) : (((J n l).toNat : ℕ) : ℤ) = J n l :=
  Int.toNat_of_nonneg (J_nonneg hl)

lemma expPoly_eq (n : ℕ) (z : ℂ) :
    expPoly (n ^ 2) (b n) z = ∑ l ∈ QCompare.DL n, Complex.exp (z * (J n l : ℂ)) := by
  unfold expPoly
  rw [← sum_fiberwise_of_maps_to (maps_to n)]
  refine sum_congr rfl fun j _ => ?_
  have : ∀ l ∈ (QCompare.DL n).filter (fun l => (J n l).toNat = j),
      Complex.exp (z * (J n l : ℂ)) = Complex.exp (z * j) := by
    intro l hl
    rw [mem_filter] at hl
    have e := cast_toNat hl.1
    rw [hl.2] at e
    rw [← e]; push_cast; rfl
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, b]
  push_cast; rfl

lemma sum_b (n : ℕ) : ∑ j ∈ range (n ^ 2 + 1), b n j = (QCompare.DL n).card := by
  unfold b
  rw [card_eq_sum_card_fiberwise (maps_to n)]
  push_cast; rfl

lemma sum_b_exp (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n ^ 2 + 1), b n j * Real.exp (x * j) = ∑ l ∈ QCompare.DL n, Real.exp (x * J n l) := by
  rw [← sum_fiberwise_of_maps_to (maps_to n)]
  refine sum_congr rfl fun j _ => ?_
  have : ∀ l ∈ (QCompare.DL n).filter (fun l => (J n l).toNat = j),
      Real.exp (x * J n l) = Real.exp (x * j) := by
    intro l hl
    rw [mem_filter] at hl
    have e := cast_toNat hl.1
    rw [hl.2] at e
    rw [← e]; push_cast; rfl
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, b]

lemma b_nonneg (n j : ℕ) : 0 ≤ b n j := Nat.cast_nonneg _

/-! ## The untilted bound on `[θ₀/2, 3θ₀/2]` -/

/-- `f(iy)` is `2π`-periodic. -/
lemma periodic (n : ℕ) (y : ℝ) :
    ∑ l ∈ QCompare.DL n, Complex.exp (((y - 2 * Real.pi) * J n l : ℝ) * I) =
      ∑ l ∈ QCompare.DL n, Complex.exp ((y * J n l : ℝ) * I) := by
  refine sum_congr rfl fun l _ => ?_
  have : (((y - 2 * Real.pi) * J n l : ℝ) : ℂ) * I = ((y * J n l : ℝ) : ℂ) * I - (J n l : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

lemma iy_eq (n : ℕ) (y : ℝ) :
    expPoly (n ^ 2) (b n) (y * I) = ∑ l ∈ QCompare.DL n, Complex.exp ((y * J n l : ℝ) * I) := by
  rw [expPoly_eq]
  refine sum_congr rfl fun l _ => ?_
  congr 1; push_cast; ring

/-- The constant `c₁` of Theorem `thm:cf`. -/
noncomputable def c₁ : ℝ := (2 : ℝ) ^ (-((E : ℤ) + 13))

lemma exp_mono {n : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-(c₁ * n * v ^ ((2 : ℝ) / 3))) ≤ Real.exp (-(c₁ * n * u ^ ((2 : ℝ) / 3))) := by
  apply Real.exp_le_exp.2
  have h1 : u ^ ((2 : ℝ) / 3) ≤ v ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hu huv (by norm_num)
  have h2 : 0 ≤ c₁ * n := by unfold c₁; positivity
  nlinarith

lemma untilted (n : ℕ) (hn : 1 ≤ n) {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (y : ℝ)
    (hy1 : θ₀ / 2 ≤ y) (hy2 : y ≤ 3 * θ₀ / 2) :
    ‖expPoly (n ^ 2) (b n) (y * I)‖ ≤
      2 ^ 25 * (∑ j ∈ range (n ^ 2 + 1), b n j) * Real.exp (-(c₁ * n * (θ₀ / 2) ^ ((2 : ℝ) / 3))) := by
  rw [iy_eq, sum_b]
  have hD : (0 : ℝ) ≤ (QCompare.DL n).card := Nat.cast_nonneg _
  have key : ∀ y' : ℝ, |y'| ≤ Real.pi → θ₀ / 2 ≤ |y'| →
      ‖∑ l ∈ QCompare.DL n, Complex.exp ((y' * J n l : ℝ) * I)‖ ≤
        2 ^ 25 * ((QCompare.DL n).card : ℝ) * Real.exp (-(c₁ * n * (θ₀ / 2) ^ ((2 : ℝ) / 3))) := by
    intro y' h1 h2
    refine (CFBound.cf_bound n hn y' h1).trans ?_
    have := exp_mono (n := n) (by linarith : (0 : ℝ) ≤ θ₀ / 2) h2
    unfold c₁ at this
    unfold c₁
    have hp : (0 : ℝ) ≤ 2 ^ 25 := by positivity
    calc 2 ^ 25 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * |y'| ^ ((2 : ℝ) / 3))) * ((QCompare.DL n).card : ℝ)
        ≤ 2 ^ 25 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * (θ₀ / 2) ^ ((2 : ℝ) / 3))) *
            ((QCompare.DL n).card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hp) hD
      _ = _ := by ring
  by_cases hyπ : y ≤ Real.pi
  · exact key y (by rw [abs_of_nonneg (by linarith)]; exact hyπ) (by rw [abs_of_nonneg (by linarith)]; exact hy1)
  · push Not at hyπ
    rw [← periodic]
    have habs : |y - 2 * Real.pi| = 2 * Real.pi - y := by
      rw [abs_of_neg (by linarith)]; ring
    exact key _ (by rw [habs]; linarith) (by rw [habs]; linarith)

/-! ## Lemma `lem:threelines` -/

/-- The unnormalised form for `θ₀ > 0`: `|f(s + iθ₀)| ≤ √(C₁ C_n f(2s)) e^{-K/4}`. -/
theorem tilted_pos (n : ℕ) (hn : 1 ≤ n) {s θ₀ : ℝ} (hs : 0 < s) (h4 : 4 * s ≤ θ₀) (hθπ : θ₀ ≤ Real.pi) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + θ₀ * I) * (J n l : ℂ))‖ ≤
      Real.sqrt (2 ^ 25 * (QCompare.DL n).card * ∑ l ∈ QCompare.DL n, Real.exp (2 * s * J n l)) *
        Real.exp (-(c₁ * n * (θ₀ / 2) ^ ((2 : ℝ) / 3)) / 4) := by
  have hθ0 : 0 < θ₀ := by linarith
  have hK : 0 ≤ c₁ * n * (θ₀ / 2) ^ ((2 : ℝ) / 3) := by
    unfold c₁; have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ θ₀ / 2) ((2 : ℝ) / 3); positivity
  have h := lemmaB (n ^ 2) (b n) (b_nonneg n) hs h4 (by norm_num : (1 : ℝ) ≤ 2 ^ 25) hK
    (untilted n hn hθ0 hθπ)
  rw [expPoly_eq, sum_b, sum_b_exp] at h
  exact h

lemma norm_conj_tilt (n : ℕ) (s θ : ℝ) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + (-θ : ℝ) * I) * (J n l : ℂ))‖ =
      ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + θ * I) * (J n l : ℂ))‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_conj, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_intCast]
  congr 1; push_cast; ring

lemma card_pos (n : ℕ) : (0 : ℝ) < (QCompare.DL n).card := by
  rw [QCompare.card_DL]
  have : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  positivity

/-- **Lemma `lem:threelines`.** For `n ≥ 1`, `s > 0` and `4s ≤ |θ₀| ≤ π`, the tilted characteristic function
`φ_s(θ₀) = f(s + iθ₀)/f(s)` satisfies `|φ_s(θ₀)| ≤ √C₁ (𝔼 e^{2sJ})^{1/2} exp(-(c₁/4) n (|θ₀|/2)^{2/3})`. -/
theorem lemma_threelines (n : ℕ) (hn : 1 ≤ n) {s θ₀ : ℝ} (hs : 0 < s) (h4 : 4 * s ≤ |θ₀|)
    (hθπ : |θ₀| ≤ Real.pi) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + θ₀ * I) * (J n l : ℂ))‖ /
        ∑ l ∈ QCompare.DL n, Real.exp (s * J n l) ≤
      Real.sqrt (2 ^ 25) *
        Real.sqrt ((∑ l ∈ QCompare.DL n, Real.exp (2 * s * J n l)) / (QCompare.DL n).card) *
        Real.exp (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4) := by
  set C : ℝ := ((QCompare.DL n).card : ℝ) with hC
  set F₂ := ∑ l ∈ QCompare.DL n, Real.exp (2 * s * J n l)
  have hCpos : 0 < C := card_pos n
  have hF₂ : 0 ≤ F₂ := sum_nonneg fun l _ => (Real.exp_pos _).le
  -- the numerator, for `|θ₀|`
  have hnum : ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + θ₀ * I) * (J n l : ℂ))‖ ≤
      Real.sqrt (2 ^ 25 * C * F₂) * Real.exp (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4) := by
    rcases le_or_gt 0 θ₀ with hθ | hθ
    · rw [abs_of_nonneg hθ] at h4 hθπ ⊢
      exact tilted_pos n hn hs h4 hθπ
    · rw [abs_of_neg hθ] at h4 hθπ ⊢
      have := tilted_pos n hn hs h4 hθπ
      rw [← norm_conj_tilt, neg_neg] at this
      exact this
  -- the denominator `f(s) ≥ C_n`
  have hden : C ≤ ∑ l ∈ QCompare.DL n, Real.exp (s * J n l) := by
    rw [hC, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun l hl => ?_
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (mul_nonneg hs.le (by exact_mod_cast J_nonneg hl))
  have hdpos : 0 < ∑ l ∈ QCompare.DL n, Real.exp (s * J n l) := lt_of_lt_of_le hCpos hden
  -- `√(C₁ C F₂) / C = √C₁ √(F₂ / C)`
  have hsq : Real.sqrt (2 ^ 25 * C * F₂) = Real.sqrt (2 ^ 25) * Real.sqrt (F₂ / C) * C := by
    rw [Real.sqrt_div hF₂, mul_assoc (2 ^ 25 : ℝ), Real.sqrt_mul (by norm_num), Real.sqrt_mul hCpos.le]
    have hc := Real.sqrt_pos.2 hCpos
    field_simp
    rw [Real.sq_sqrt hCpos.le]
    ring
  rw [div_le_iff₀ hdpos]
  refine hnum.trans ?_
  rw [hsq]
  have he := (Real.exp_pos (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4)).le
  have hA : 0 ≤ Real.sqrt (2 ^ 25) * Real.sqrt (F₂ / C) := by positivity
  calc Real.sqrt (2 ^ 25) * Real.sqrt (F₂ / C) * C * Real.exp (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4)
      = Real.sqrt (2 ^ 25) * Real.sqrt (F₂ / C) * Real.exp (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4) * C := by
        ring
    _ ≤ Real.sqrt (2 ^ 25) * Real.sqrt (F₂ / C) * Real.exp (-(c₁ * n * (|θ₀| / 2) ^ ((2 : ℝ) / 3)) / 4) *
          ∑ l ∈ QCompare.DL n, Real.exp (s * J n l) :=
        mul_le_mul_of_nonneg_left hden (mul_nonneg hA he)

end Staircase.TiltedCF
