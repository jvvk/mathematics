import LeanProofs.GuyB11.Setup10

/-!
# Guy B11, ledger L26 (Codex round 10, Result 1): `c + 1 < 4 γ`

Three-prime solutions `x = p^(u-1+α) q^(m-1+b) s^c`, `y = p^(u-1) q^(m-1) s^(c+γ)`.
With `L = p^u, X = q^m, M = s^(c+1), P = p^α, Q = q^b, S = s^γ`, `R = P Q` and the reduced
fractions `F/D = (LP-1)/(L-1)`, `B/Y = (XQ-1)/(X-1)`, `E/Z = (MS-1)/(M-1)` (common factors
`W, V, H`; `f = (P-1)/W`, `g = (Q-1)/V`, `h = (S-1)/H`), the equation is `P Q F B Z = S D Y E`,
so `D Y = d Z` and `P Q F B = d S E`.

`R1_core` is the arithmetic of the source proof, in integers: assuming `M ≥ S^4` and `X ≤ L`,
`S > R`; `n = S - R` has `n V Y < R`; `J = S^2 Y - P^2 Q B ≥ 1`; `W J d h S < Y^2`;
`k = P g - 2 n Y ≥ 1`; `4 n^2 V^2 W J d h < R`; `2 V k < n`; `3 Q < 4 n`; `P ∣ L`;
`J ≡ W d n h (mod P)` with both in `(0, P)`, so `J ≥ n`; finally `P ∣ n k + 2 J ∈ (0, P)`.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- The arithmetic of Result 1 (source: round10_report.md, "Proof of result 1"). -/
theorem R1_core {P Q S L X M W D f F V Y g B H Z h E d : ℤ}
    (hW : 1 ≤ W) (hV : 1 ≤ V) (hH : 1 ≤ H) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hS : 2 ≤ S)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (eL : W * D + 1 = L) (eF : F = P * D + f) (ef : W * f + 1 = P)
    (eX : V * Y + 1 = X) (eB : B = Q * Y + g) (eg : V * g + 1 = Q)
    (eM : H * Z + 1 = M) (eE : E = S * Z + h) (eh : H * h + 1 = S)
    (hd1 : D * Y = d * Z) (hd2 : P * Q * F * B = d * S * E)
    (hXL : X ≤ L) (hM4 : S ^ 4 ≤ M)
    (hJ : S ^ 2 * Y ≠ P ^ 2 * Q * B) (hRS : P * Q ≠ S)
    (hPL : P < L → P ∣ L) (hPdE : P ∣ d * E) : False := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 < S := by linarith
  have hD0 : 0 < D := by linarith
  have hY0 : 0 < Y := by linarith
  have hZ0 : 0 < Z := by linarith
  have hf0 : 0 < f := by linarith
  have hg0 : 0 < g := by linarith
  have hh0 : 0 < h := by linarith
  have hW0 : 0 < W := by linarith
  have hV0 : 0 < V := by linarith
  have hH0 : 0 < H := by linarith
  have hDY : 0 < D * Y := mul_pos hD0 hY0
  have hd : 1 ≤ d := by
    by_contra hc; push Not at hc
    have : d * Z ≤ 0 := by nlinarith only [hc, hZ0]
    linarith only [this, hd1, hDY]
  have hd0 : 0 < d := by linarith
  have eq1 : P * Q * F * B * Z = S * D * Y * E := by linear_combination Z * hd2 - S * E * hd1
  obtain ⟨R, hR⟩ : ∃ R, R = P * Q := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hP0 hQ0
  have hRP : 2 * P ≤ R := by rw [hR]; nlinarith only [hP0, hQ]
  have hRQ : 2 * Q ≤ R := by rw [hR]; nlinarith only [hQ0, hP]
  -- S > R
  have hS4 : S ≤ S ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hhZ : h ≤ Z := by
    have : H * h ≤ H * Z := by linarith only [eM, eh, hM4, hS4]
    exact le_of_mul_le_mul_left this hH0
  have hFB : P * D * (Q * Y) < F * B := by
    rw [eF, eB]
    linarith only [mul_pos (mul_pos hP0 hD0) hg0, mul_pos hf0 (mul_pos hQ0 hY0), mul_pos hf0 hg0]
  have hRR : R ^ 2 < S * (S + 1) := by
    have i1 : R ^ 2 * (D * Y * Z) < P * Q * F * B * Z := by
      have := mul_lt_mul_of_pos_left hFB (mul_pos hR0 hZ0)
      rw [hR] at this ⊢; linarith only [this]
    have i2 : S * D * Y * E ≤ S * (S + 1) * (D * Y * Z) := by
      rw [eE]
      have : S * D * Y * h ≤ S * D * Y * Z := mul_le_mul_of_nonneg_left hhZ (by positivity)
      linarith only [this]
    have : R ^ 2 * (D * Y * Z) < S * (S + 1) * (D * Y * Z) := by linarith only [i1, i2, eq1]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hRS' : R < S := by
    rcases lt_or_ge R S with h1 | h1
    · exact h1
    · rcases eq_or_lt_of_le h1 with h2 | h2
      · exact absurd (hR ▸ h2.symm) hRS
      · nlinarith only [h2, hRR, hS0]
  obtain ⟨n, hn⟩ : ∃ n, S = R + n := ⟨S - R, by ring⟩
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  -- n V Y < R
  have hSDY : S ^ 2 * (D * Y) < P * Q * F * B := by
    have : S ^ 2 * (D * Y) * Z < P * Q * F * B * Z := by
      rw [eq1, eE]
      have := mul_pos (mul_pos hS0 hDY) hh0
      linarith only [this]
    exact lt_of_mul_lt_mul_right this hZ0.le
  have hXL1 : X - 1 ≤ L - 1 := by linarith
  have iF : F * (X - 1) < P * D * X := by
    have : f * (X - 1) ≤ f * (W * D) := mul_le_mul_of_nonneg_left (by linarith) hf0.le
    have e2 : f * (W * D) = P * D - D := by linear_combination D * ef
    rw [eF]; linarith only [this, e2, hD0]
  have iB : B * (X - 1) < Q * Y * X := by
    rw [eB]
    have : g * (X - 1) = (Q - 1) * Y := by rw [← eX]; linear_combination Y * eg
    linarith only [this, hY0]
  have hX1 : 0 < X - 1 := by rw [← eX]; nlinarith only [hV0, hY0]
  have hF0 : 0 < F := by rw [eF]; exact add_pos (mul_pos hP0 hD0) hf0
  have hB0 : 0 < B := by rw [eB]; exact add_pos (mul_pos hQ0 hY0) hg0
  have iFB : F * (X - 1) * (B * (X - 1)) < P * D * X * (Q * Y * X) :=
    mul_lt_mul'' iF iB (mul_pos hF0 hX1).le (mul_pos hB0 hX1).le
  have hsq : (S * (X - 1)) ^ 2 < (R * X) ^ 2 := by
    have h1 : S ^ 2 * (D * Y) * (X - 1) ^ 2 < P * Q * F * B * (X - 1) ^ 2 :=
      mul_lt_mul_of_pos_right hSDY (by positivity)
    have h2 : (S * (X - 1)) ^ 2 * (D * Y) < (R * X) ^ 2 * (D * Y) := by
      have := mul_lt_mul_of_pos_left iFB (mul_pos hP0 hQ0)
      rw [hR]; linarith only [h1, this]
    exact lt_of_mul_lt_mul_right h2 hDY.le
  have hSX : S * (X - 1) < R * X := by
    exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hR0 (by linarith)).le hsq
  have hnVY : n * V * Y < R := by
    have : n * (X - 1) < R := by rw [hn] at hSX; linarith only [hSX]
    rw [← eX] at this; linarith only [this]
  -- Y < S and h S^3 < Z
  have hYS : Y < S := by
    have : Y ≤ n * V * Y := le_mul_of_one_le_left hY0.le (one_le_mul_of_one_le_of_one_le hn1 hV)
    linarith only [this, hnVY, hRS']
  have hZS : h * S ^ 3 < Z := by
    have : H * (h * (S ^ 3 + S ^ 2 + S + 1)) ≤ H * Z := by
      have e : H * (h * (S ^ 3 + S ^ 2 + S + 1)) = S ^ 4 - 1 := by
        have : H * h = S - 1 := by linarith
        linear_combination (S ^ 3 + S ^ 2 + S + 1) * this
      rw [e]; linarith only [eM, hM4]
    have := le_of_mul_le_mul_left this hH0
    linarith only [this, hh0, mul_pos hh0 hS0, mul_pos hh0 (pow_pos hS0 2)]
  have hShY : S * h * Y < Z := by
    have : S * h * Y < h * S ^ 3 := by
      have h1 : S * h * Y < S * h * S := mul_lt_mul_of_pos_left hYS (mul_pos hS0 hh0)
      have h2 : S * h * S ≤ h * S ^ 3 := by
        have : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_left this hh0.le
        linarith only [this]
      linarith only [h1, h2]
    linarith only [this, hZS]
  -- J
  obtain ⟨J, hJd⟩ : ∃ J, J = S ^ 2 * Y - P ^ 2 * Q * B := ⟨_, rfl⟩
  have eJ : J * D * Z = P * Q * B * f * Z - S * h * Y * D := by
    rw [hJd]; rw [eF, eE] at eq1; linear_combination -eq1
  have hJ1 : 1 ≤ J := by
    have hJ0 : J ≠ 0 := by rw [hJd]; exact sub_ne_zero.2 hJ
    have : -(D * Z) < J * (D * Z) := by
      have a1 : S * h * Y * D < Z * D := mul_lt_mul_of_pos_right hShY hD0
      have a2 : 0 < P * Q * B * f * Z := by
        have : 0 < B := by rw [eB]; positivity
        positivity
      linarith only [a1, a2, eJ]
    have : -1 < J := by
      by_contra hc; push Not at hc
      nlinarith only [hc, this, mul_pos hD0 hZ0]
    omega
  have hJ0 : 0 < J := by linarith
  have hPQB : P ^ 2 * Q * B < S ^ 2 * Y := by linarith only [hJd, hJ1]
  -- W J d h S < Y^2, J d < Y
  have hK : W * J * d * h * S < Y ^ 2 := by
    have a1 : J * D < P * Q * B * f := by
      have : J * D * Z < P * Q * B * f * Z := by
        have := mul_pos (mul_pos (mul_pos hS0 hh0) hY0) hD0
        linarith only [eJ, this]
      exact lt_of_mul_lt_mul_right this hZ0.le
    have a2 : J * d * Z < P * Q * B * f * Y := by
      have := mul_lt_mul_of_pos_right a1 hY0
      rw [mul_assoc J D Y, hd1] at this; linarith only [this]
    have a3 : W * (J * d * Z) < S ^ 2 * Y ^ 2 := by
      have b1 := mul_lt_mul_of_pos_left a2 hW0
      have b2 : W * (P * Q * B * f * Y) < P ^ 2 * Q * B * Y := by
        have : W * (P * Q * B * f * Y) = P * Q * B * Y * (W * f) := by ring
        rw [this, show W * f = P - 1 by linarith]
        have := mul_pos (mul_pos (mul_pos hP0 hQ0) hB0) hY0
        linarith only [this]
      have b3 : P ^ 2 * Q * B * Y < S ^ 2 * Y * Y := mul_lt_mul_of_pos_right hPQB hY0
      linarith only [b1, b2, b3]
    have a4 : W * J * d * (h * S ^ 3) < W * J * d * Z :=
      mul_lt_mul_of_pos_left hZS (by positivity)
    have : W * J * d * h * S * S ^ 2 < Y ^ 2 * S ^ 2 := by linarith only [a3, a4]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hJdY : J * d < Y := by
    have a1 : J * d * Y < W * J * d * h * S := by
      have : J * d * Y < J * d * S := mul_lt_mul_of_pos_left hYS (by positivity)
      have : J * d * S ≤ W * J * d * h * S := by
        have : 1 ≤ W * h := one_le_mul_of_one_le_of_one_le hW hh
        nlinarith only [this, mul_pos (mul_pos hJ0 hd0) hS0]
      linarith
    have : J * d * Y < Y * Y := by nlinarith only [a1, hK]
    exact lt_of_mul_lt_mul_right this hY0.le
  -- k
  obtain ⟨k, hk⟩ : ∃ k, k = P * g - 2 * n * Y := ⟨_, rfl⟩
  have eJk : J = n ^ 2 * Y - R * k := by
    rw [hJd, hk, hR, eB]; rw [hR] at hn; rw [hn]; ring
  have hk1 : 1 ≤ k := by
    have : J < n ^ 2 * Y := by
      have : Y ≤ n ^ 2 * Y := le_mul_of_one_le_left hY0.le (one_le_pow₀ hn1)
      have : J ≤ J * d := by nlinarith only [hJ0, hd]
      linarith
    have : 0 < R * k := by linarith only [this, eJk]
    have := pos_of_mul_pos_right this hR0.le
    omega
  have h2nVY : 2 * n * V * Y < R := by
    have : 2 * n * Y < P * g := by linarith only [hk, hk1]
    have : 2 * n * Y * V < P * g * V := mul_lt_mul_of_pos_right this hV0
    have : P * g * V < R := by
      rw [hR]; have : g * V = Q - 1 := by linarith only [eg]
      nlinarith only [this, hP0]
    linarith
  -- 4 n^2 V^2 (W J d h) < R
  obtain ⟨K, hKd⟩ : ∃ K, K = W * J * d * h := ⟨_, rfl⟩
  have hKJ : J ≤ K := by
    rw [hKd]
    have : 1 ≤ W * d * h := by
      have := one_le_mul_of_one_le_of_one_le hW hd
      exact one_le_mul_of_one_le_of_one_le this hh
    nlinarith only [this, hJ0]
  have hK4 : 4 * n ^ 2 * V ^ 2 * K < R := by
    have a1 : (2 * n * V * Y) ^ 2 < R ^ 2 := by
      have : 0 < 2 * n * V * Y := by positivity
      nlinarith only [this, h2nVY]
    have a2 : 4 * n ^ 2 * V ^ 2 * K * S < 4 * n ^ 2 * V ^ 2 * Y ^ 2 := by
      have := mul_lt_mul_of_pos_left hK (by positivity : 0 < 4 * n ^ 2 * V ^ 2)
      rw [hKd]; linarith only [this]
    have a3 : R ^ 2 < R * S := by nlinarith only [hR0, hRS']
    have : 4 * n ^ 2 * V ^ 2 * K * S < R * S := by nlinarith only [a1, a2, a3]
    exact lt_of_mul_lt_mul_right this hS0.le
  -- (6)
  have e6a : (2 * R + n) * k = n * P * g - 2 * J := by
    rw [eJk, hk]; ring
  have e6b : n * k + 2 * J = P * (n * g - 2 * Q * k) := by
    rw [eJk, hk, hR]; ring
  have h2Vk : 2 * V * k < n := by
    have a1 : V * ((2 * R + n) * k) < n * R := by
      rw [e6a]
      have : V * (n * P * g) = n * P * (Q - 1) := by
        have : V * g = Q - 1 := by linarith only [eg]
        linear_combination n * P * this
      rw [mul_sub, this, hR]
      have := mul_pos hV0 hJ0
      nlinarith only [this, hn0, hP0]
    have : 2 * V * k * R < n * R := by
      linarith only [a1, mul_pos (mul_pos hV0 hn0) (by linarith : (0:ℤ) < k)]
    exact lt_of_mul_lt_mul_right this hR0.le
  have hn3 : 3 ≤ n := by nlinarith only [h2Vk, hV, hk1]
  -- 3 Q < 4 n
  have h3Q : 3 * Q < 4 * n := by
    have eI : R * (n - 2 * V * k) = P * n + V * n * k + 2 * V * J := by
      rw [hR]; linear_combination (-V) * e6b - (P * n) * eg
    have b1 : 8 * (V * n * k) < R := by
      have : 2 * V * k ≤ n - 1 := by linarith only [h2Vk]
      have : 2 * V * k * n ≤ (n - 1) * n := mul_le_mul_of_nonneg_right this hn0.le
      have : 4 * n ^ 2 ≤ 4 * n ^ 2 * V ^ 2 * K := by
        have : 1 ≤ V ^ 2 * K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV) (by linarith)
        nlinarith only [this, hn0]
      nlinarith only [this, hK4, hn0, ‹2 * V * k * n ≤ (n - 1) * n›]
    have b2 : 36 * (V * J) < R := by
      have : 36 * (V * J) ≤ 4 * n ^ 2 * V ^ 2 * K := by
        have c1 : 36 ≤ 4 * n ^ 2 := by nlinarith only [hn3]
        have c2 : V ≤ V ^ 2 := by nlinarith only [hV]
        have c3 : V * J ≤ V ^ 2 * K := mul_le_mul c2 hKJ hJ0.le (by positivity)
        nlinarith only [c1, c3, mul_pos hV0 hJ0]
      linarith only [this, hK4]
    have b3 : R ≤ R * (n - 2 * V * k) := by nlinarith only [hR0, h2Vk]
    have : 59 * R < 72 * (P * n) := by linarith only [eI, b1, b2, b3]
    rw [hR] at this
    have : P * (59 * Q) < P * (72 * n) := by linarith only [this]
    have : 59 * Q < 72 * n := lt_of_mul_lt_mul_left this hP0.le
    linarith only [this, hn0]
  -- P ∣ L
  have hDS : S ^ 2 < D := by
    have a1 : S ^ 3 ≤ Z := by nlinarith only [hZS, hh, pow_pos hS0 3]
    have a2 : Z ≤ D * Y := by rw [hd1]; nlinarith only [hd, hZ0]
    have a3 : D * Y < D * S := mul_lt_mul_of_pos_left hYS hD0
    have : S ^ 2 * S < D * S := by nlinarith only [a1, a2, a3]
    exact lt_of_mul_lt_mul_right this hS0.le
  have hPLt : P < L := by
    have : D ≤ W * D := by nlinarith only [hW, hD0]
    nlinarith only [this, eL, hDS, hRS', hRP, hS]
  have hPdvd := hPL hPLt
  -- J ≡ W d n h (mod P)
  have hcong : P ∣ J - W * d * n * h := by
    have e : J - W * d * n * h =
        S ^ 2 * (L * Y) - W * S * (d * E) + P * (W * d * h * Q - P * Q * B) := by
      rw [hJd, eE, ← eL]; rw [hR] at hn
      have : S - n = P * Q := by linarith only [hn]
      linear_combination (W * d * h) * this - (S ^ 2 * W) * hd1
    rw [e]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPdvd Y) _)
      (dvd_mul_of_dvd_right hPdE _)) (dvd_mul_right _ _)
  have h3R : 3 * R < 4 * n * P := by
    rw [hR]; have := mul_lt_mul_of_pos_left h3Q hP0; linarith only [this]
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have hK0 : 0 ≤ K := le_trans hJ0.le hKJ
  have hVK : J ≤ V ^ 2 * K := le_trans hKJ (le_mul_of_one_le_left hK0 hV2)
  have c2 : 4 * n ^ 2 * J < R := by
    have := mul_le_mul_of_nonneg_left hVK (by positivity : (0:ℤ) ≤ 4 * n ^ 2)
    linarith only [this, hK4]
  have hJP : J < P := by
    have a1 : n * (12 * n * J) < n * (4 * P) := by linarith only [c2, h3R]
    have a2 := lt_of_mul_lt_mul_left a1 hn0.le
    have a3 : 1 * J ≤ n * J := mul_le_mul_of_nonneg_right hn1 hJ0.le
    linarith only [a2, a3, hJ0]
  have hWP : W * d * n * h < P := by
    have : 4 * n ^ 2 * (W * d * h) < R := by
      have b1 : W * d * h ≤ K := by
        have : W * d * h * 1 ≤ W * d * h * J := mul_le_mul_of_nonneg_left hJ1 (by positivity)
        rw [hKd]; linarith only [this]
      have b2 : W * d * h ≤ V ^ 2 * K := le_trans b1 (le_mul_of_one_le_left hK0 hV2)
      have := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℤ) ≤ 4 * n ^ 2)
      linarith only [this, hK4]
    have a1 : n * (12 * (W * d * n * h)) < n * (4 * P) := by linarith only [this, h3R]
    have a2 := lt_of_mul_lt_mul_left a1 hn0.le
    linarith only [a2, mul_pos (mul_pos (mul_pos hW0 hd0) hn0) hh0]
  have hJeq : J = W * d * n * h := by
    obtain ⟨t, ht⟩ := hcong
    have hWdnh : 0 < W * d * n * h := by positivity
    have : t = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · nlinarith only [ht, h1, hP0, hJ0, hWP]
      · nlinarith only [ht, h1, hP0, hJP, hWdnh]
    rw [this, mul_zero] at ht; linarith
  have hJn : n ≤ J := by
    rw [hJeq]
    have : 1 ≤ W * d * h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW hd) hh
    have := mul_le_mul_of_nonneg_left this hn0.le
    linarith only [this]
  have hn3R : 4 * n ^ 3 < R := by
    have : n ≤ V ^ 2 * K := le_trans hJn hVK
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℤ) ≤ 4 * n ^ 2)
    linarith only [this, hK4]
  -- the final contradiction
  have hpos : P ≤ n * k + 2 * J := by
    rw [e6b]
    have : 0 < n * g - 2 * Q * k := by
      have : 0 < n * k + 2 * J := by positivity
      rw [e6b] at this; exact pos_of_mul_pos_right this hP0.le
    nlinarith only [this, hP0]
  have hk2 : 2 * k ≤ n - 1 := by nlinarith only [h2Vk, hV, hk1]
  have c1 : 8 * n ^ 2 * k < R := by
    have := mul_le_mul_of_nonneg_left hk2 (by positivity : (0:ℤ) ≤ 4 * n ^ 2)
    linarith only [this, hn3R, (by positivity : (0:ℤ) < 4 * n ^ 2)]
  have : 24 * n ^ 2 * P < 4 * n ^ 2 * P + 16 * n * P := by
    have a1 : 24 * n ^ 2 * P ≤ 3 * n * (8 * n ^ 2 * k) + 12 * (4 * n ^ 2 * J) := by
      have := mul_le_mul_of_nonneg_left hpos (by positivity : (0:ℤ) ≤ 24 * n ^ 2)
      linarith only [this]
    have a2 : 3 * n * (8 * n ^ 2 * k) < 3 * n * R := mul_lt_mul_of_pos_left c1 (by positivity)
    have a3 := mul_lt_mul_of_pos_left h3R hn0
    linarith only [a1, a2, a3, c2, h3R]
  have := mul_le_mul_of_nonneg_right hn3 (mul_pos hn0 hP0).le
  linarith only [this, ‹24 * n ^ 2 * P < 4 * n ^ 2 * P + 16 * n * P›, mul_pos hn0 hP0]

/-- A prime `q` with `q ∣ Q` and `gcd(q, S Y) = 1` separates `S^2 Y` from `P^2 Q B`. -/
theorem J_ne {q P Q S Y B : ℕ} (hq : q.Prime) (hqQ : q ∣ Q) (hqS : q.Coprime S) (hqY : q.Coprime Y) :
    S ^ 2 * Y ≠ P ^ 2 * Q * B := by
  intro h
  have : q ∣ S ^ 2 * Y := h ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqQ _) _)
  rcases (Nat.Prime.dvd_mul hq).1 this with h1 | h1
  · exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hqS)
      h1)
  · exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hqY h1)

/-- Ledger L26 (Codex round 10, Result 1): every three-prime solution of this shape has
`c + 1 < 4 γ`. -/
theorem L26 {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    c + 1 < 4 * γ := by
  by_contra hc; push Not at hc
  obtain ⟨W, D, f, V, Y, g, H, Z, h', ⟨hW, hD, hf, -, eD, ef, cFD, cpD⟩,
    ⟨hV, hY, hg, -, eY, eg, cBY, cqY⟩, ⟨hH, hZ, hh, -, eZ, eh, cEZ, csZ⟩, heq⟩ :=
    setup10 hp hq hs hpq hps hqs hu hm hα hb hγ h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hP2 : 2 ≤ p ^ α := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hQ2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hS2 : 2 ≤ s ^ γ := le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hM4 : (s ^ γ) ^ 4 ≤ s ^ (c + 1) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hs.pos (by omega)
  have cPS : (p ^ α).Coprime (s ^ γ) := ((Nat.coprime_primes hp hs).2 hps).pow _ _
  have cQS : (q ^ b).Coprime (s ^ γ) := ((Nat.coprime_primes hq hs).2 hqs).pow _ _
  have hJ := J_ne (P := p ^ α) (Q := q ^ b) (S := s ^ γ) (Y := Y) (B := q ^ b * Y + g) hq (dvd_pow_self q (by omega))
    (((Nat.coprime_primes hq hs).2 hqs).pow_right γ) cqY
  have hJ' := J_ne (P := q ^ b) (Q := p ^ α) (S := s ^ γ) (Y := D) (B := p ^ α * D + f) hp (dvd_pow_self p (by omega))
    (((Nat.coprime_primes hp hs).2 hps).pow_right γ) cpD
  have hRS : p ^ α * q ^ b ≠ s ^ γ := by
    intro he
    have : s ∣ p ^ α * q ^ b := he ▸ dvd_pow_self s (by omega)
    rcases (Nat.Prime.dvd_mul hs).1 this with h1 | h1
    · exact hps ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h1)).symm
    · exact hqs ((Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h1)).symm
  have hPL : p ^ α < p ^ u → p ^ α ∣ p ^ u := fun hlt =>
    Nat.pow_dvd_pow p ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt).le
  have hQX : q ^ b < q ^ m → q ^ b ∣ q ^ m := fun hlt =>
    Nat.pow_dvd_pow q ((Nat.pow_lt_pow_iff_right hq.one_lt).1 hlt).le
  -- D Y = d Z
  have cZ : (s ^ γ * (s ^ γ * Z + h')).Coprime Z :=
    Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left γ csZ, cEZ⟩
  obtain ⟨d, hd⟩ : Z ∣ D * Y := by
    apply cZ.symm.dvd_of_dvd_mul_left
    exact ⟨p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * Y + g), by
      rw [show Z * (p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * Y + g)) =
        p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * Y + g) * Z by ring, heq]; ring⟩
  have hd2 : p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * Y + g) = d * s ^ γ * (s ^ γ * Z + h') := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Z)
    rw [heq, show s ^ γ * D * Y * (s ^ γ * Z + h') = s ^ γ * (D * Y) * (s ^ γ * Z + h') by ring, hd]
    ring
  have hPdE : p ^ α ∣ d * (s ^ γ * Z + h') := by
    apply cPS.dvd_of_dvd_mul_left
    exact ⟨q ^ b * (p ^ α * D + f) * (q ^ b * Y + g), by rw [← mul_assoc, mul_comm (s ^ γ) d, ← hd2]; ring⟩
  have hQdE : q ^ b ∣ d * (s ^ γ * Z + h') := by
    apply cQS.dvd_of_dvd_mul_left
    exact ⟨p ^ α * (p ^ α * D + f) * (q ^ b * Y + g), by rw [← mul_assoc, mul_comm (s ^ γ) d, ← hd2]; ring⟩
  generalize p ^ α = P at *
  generalize q ^ b = Q at *
  generalize s ^ γ = S at *
  generalize p ^ u = L at *
  generalize q ^ m = X at *
  generalize s ^ (c + 1) = M at *
  rcases le_total X L with hXL | hLX
  · exact R1_core (P := P) (Q := Q) (S := S) (L := L) (X := X) (M := M) (F := P * D + f)
      (B := Q * Y + g) (E := S * Z + h') (d := d) (W := W) (D := D) (f := f) (V := V) (Y := Y)
      (g := g) (H := H) (Z := Z) (h := h')
      (by exact_mod_cast hW) (by exact_mod_cast hV) (by exact_mod_cast hH) (by exact_mod_cast hP2)
      (by exact_mod_cast hQ2) (by exact_mod_cast hS2) (by exact_mod_cast hD) (by exact_mod_cast hY)
      (by exact_mod_cast hZ) (by exact_mod_cast hf) (by exact_mod_cast hg) (by exact_mod_cast hh)
      (by exact_mod_cast eD) (by push_cast; ring) (by exact_mod_cast ef)
      (by exact_mod_cast eY) (by push_cast; ring) (by exact_mod_cast eg)
      (by exact_mod_cast eZ) (by push_cast; ring) (by exact_mod_cast eh)
      (by exact_mod_cast hd.trans (mul_comm _ _)) (by exact_mod_cast hd2)
      (by exact_mod_cast hXL) (by exact_mod_cast hM4)
      (by exact_mod_cast hJ) (by exact_mod_cast hRS)
      (fun hlt => by exact_mod_cast hPL (by exact_mod_cast hlt))
      (by exact_mod_cast hPdE)
  · exact R1_core (P := Q) (Q := P) (S := S) (L := X) (X := L) (M := M) (F := Q * Y + g)
      (B := P * D + f) (E := S * Z + h') (d := d) (D := Y) (Y := D) (W := V) (V := W)
      (f := g) (g := f) (H := H) (Z := Z) (h := h')
      (by exact_mod_cast hV) (by exact_mod_cast hW) (by exact_mod_cast hH) (by exact_mod_cast hQ2)
      (by exact_mod_cast hP2) (by exact_mod_cast hS2) (by exact_mod_cast hY) (by exact_mod_cast hD)
      (by exact_mod_cast hZ) (by exact_mod_cast hg) (by exact_mod_cast hf) (by exact_mod_cast hh)
      (by exact_mod_cast eY) (by push_cast; ring) (by exact_mod_cast eg)
      (by exact_mod_cast eD) (by push_cast; ring) (by exact_mod_cast ef)
      (by exact_mod_cast eZ) (by push_cast; ring) (by exact_mod_cast eh)
      (by have := hd.trans (mul_comm _ _); rw [mul_comm D] at this; exact_mod_cast this)
      (by have : Q * P * (Q * Y + g) * (P * D + f) = d * S * (S * Z + h') := by rw [← hd2]; ring
          exact_mod_cast this)
      (by exact_mod_cast hLX) (by exact_mod_cast hM4)
      (by exact_mod_cast hJ') (by rw [mul_comm]; exact_mod_cast hRS)
      (fun hlt => by exact_mod_cast hQX (by exact_mod_cast hlt))
      (by exact_mod_cast hQdE)

end GuyB11
