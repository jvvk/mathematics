import LeanProofs.GuyB11.ResultOne

/-!
# Guy B11, ledger L27 (Codex round 10, Result 2): `c + 1 < 2 γ` if `m ∣ b` or `u ∣ α`

Notation of `ResultOne`. With `m ∣ b` we have `Y = 1`. Put `T = Q B`. The strict case
`c + 1 > 2 γ` gives `Z > S^2`, and then the bound `W J d Z < S^2` is impossible (`R2_strict_core`).
In the boundary case `c + 1 = 2 γ`: `Z = S + 1`, `h = 1`, `E = S^2 + S + 1`, `D = d (S + 1)`,
`T = d a`, `P ∣ E`, `p` odd, `P ∣ L`; `J = S^2 - P^2 d a ≥ 1`, `J (S+1) = P f a - S`;
`N = f S - P d (J + 1)` with `N S = J (P d + f)` and `(N - f)(S + 1) = f J - (P d + f)`;
`W N ≡ J + 1`, `W d J ≡ 1`, `W^2 d (N - f) ≡ 1 + 2 W d (mod P)`. The three signs of `t = N - f`
each give a contradiction (`R2_bnd_core`); `t = 0` forces `P = 3`, `S = J^2`,
`9 T = J (J - 1)(J^2 + J + 1)`, which `t0_case` excludes by splitting the prime power `Q`.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- The case `t = 0` of Result 2: no prime power `Q = q^b` (`q ≠ 3`, `q ∤ J`) with
`Q < B < 2 Q` has `9 Q B = J (J - 1)(J^2 + J + 1)` for `J = 3 d + 1 ≥ 4`. -/
theorem t0_case {q b Q B J d : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hQ : Q = q ^ b) (hb : 1 ≤ b)
    (hqJ : ¬ q ∣ J) (hJ : J = 3 * d + 1) (hd : 1 ≤ d) (hB1 : Q < B) (hB2 : B < 2 * Q)
    (h9 : 9 * (Q * B) = J * (J - 1) * (J ^ 2 + J + 1)) : False := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
  have hK : K = 3 * d := by omega
  have hK3 : 3 ≤ K := by omega
  simp only [Nat.add_sub_cancel] at h9
  have e3 : (K + 1) ^ 2 + (K + 1) + 1 = K ^ 2 + 3 * K + 3 := by ring
  rw [e3] at h9
  have hQ2 : 2 ≤ Q := by rw [hQ]; exact le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have cq : ∀ n, ¬ q ∣ n → Q.Coprime n := fun n hn => by
    rw [hQ]; exact Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hq).2 hn)
  have hQd : Q ∣ K * (K ^ 2 + 3 * K + 3) := by
    have : Q ∣ (K + 1) * (K * (K ^ 2 + 3 * K + 3)) :=
      ⟨9 * B, by rw [show (K + 1) * (K * (K ^ 2 + 3 * K + 3)) = (K + 1) * K * (K ^ 2 + 3 * K + 3)
        by ring, ← h9]; ring⟩
    exact (cq _ hqJ).dvd_of_dvd_mul_left this
  have hQB : Q * Q < Q * B := Nat.mul_lt_mul_of_pos_left hB1 (by omega)
  have hQB2 : Q * B < Q * (2 * Q) := Nat.mul_lt_mul_of_pos_left hB2 (by omega)
  by_cases hq1 : q ∣ K
  · have hq2 : ¬ q ∣ K ^ 2 + 3 * K + 3 := by
      intro h2
      have h3 : q ∣ K * (K + 3) := dvd_mul_of_dvd_left hq1 _
      have : q ∣ (K ^ 2 + 3 * K + 3) - K * (K + 3) := Nat.dvd_sub h2 h3
      rw [show K ^ 2 + 3 * K + 3 - K * (K + 3) = 3 by
        rw [show K ^ 2 + 3 * K + 3 = K * (K + 3) + 3 by ring]; omega] at this
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 this)
    have hQK : Q ∣ K := (cq _ hq2).dvd_of_dvd_mul_right hQd
    have hle : Q ≤ K := Nat.le_of_dvd (by omega) hQK
    have : 18 * K ^ 2 ≤ (K + 1) * K * (K ^ 2 + 3 * K + 3) := by
      have : 18 ≤ (K + 1) * (K ^ 2 + 3 * K + 3) / 1 := by
        simp only [Nat.div_one]; nlinarith only [hK3]
      nlinarith only [this, hK3]
    have : K * K < Q * Q := by nlinarith only [this, h9, hQB2]
    nlinarith only [this, hle]
  · have hQ3 : Q ∣ K ^ 2 + 3 * K + 3 := (cq _ hq1).dvd_of_dvd_mul_left hQd
    have h33 : 3 ∣ K ^ 2 + 3 * K + 3 := ⟨3 * d ^ 2 + 3 * d + 1, by rw [hK]; ring⟩
    have c3 : Nat.Coprime 3 Q := (cq 3 (fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq
      Nat.prime_three).1 h))).symm
    obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd c3 h33 hQ3
    have hlow : 3 * Q < K ^ 2 + 3 * K + 3 := by
      have a1 : 9 * (Q * Q) < (K + 1) * K * (K ^ 2 + 3 * K + 3) := by linarith only [h9, hQB]
      have a2 : (K + 1) * K * (K ^ 2 + 3 * K + 3) < (K ^ 2 + 3 * K + 3) ^ 2 := by
        nlinarith only [hK3]
      have : (3 * Q) ^ 2 < (K ^ 2 + 3 * K + 3) ^ 2 := by nlinarith only [a1, a2]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have hhigh : K ^ 2 + 3 * K + 3 < 6 * Q := by
      have a1 : (K ^ 2 + 3 * K + 3) ^ 2 < 2 * ((K + 1) * K * (K ^ 2 + 3 * K + 3)) := by
        have : K ^ 2 + 3 * K + 3 < 2 * ((K + 1) * K) := by nlinarith only [hK3]
        have := Nat.mul_lt_mul_of_pos_right this (by positivity : 0 < K ^ 2 + 3 * K + 3)
        nlinarith only [this]
      have : (K ^ 2 + 3 * K + 3) ^ 2 < (6 * Q) ^ 2 := by nlinarith only [a1, h9, hQB2]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    rw [hi] at hlow hhigh
    have : 1 < i := by
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left (3 * Q) hc
      omega
    have : 3 * Q * 2 ≤ 3 * Q * i := Nat.mul_le_mul_left _ this
    omega

/-- Result 2, strict case `c + 1 > 2 γ` (so `Z > S^2`), with `Y = 1`. -/
theorem R2_strict_core {P Q S W D f F g B H Z h E d : ℤ}
    (hW : 1 ≤ W) (hH : 1 ≤ H) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hS : 2 ≤ S)
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (eF : F = P * D + f) (ef : W * f + 1 = P) (eB : B = Q + g)
    (eE : E = S * Z + h) (eh : H * h + 1 = S)
    (hd1 : D = d * Z) (hd2 : P * Q * F * B = d * S * E)
    (hZS : S ^ 2 < Z) (hJ : S ^ 2 ≠ P ^ 2 * Q * B) : False := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 < S := by linarith
  have hZ0 : 0 < Z := by linarith
  have hD0 : 0 < D := by linarith
  have hW0 : 0 < W := by linarith
  have hd : 1 ≤ d := by
    by_contra hc; push Not at hc
    have : d * Z ≤ 0 := by nlinarith only [hc, hZ0]
    linarith only [this, hd1, hD]
  have hB0 : 0 < B := by linarith
  have eq1 : P * Q * F * B * Z = S * D * E := by
    rw [hd1]; linear_combination Z * hd2
  have hhS : h ≤ S - 1 := by nlinarith only [eh, hH, hh]
  have hShZ : S * h < Z := by nlinarith only [hhS, hZS, hS0]
  obtain ⟨J, hJd⟩ : ∃ J, J = S ^ 2 - P ^ 2 * Q * B := ⟨_, rfl⟩
  have eJ : J * D * Z = P * Q * B * f * Z - S * h * D := by
    rw [hJd]; rw [eF, eE] at eq1; linear_combination -eq1
  have hJ1 : 1 ≤ J := by
    have hJ0 : J ≠ 0 := by rw [hJd]; exact sub_ne_zero.2 hJ
    have : -(D * Z) < J * (D * Z) := by
      have a1 : S * h * D < Z * D := mul_lt_mul_of_pos_right hShZ hD0
      have a2 : 0 < P * Q * B * f * Z := by
        have : 0 < f := by linarith
        positivity
      linarith only [a1, a2, eJ]
    have : -1 < J := by
      by_contra hc; push Not at hc
      nlinarith only [hc, this, mul_pos hD0 hZ0]
    omega
  have hJ0 : 0 < J := by linarith
  have a1 : J * D < P * Q * B * f := by
    have : J * D * Z < P * Q * B * f * Z := by
      have := mul_pos (mul_pos hS0 (by linarith : (0:ℤ) < h)) hD0
      linarith only [eJ, this]
    exact lt_of_mul_lt_mul_right this hZ0.le
  have a2 : W * (J * d * Z) < S ^ 2 := by
    have b1 : W * (J * D) < W * (P * Q * B * f) := mul_lt_mul_of_pos_left a1 hW0
    have b2 : W * (P * Q * B * f) < P ^ 2 * Q * B := by
      have : W * (P * Q * B * f) = P * Q * B * (W * f) := by ring
      rw [this, show W * f = P - 1 by linarith]
      have := mul_pos (mul_pos hP0 hQ0) hB0
      linarith only [this]
    rw [hd1] at b1
    linarith only [b1, b2, hJd, hJ1]
  have : W * J * d * Z ≥ Z := by
    have : 1 ≤ W * J * d := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW hJ1) hd
    nlinarith only [this, hZ0]
  linarith only [this, a2, hZS]

/-- Result 2, boundary case `c + 1 = 2 γ` (so `Z = S + 1`, `h = 1`), with `Y = 1`. -/
theorem R2_bnd_core {P Q S L W D f F g B d : ℤ}
    (hW : 1 ≤ W) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hS : 2 ≤ S) (hD : 1 ≤ D) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (eL : W * D + 1 = L) (eF : F = P * D + f) (ef : W * f + 1 = P) (eB : B = Q + g)
    (hd1 : D = d * (S + 1)) (hd2 : P * Q * F * B = d * S * (S ^ 2 + S + 1))
    (hJ : S ^ 2 ≠ P ^ 2 * Q * B) (hRS : P * Q ≠ S)
    (hPL : P < L → P ∣ L) (hdT : d ∣ Q * B) (hPE : P ∣ S ^ 2 + S + 1)
    (hW2 : Odd P → 2 ≤ W)
    (ht0 : ∀ J d' : ℤ, P = 3 → 1 ≤ d' → J = 3 * d' + 1 → S = J ^ 2 →
      9 * (Q * B) = J * (J - 1) * (J ^ 2 + J + 1) → False) : False := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 < S := by linarith
  have hD0 : 0 < D := by linarith
  have hW0 : 0 < W := by linarith
  have hf0 : 0 < f := by linarith
  have hB0 : 0 < B := by linarith
  have hd : 1 ≤ d := by
    by_contra hc; push Not at hc
    have : d * (S + 1) ≤ 0 := by nlinarith only [hc, hS0]
    linarith only [this, hd1, hD]
  have hd0 : 0 < d := by linarith
  obtain ⟨a, ha⟩ := hdT
  have ha0 : 0 < a := by
    have : 0 < d * a := by rw [← ha]; positivity
    exact pos_of_mul_pos_right this hd0.le
  -- P F a = S E
  have hPFa : P * F * a = S * (S ^ 2 + S + 1) := by
    have : d * (P * F * a) = d * (S * (S ^ 2 + S + 1)) := by
      linear_combination (P * F) * ha.symm + hd2
    exact mul_left_cancel₀ hd0.ne' this
  -- p odd, W ≥ 2
  have hPodd : Odd P := by
    obtain ⟨e, he⟩ := hPE
    have hEodd : Odd (S ^ 2 + S + 1) := by
      have : S ^ 2 + S + 1 = S * (S + 1) + 1 := by ring
      rw [this]; exact (Int.even_mul_succ_self S).add_one
    rw [he] at hEodd
    exact (Int.odd_mul.1 hEodd).1
  have hW2' := hW2 hPodd
  -- R < S
  have hRS' : P * Q < S := by
    have a1 : P * Q * (P * D) * Q < P * Q * F * B := by
      rw [eF, eB]
      have := mul_pos (mul_pos hP0 hQ0) (mul_pos (mul_pos hP0 hD0) hg)
      have := mul_pos (mul_pos hP0 hQ0) (mul_pos hf0 (by linarith : (0:ℤ) < Q + g))
      linarith
    rw [hd2, hd1] at a1
    have a2 : (P * Q) ^ 2 * (S + 1) * d < (S ^ 2 + 1) * (S + 1) * d := by
      nlinarith only [a1, hd0, hS0]
    have a3 : (P * Q) ^ 2 < S ^ 2 + 1 :=
      lt_of_mul_lt_mul_right (by linarith only [a2] : (P * Q) ^ 2 * ((S + 1) * d) <
        (S ^ 2 + 1) * ((S + 1) * d)) (by positivity)
    have a4 : P * Q ≤ S := by nlinarith only [a3, hS0, mul_pos hP0 hQ0]
    exact lt_of_le_of_ne a4 hRS
  have hPdvd : P ∣ L := hPL (by
    rw [← eL, hd1]
    have : S + 1 ≤ W * (d * (S + 1)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hW hd)
    have : P ≤ P * Q := le_mul_of_one_le_right hP0.le (by linarith)
    linarith)
  -- J
  obtain ⟨J, hJd⟩ : ∃ J, J = S ^ 2 - P ^ 2 * d * a := ⟨_, rfl⟩
  have e7 : J * (S + 1) = P * f * a - S := by
    rw [hJd]; rw [eF, hd1] at hPFa; linear_combination -hPFa
  have hJ1 : 1 ≤ J := by
    have hJ0 : J ≠ 0 := by
      rw [hJd, mul_assoc (P ^ 2) d a, ← ha, ← mul_assoc]; exact sub_ne_zero.2 hJ
    have : -(S + 1) < J * (S + 1) := by
      rw [e7]; have := mul_pos (mul_pos hP0 hf0) ha0; linarith only [this]
    have : -1 < J := by
      by_contra hc; push Not at hc
      nlinarith only [hc, this, hS0]
    omega
  -- N
  obtain ⟨N, hN⟩ : ∃ N, N = f * S - P * d * (J + 1) := ⟨_, rfl⟩
  have eNS : N * S = J * (P * d + f) := by
    rw [hN]; linear_combination (-(P * d)) * e7 - f * hJd
  have e8 : (N - f) * (S + 1) = f * J - (P * d + f) := by
    rw [hN]; rw [hN] at eNS; linear_combination eNS
  -- congruences mod P
  have c1 : P ∣ W * N - (J + 1) := by
    have e : W * N - (J + 1) = P * (S - W * d * (J + 1) + P * d * a) - (S ^ 2 + S + 1) := by
      rw [hN, hJd]; linear_combination S * ef
    rw [e]; exact dvd_sub (dvd_mul_right _ _) hPE
  have c3 : P ∣ W * d * J - 1 := by
    have e : W * d * J - 1 = W * d * (S ^ 2 + S + 1) - L - P * (P * d * a * W * d) := by
      rw [hJd, ← eL, hd1]; ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hPE _) hPdvd) (dvd_mul_right _ _)
  have c4 : P ∣ W ^ 2 * d * (N - f) - (1 + 2 * W * d) := by
    have e : W ^ 2 * d * (N - f) - (1 + 2 * W * d) =
        W * d * (W * N - (J + 1)) + (W * d * J - 1) - P * (W * d) := by
      linear_combination (-(W * d)) * ef
    rw [e]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right c1 _) c3) (dvd_mul_right _ _)
  rcases lt_trichotomy (N - f) 0 with ht | ht | ht
  · -- t < 0
    have hPdf : S < P * d + f := by
      have : (N - f) * (S + 1) ≤ -(S + 1) := by nlinarith only [ht, hS0]
      have : 0 ≤ f * J := by positivity
      linarith
    have hNJ : J < N := by
      have : J * S < N * S := by
        rw [eNS]; exact mul_lt_mul_of_pos_left hPdf (by linarith)
      exact lt_of_mul_lt_mul_right this hS0.le
    have i1 : J + 1 < W * N := by nlinarith only [hNJ, hW2', hJ1]
    have i2 : W * N < P := by
      have : W * N ≤ W * (f - 1) := mul_le_mul_of_nonneg_left (by linarith) hW0.le
      linarith only [this, ef, hW0]
    obtain ⟨e, he⟩ := c1
    have : e = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · have : P * e ≤ -P := by nlinarith only [h1, hP0]
        linarith only [he, this, i1, hP0]
      · have : P ≤ P * e := by nlinarith only [h1, hP0]
        linarith only [he, this, i2, hJ1]
    rw [this, mul_zero] at he; linarith
  · -- t = 0
    have hNf : N = f := by linarith
    have hS1 : P ∣ S - 1 := by
      have : W * N - (J + 1) = (P - 1) - (J + 1) := by rw [hNf]; linarith only [ef]
      have h2 : S - 1 = (S ^ 2 + S + 1) + (W * N - (J + 1)) - P - P * (P * d * a) := by
        rw [this, hJd]; ring
      rw [h2]
      exact dvd_sub (dvd_sub (dvd_add hPE c1) dvd_rfl) (dvd_mul_right _ _)
    have hP3 : P ∣ 3 := by
      have : (3 : ℤ) = (S ^ 2 + S + 1) - (S - 1) * (S + 2) := by ring
      rw [this]; exact dvd_sub hPE (dvd_mul_of_dvd_left hS1 _)
    have hP3' : P = 3 := by
      have := Int.le_of_dvd (by norm_num) hP3
      interval_cases P
      · norm_num at hPodd
      · rfl
    subst hP3'
    have hWf : W = 2 ∧ f = 1 := by
      have : W * f = 2 := by linarith
      have : W ≤ 2 := by nlinarith only [this, hf]
      have hW2e : W = 2 := by linarith
      subst hW2e; constructor <;> linarith
    obtain ⟨rfl, rfl⟩ := hWf
    have hJ3 : J = 3 * d + 1 := by
      rw [ht] at e8; simp only [zero_mul] at e8; linarith only [e8]
    have hSJ : S = J ^ 2 := by
      rw [hNf, hJ3] at eNS; rw [hJ3]; nlinarith only [eNS]
    apply ht0 J d rfl hd hJ3 hSJ
    have : J = J ^ 4 - 9 * (Q * B) := by
      linear_combination hJd + (S + J ^ 2) * hSJ + 9 * ha
    linear_combination this
  · -- t > 0
    have hNpos : 0 < N := by linarith
    have i1 : P * d * J < f * S := by
      have : 0 < f * S - P * d * (J + 1) := by rw [← hN]; exact hNpos
      nlinarith only [this, mul_pos hP0 hd0]
    have i2 : (N - f) * (S + 1) < f * J := by
      rw [e8]; nlinarith only [hP0, hd0, hf0]
    have i3 : W ^ 2 * d * (N - f) < P := by
      have b1 : P * (W ^ 2 * d * ((N - f) * (S + 1))) < P * (W ^ 2 * d * (f * J)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left i2 (by positivity)) hP0
      have b2 : P * (W ^ 2 * d * (f * J)) < W ^ 2 * f ^ 2 * S := by
        have := mul_lt_mul_of_pos_left i1 (by positivity : 0 < W ^ 2 * f)
        linarith only [this]
      have b3 : W ^ 2 * f ^ 2 * S < P ^ 2 * (S + 1) := by
        have : (W * f) ^ 2 < P ^ 2 := by
          have : W * f < P := by linarith only [ef]
          nlinarith only [this, mul_pos hW0 hf0]
        nlinarith only [this, hS0, mul_pos hW0 hf0]
      have : P * (W ^ 2 * d * (N - f)) * (S + 1) < P * P * (S + 1) := by
        linarith only [b1, b2, b3]
      have := lt_of_mul_lt_mul_right this (by linarith)
      exact lt_of_mul_lt_mul_left this hP0.le
    have i4 : 2 * W * d ≤ W ^ 2 * d * (N - f) := by
      have : 2 * W ≤ W ^ 2 := by nlinarith only [hW2']
      have : 2 * W * d ≤ W ^ 2 * d := mul_le_mul_of_nonneg_right this hd0.le
      have : W ^ 2 * d ≤ W ^ 2 * d * (N - f) := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    obtain ⟨e, he⟩ := c4
    have : e = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · have : P * e ≤ -P := by nlinarith only [h1, hP0]
        linarith only [he, this, i4, hP]
      · have : P ≤ P * e := by nlinarith only [h1, hP0]
        nlinarith only [he, this, i3, hd0, hW0]
    rw [this, mul_zero] at he
    have : W * (W * d * (N - f) - 2 * d) = 1 := by linear_combination he
    have := Int.eq_one_of_mul_eq_one_right hW0.le this
    linarith

/-- Ledger L27 with `m ∣ b`. -/
theorem L27_mb {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ) (hmb : m ∣ b)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    c + 1 < 2 * γ := by
  by_contra hc; push Not at hc
  obtain ⟨W, D, f, V, Y, g, H, Z, h', ⟨hW, hD, hf, hWd, eD, ef, cFD, cpD⟩,
    ⟨hV, hY, hg, hVd, eY, eg, cBY, cqY⟩, ⟨hH, hZ, hh, hHd, eZ, eh, cEZ, csZ⟩, heq⟩ :=
    setup10 hp hq hs hpq hps hqs hu hm hα hb hγ h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hP2 : 2 ≤ p ^ α := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hQ2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hS2 : 2 ≤ s ^ γ := le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hX2 : 2 ≤ q ^ m := le_trans hq2 (Nat.le_self_pow (by omega) q)
  -- Y = 1
  rw [Nat.gcd_eq_left hmb] at hVd
  have hY1 : Y = 1 := by
    rw [hVd] at eY
    by_contra hne
    have : 2 ≤ Y := by omega
    have : (q ^ m - 1) * 2 ≤ (q ^ m - 1) * Y := Nat.mul_le_mul_left _ this
    omega
  subst hY1
  have cPS : (p ^ α).Coprime (s ^ γ) := ((Nat.coprime_primes hp hs).2 hps).pow _ _
  have cPD : (p ^ α).Coprime D := Nat.Coprime.pow_left α cpD
  have hJ := J_ne (P := p ^ α) (Q := q ^ b) (S := s ^ γ) (Y := 1) (B := q ^ b * 1 + g) hq
    (dvd_pow_self q (by omega)) (((Nat.coprime_primes hq hs).2 hqs).pow_right γ) cqY
  have hRS : p ^ α * q ^ b ≠ s ^ γ := by
    intro he
    have : s ∣ p ^ α * q ^ b := he ▸ dvd_pow_self s (by omega)
    rcases (Nat.Prime.dvd_mul hs).1 this with h1 | h1
    · exact hps ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h1)).symm
    · exact hqs ((Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h1)).symm
  have hPL : p ^ α < p ^ u → p ^ α ∣ p ^ u := fun hlt =>
    Nat.pow_dvd_pow p ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt).le
  have cZ : (s ^ γ * (s ^ γ * Z + h')).Coprime Z :=
    Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left γ csZ, cEZ⟩
  obtain ⟨d, hd⟩ : Z ∣ D * 1 := by
    apply cZ.symm.dvd_of_dvd_mul_left
    exact ⟨p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g), by
      rw [show Z * (p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g)) =
        p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g) * Z by ring, heq]; ring⟩
  rw [mul_one] at hd
  have hd2 : p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g) = d * s ^ γ * (s ^ γ * Z + h') := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Z)
    rw [heq, hd]; ring
  have hgQ : g < q ^ b := by
    have : g ≤ V * g := Nat.le_mul_of_pos_left g (by omega)
    omega
  have hW2 : Odd (p ^ α) → 2 ≤ W := by
    intro ho
    have hpo : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 ho) ((Nat.even_pow' (by omega)).2 even_two)
    have : 3 ≤ p := by have := hp.two_le; omega
    have : 3 ≤ p ^ Nat.gcd u α := le_trans this (Nat.le_self_pow
      (Nat.pos_of_ne_zero (by simp [Nat.gcd_eq_zero_iff]; omega)).ne' p)
    omega
  rcases eq_or_lt_of_le hc with hce | hlt
  · -- boundary c + 1 = 2 γ
    rw [show Nat.gcd (c + 1) γ = γ by rw [← hce]; exact Nat.gcd_eq_right (dvd_mul_left γ 2)] at hHd
    have hh1 : h' = 1 := by
      rw [hHd] at eh
      have : (s ^ γ - 1) * h' = (s ^ γ - 1) * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hh1
    have hZ1 : Z = s ^ γ + 1 := by
      rw [hHd, ← hce, mul_comm 2 γ, pow_mul] at eZ
      have e1 : (s ^ γ - 1) * Z = (s ^ γ - 1) * (s ^ γ + 1) := by
        have : (s ^ γ) ^ 2 = (s ^ γ - 1) * (s ^ γ + 1) + 1 := by
          obtain ⟨t, ht⟩ : ∃ t, s ^ γ = t + 1 := ⟨s ^ γ - 1, by omega⟩
          rw [ht, Nat.add_sub_cancel]; ring
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) e1
    subst hZ1
    have hE : s ^ γ * (s ^ γ + 1) + 1 = (s ^ γ) ^ 2 + s ^ γ + 1 := by ring
    rw [hE] at hd2 heq cEZ
    have cdD : d ∣ D := ⟨s ^ γ + 1, by rw [hd]; ring⟩
    have hdT : d ∣ q ^ b * (q ^ b * 1 + g) := by
      have c1 : d.Coprime (p ^ α * (p ^ α * D + f)) :=
        Nat.coprime_mul_iff_right.2 ⟨Nat.Coprime.coprime_dvd_left cdD cPD.symm,
          Nat.Coprime.coprime_dvd_left cdD cFD.symm⟩
      apply c1.dvd_of_dvd_mul_left
      exact ⟨s ^ γ * ((s ^ γ) ^ 2 + s ^ γ + 1), by
        rw [show p ^ α * (p ^ α * D + f) * (q ^ b * (q ^ b * 1 + g)) =
          p ^ α * q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g) by ring, hd2]; ring⟩
    have hPE : p ^ α ∣ (s ^ γ) ^ 2 + s ^ γ + 1 := by
      have c1 : (p ^ α).Coprime (d * s ^ γ) :=
        Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right cdD cPD) cPS
      apply c1.dvd_of_dvd_mul_left
      exact ⟨q ^ b * (p ^ α * D + f) * (q ^ b * 1 + g), by rw [← hd2]; ring⟩
    have hq3 : p ^ α = 3 → q ≠ 3 := by
      intro h3 hq3
      have : p ∣ 3 := h3 ▸ dvd_pow_self p (by omega)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
      exact hpq (this.trans hq3.symm)
    generalize hPg : p ^ α = P at *
    generalize hQg : q ^ b = Q at *
    generalize hSg : s ^ γ = S at *
    generalize p ^ u = L at *
    apply R2_bnd_core (P := P) (Q := Q) (S := S) (L := L) (W := W) (D := D) (f := f)
      (F := P * D + f) (g := g) (B := Q * 1 + g) (d := d)
      (by exact_mod_cast hW) (by exact_mod_cast hP2) (by exact_mod_cast hQ2)
      (by exact_mod_cast hS2) (by exact_mod_cast hD) (by exact_mod_cast hf) (by exact_mod_cast hg)
      (by exact_mod_cast eD) (by push_cast; ring) (by exact_mod_cast ef) (by push_cast; ring)
      (by rw [hd]; push_cast; ring) (by exact_mod_cast hd2)
      (by have := hJ; simp only [mul_one] at this ⊢; exact_mod_cast this) (by exact_mod_cast hRS)
      (fun hlt => by exact_mod_cast hPL (by exact_mod_cast hlt))
      (by exact_mod_cast hdT) (by exact_mod_cast hPE)
      (fun ho => by
        have : Odd P := by exact_mod_cast ho
        exact_mod_cast hW2 this)
    intro J d' hP3 hd' hJ3 hSJ h9
    have hP3' : P = 3 := by exact_mod_cast hP3
    lift J to ℕ using (by omega)
    lift d' to ℕ using (by omega)
    have hJ3' : J = 3 * d' + 1 := by exact_mod_cast hJ3
    have hSJ' : S = J ^ 2 := by exact_mod_cast hSJ
    have hqJ : ¬ q ∣ J := by
      intro hqJ
      have : q ∣ s ^ γ := hSg ▸ hSJ' ▸ dvd_pow hqJ two_ne_zero
      exact hqs ((Nat.prime_dvd_prime_iff_eq hq hs).1 (hq.dvd_of_dvd_pow this))
    have h9' : 9 * (Q * (Q * 1 + g)) = J * (J - 1) * (J ^ 2 + J + 1) := by
      have h1 : 1 ≤ J := by omega
      have : ((9 * (Q * (Q * 1 + g)) : ℕ) : ℤ) = ((J * (J - 1) * (J ^ 2 + J + 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h1]; linarith only [h9]
      exact_mod_cast this
    exact t0_case hq (hq3 hP3') hQg.symm hb hqJ hJ3' (by exact_mod_cast hd') (by omega) (by omega) h9'
  · -- strict c + 1 > 2 γ
    have hZS : (s ^ γ) ^ 2 < Z := by
      have he : Nat.gcd (c + 1) γ ∣ c + 1 - 2 * γ :=
        Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2)
      have hle : Nat.gcd (c + 1) γ ≤ c + 1 - 2 * γ := Nat.le_of_dvd (by omega) he
      have hM : (s ^ γ) ^ 2 * s ^ Nat.gcd (c + 1) γ ≤ s ^ (c + 1) := by
        rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right hs.pos (by omega)
      have hsg : 1 ≤ s ^ Nat.gcd (c + 1) γ := Nat.one_le_pow _ _ hs.pos
      rw [hHd] at eZ
      have : (s ^ Nat.gcd (c + 1) γ - 1) * (s ^ γ) ^ 2 < (s ^ Nat.gcd (c + 1) γ - 1) * Z := by
        have h4 : 4 ≤ (s ^ γ) ^ 2 := by nlinarith only [hS2]
        have : (s ^ γ) ^ 2 * s ^ Nat.gcd (c + 1) γ =
            (s ^ Nat.gcd (c + 1) γ - 1) * (s ^ γ) ^ 2 + (s ^ γ) ^ 2 := by
          obtain ⟨t, ht⟩ : ∃ t, s ^ Nat.gcd (c + 1) γ = t + 1 := ⟨_ - 1, (Nat.sub_add_cancel hsg).symm⟩
          rw [ht, Nat.add_sub_cancel]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    generalize p ^ α = P at *
    generalize q ^ b = Q at *
    generalize s ^ γ = S at *
    exact R2_strict_core (P := P) (Q := Q) (S := S) (W := W) (D := D) (f := f) (F := P * D + f)
      (g := g) (B := Q * 1 + g) (H := H) (Z := Z) (h := h') (E := S * Z + h') (d := d)
      (by exact_mod_cast hW) (by exact_mod_cast hH) (by exact_mod_cast hP2)
      (by exact_mod_cast hQ2) (by exact_mod_cast hS2) (by exact_mod_cast hD) (by exact_mod_cast hZ)
      (by exact_mod_cast hf) (by exact_mod_cast hg) (by exact_mod_cast hh)
      (by push_cast; ring) (by exact_mod_cast ef) (by push_cast; ring) (by push_cast; ring)
      (by exact_mod_cast eh) (by rw [hd]; push_cast; ring) (by exact_mod_cast hd2)
      (by exact_mod_cast hZS) (by have := hJ; simp only [mul_one] at this ⊢; exact_mod_cast this)

/-- Ledger L27 (Codex round 10, Result 2): if `m ∣ b` or `u ∣ α` then `c + 1 < 2 γ`. -/
theorem L27 {p q s u m α b γ c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hγ : 1 ≤ γ) (hdiv : m ∣ b ∨ u ∣ α)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + γ))) :
    c + 1 < 2 * γ := by
  rcases hdiv with hmb | huα
  · exact L27_mb hp hq hs hpq hps hqs hu hm hα hb hγ hmb h
  · refine L27_mb hq hp hs hpq.symm hqs hps hm hu hb hα hγ huα ?_
    rw [mul_comm (q ^ (m - 1 + b)), mul_comm (q ^ (m - 1))]; exact h

/-- Ledger L27, the case `γ = 1`: no power of `s` divides the gcd (`c = 0`). -/
theorem L27_gamma_one {p q s u m α b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hu : 1 ≤ u) (hm : 1 ≤ m) (hα : 1 ≤ α)
    (hb : 1 ≤ b) (hdiv : m ∣ b ∨ u ∣ α)
    (h : A (p ^ (u - 1 + α) * q ^ (m - 1 + b) * s ^ c) = A (p ^ (u - 1) * q ^ (m - 1) * s ^ (c + 1))) :
    c = 0 := by
  have := L27 hp hq hs hpq hps hqs hu hm hα hb le_rfl hdiv h
  omega

end GuyB11
