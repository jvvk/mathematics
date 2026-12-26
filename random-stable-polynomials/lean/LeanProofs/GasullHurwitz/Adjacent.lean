/-
Gasull Problem 21, version 2 of the paper: the parts of Section 8 (adjacent ratios of q_n) that are
not computations or asymptotic analysis.

Formalised, following the paper's proofs:
* `R_seven_one`: the constant of Theorem 4(b), `R(7,1) = (256/(24π³))^(1/14) (3/7)^(3/14) (4/7)^(2/7)`,
  from the definition of `R(p, β)` in Lemma 8.2 (with `Γ(5) = 24`).
* `R_two_lt`: `R(2, 5/12) < 2^(-7/24)`, the inequality `3^6 2^12 < 5^5 π^6` of the proof of Theorem 4(c)
  (the paper writes the left side as `6^3 3^3 2^2 2^7`), using `π > 3.141592`.
* `R_seven_one_pow_lt`: `(256/(24π³))(3/7)^3(4/7)^4 < (8/9)^49`, used for the factor 8/9.
* `moment_interp`: Hölder interpolation `∫ w^{-(θa+(1-θ)b)} ≤ (∫ w^{-a})^θ (∫ w^{-b})^{1-θ}`, which is why
  `log M_k(d)` is convex in `d`; `secant_of_interp`: the secant comparison drawn from it.
* `density_large_steps`: the telescoping count of the proof of Theorem 4(c), with a threshold `δ ≥ 0`.
* `density_decreases`, `density_eight_ninths`: Theorem 4(c)'s two density statements (proportion of
  strict decreases eventually above 7/12, of steps with `q_j < (8/9) q_{j-1}` above 1/2), from the rate
  of Theorem 3, the liminf bound of Theorem 4(c) and, for the second, the bound of Theorem 4(b); these
  three inputs are hypotheses.

Not formalised: Lemma 8.1 (the simplex volume and the Selberg-type moments `S_p`), the Stirling asymptotics of
Lemma 8.2 (so its consequence `ρ ≤ R(7,1)`, Theorem 4(b), is the hypothesis `hρ` of
`density_eight_ninths`), the liminf bound `q_{k+1} ≥ (2^{-1/2}+o(1))M_k(k+2)`,
the per-parity corollary, and the certified ratios of Theorem 4(a), which stay in the Python certificates.
-/
import Mathlib

open Real Filter Topology Finset MeasureTheory

namespace GasullHurwitz.Adjacent


/-- `K_p` of Section 8, with `z = (p+1)/2`. -/
noncomputable def K (p : ℝ) : ℝ :=
  (1 / p) * ((p + 1) / 2 * log ((p + 1) / 2) + (1 - (p + 1) / 2) * log π
    - log (Gamma (1 + (p + 1) / 2)))

/-- `α = 1/(2h)` with `h = p/(p-1)`. -/
noncomputable def alpha (p : ℝ) : ℝ := (p - 1) / (2 * p)

/-- The bound `R(p, β)` of Lemma 8.2. -/
noncomputable def R (p β : ℝ) : ℝ :=
  exp (K p / 2) * (alpha p / β) ^ (alpha p / 2) * (1 - alpha p / β) ^ ((β - alpha p) / 2)

lemma gamma_five : Gamma 5 = 24 := by
  have := Real.Gamma_nat_eq_factorial 4
  norm_num [Nat.factorial] at this ⊢

lemma gamma_five_halves : Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Gamma (1 / 2 + 1) = 1 / 2 * √π := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : Gamma (3 / 2 + 1) = 3 / 2 * Gamma (3 / 2) := Real.Gamma_add_one (by norm_num)
  have e1 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
  have e2 : (3 / 2 + 1 : ℝ) = 5 / 2 := by norm_num
  rw [e1] at h1; rw [e2, h1] at h2; rw [h2]; ring

lemma log_R (p β : ℝ) (hp : 1 < p) (hβ : alpha p < β) :
    log (R p β) = K p / 2 + alpha p / 2 * log (alpha p / β)
      + (β - alpha p) / 2 * log (1 - alpha p / β) := by
  have ha : 0 < alpha p := by unfold alpha; apply div_pos <;> linarith
  have hb : 0 < β := ha.trans hβ
  have h1 : 0 < alpha p / β := div_pos ha hb
  have h2 : 0 < 1 - alpha p / β := by rw [sub_pos, div_lt_one hb]; exact hβ
  unfold R
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_rpow h1, log_rpow h2]

/-- Theorem 4(b): the constant `R(7,1)` is `(256/(24π³))^(1/14) (3/7)^(3/14) (4/7)^(2/7)`. -/
theorem R_seven_one :
    R 7 1 = (256 / (24 * π ^ 3)) ^ (1 / 14 : ℝ) * (3 / 7) ^ (3 / 14 : ℝ) * (4 / 7) ^ (2 / 7 : ℝ) := by
  have hα : alpha 7 = 3 / 7 := by unfold alpha; norm_num
  have hK : K 7 = (1 / 7) * log (256 / (24 * π ^ 3)) := by
    unfold K
    have e : (1 + (7 + 1) / 2 : ℝ) = 5 := by norm_num
    rw [e, gamma_five]
    have hpi : 0 < π := pi_pos
    have h4 : log ((7 + 1) / 2 : ℝ) = 2 * log 2 := by
      rw [show ((7 + 1) / 2 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have h256 : log (256 / (24 * π ^ 3)) = 8 * log 2 - log 24 - 3 * log π := by
      rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) (by positivity), log_pow,
        show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]; norm_num; ring
    rw [h4, h256]; ring
  unfold R
  rw [hα, hK]
  have hx : 0 < 256 / (24 * π ^ 3) := by have := pi_pos; positivity
  rw [rpow_def_of_pos hx]
  norm_num
  ring

/-- The inequality behind Theorem 4(c): `R(2, 5/12) < 2^(-7/24)`, which after raising to the 24th
power is `3^6 2^12 < 5^5 π^6` (the paper writes `6^3 3^3 2^2 2^7 < 5^5 π^6`). -/
theorem R_two_lt : R 2 (5 / 12) < (2 : ℝ) ^ (-(7 / 24 : ℝ)) := by
  have hα : alpha 2 = 1 / 4 := by unfold alpha; norm_num
  have hpi : 0 < π := pi_pos
  have hK : K 2 = (1 / 2) * ((3 / 2) * log (3 / 2) - (1 / 2) * log π - log (3 / 4 * √π)) := by
    unfold K
    have e : (1 + (2 + 1) / 2 : ℝ) = 5 / 2 := by norm_num
    rw [e, gamma_five_halves]; ring_nf
  have hsq : log (√π) = (1 / 2) * log π := by
    rw [Real.sqrt_eq_rpow, log_rpow hpi]
  have hlog : 24 * log (R 2 (5 / 12)) = 6 * log 3 + 5 * log 2 - 5 * log 5 - 6 * log π := by
    rw [log_R 2 (5 / 12) (by norm_num) (by rw [hα]; norm_num), hα, hK]
    rw [log_mul (by norm_num) (by positivity), hsq]
    have l1 : log (3 / 2 : ℝ) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
    have l2 : log (3 / 4 : ℝ) = log 3 - 2 * log 2 := by
      rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; ring
    have l3 : log (1 / 4 / (5 / 12) : ℝ) = log 3 - log 5 := by
      rw [show (1 / 4 / (5 / 12) : ℝ) = 3 / 5 by norm_num, log_div (by norm_num) (by norm_num)]
    have l4 : log (1 - 1 / 4 / (5 / 12) : ℝ) = log 2 - log 5 := by
      rw [show (1 - 1 / 4 / (5 / 12) : ℝ) = 2 / 5 by norm_num, log_div (by norm_num) (by norm_num)]
    rw [l1, l2, l3, l4]; ring
  have hR : 0 < R 2 (5 / 12) := by
    unfold R; have : 0 < alpha 2 := by rw [hα]; norm_num
    rw [hα]; positivity
  rw [← log_lt_log_iff hR (by positivity), log_rpow (by norm_num)]
  -- numeric core: 3^6 2^12 < 5^5 π^6
  have hnum : (3 : ℝ) ^ 6 * 2 ^ 12 < 5 ^ 5 * π ^ 6 := by
    have h := Real.pi_gt_d6
    nlinarith [pow_lt_pow_left₀ h (by norm_num) (by norm_num : (6:ℕ) ≠ 0)]
  have hl := log_lt_log (by positivity) hnum
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at hl
  push_cast at hl
  nlinarith [hlog]

/-- Theorem 4(c), the factor 8/9: `(256/(24π³)) (3/7)^3 (4/7)^4 < (8/9)^49`, so `R(7,1)^14 < (8/9)^49`. -/
theorem R_seven_one_pow_lt : (256 / (24 * π ^ 3)) * (3 / 7) ^ 3 * (4 / 7) ^ 4 < ((8 : ℝ) / 9) ^ 49 := by
  have h := Real.pi_gt_d6
  have h3 : (3.141592 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hp : 0 < π ^ 3 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [h3]



/-- Telescoping over `(M, N]`. -/
lemma sum_Ioc_telescope (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ j ∈ Ioc M N, (f (j - 1) - f j) = f M - f N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [sum_Ioc_succ_top hMN, ih]; simp

/-- Counting step: if every term is at most `B` and the terms at most `δ` are at most `δ`, then the
sum is at most `(B - δ) · #{terms > δ} + δ · #terms`. -/
lemma sum_le_count (s : Finset ℕ) (d : ℕ → ℝ) (B δ : ℝ) (hB : ∀ j ∈ s, d j ≤ B) :
    ∑ j ∈ s, d j ≤ (B - δ) * (s.filter (fun j => δ < d j)).card + δ * s.card := by
  rw [← sum_filter_add_sum_filter_not s (fun j => δ < d j)]
  have h1 : ∑ j ∈ s.filter (fun j => δ < d j), d j ≤ (s.filter (fun j => δ < d j)).card * B := by
    have := sum_le_card_nsmul (s.filter (fun j => δ < d j)) d B
      (fun j hj => hB j (mem_filter.1 hj).1)
    simpa using this
  have h2 : ∑ j ∈ s.filter (fun j => ¬ δ < d j), d j ≤ (s.filter (fun j => ¬ δ < d j)).card * δ := by
    have := sum_le_card_nsmul (s.filter (fun j => ¬ δ < d j)) d δ
      (fun j hj => not_lt.1 (mem_filter.1 hj).2)
    simpa using this
  have hc := card_filter_add_card_filter_not (s := s) (fun j => δ < d j)
  have hc' : ((s.filter (fun j => ¬ δ < d j)).card : ℝ) =
      s.card - (s.filter (fun j => δ < d j)).card := by
    rw [← hc]; push_cast; ring
  rw [hc'] at h2
  nlinarith [h1, h2]

/-- Lower bound for `log q` at every index from the rate (finitely many early terms absorbed in `C`). -/
lemma exists_lower {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto (fun j : ℕ => u j / j) atTop (𝓝 (-L)))
    {η : ℝ} (hη : 0 < η) (hL : 0 ≤ L) : ∃ C : ℝ, ∀ j : ℕ, (-L - η) * j - C ≤ u j := by
  have hev : ∀ᶠ j : ℕ in atTop, -L - η < u j / j := (hu.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  refine ⟨∑ i ∈ range J, |u i|, fun j => ?_⟩
  by_cases hj : J ≤ j
  · obtain ⟨h1, h2⟩ := hJ j hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast h2
    rw [lt_div_iff₀ hjpos] at h1
    have : 0 ≤ ∑ i ∈ range J, |u i| := sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  · push Not at hj
    have hmem : j ∈ range J := mem_range.2 hj
    have h1 : |u j| ≤ ∑ i ∈ range J, |u i| :=
      single_le_sum (f := fun i => |u i|) (fun i _ => abs_nonneg _) hmem
    have h2 : (-L - η) * (j : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    linarith [neg_abs_le (u j)]

/-- The telescoping density argument of the proof of Theorem 4(c), with threshold `δ ≥ 0`:
if `log q_j / j → -L` and eventually `log(q_{j-1}/q_j) ≤ B` with `δ < L` and `δ < B`, then on every
interval `(M, N]` of length at least `εN` the steps with `log(q_{j-1}/q_j) > δ` eventually make up
at least `(L - δ)/(B - δ) - η` of the interval. -/
theorem density_large_steps (q : ℕ → ℝ) {L B δ : ℝ} (hδ : 0 ≤ δ)
    (hLδ : δ < L) (hBδ : δ < B)
    (hrate : Tendsto (fun j : ℕ => log (q j) / j) atTop (𝓝 (-L)))
    (hstep : ∀ᶠ j : ℕ in atTop, log (q (j - 1)) - log (q j) ≤ B)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N → ε * N ≤ ((N : ℝ) - M) →
      ((L - δ) / (B - δ) - η) * ((N : ℝ) - M) ≤
        ((Ioc M N).filter (fun j => δ < log (q (j - 1)) - log (q j))).card := by
  set d : ℕ → ℝ := fun j => log (q (j - 1)) - log (q j) with hd
  have hBd : 0 < B - δ := by linarith
  -- choose η' for the rate
  set η' : ℝ := η * (B - δ) * ε / 4 with hη'
  have hη'pos : 0 < η' := by positivity
  obtain ⟨C1, hC1⟩ := exists_lower hrate hη'pos (by linarith)
  have hup : ∀ᶠ j : ℕ in atTop, log (q j) ≤ (-L + η') * j := by
    have hev : ∀ᶠ j : ℕ in atTop, log (q j) / j < -L + η' :=
      hrate.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev, eventually_gt_atTop 0] with j h1 h2
    have hjpos : (0 : ℝ) < j := by exact_mod_cast h2
    rw [div_lt_iff₀ hjpos] at h1; linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hstep
  set C0 : ℝ := ∑ i ∈ range (J + 1), |d i - B| with hC0
  have hC0nn : 0 ≤ C0 := sum_nonneg (fun i _ => abs_nonneg _)
  have hC1nn : 0 ≤ |C1| := abs_nonneg _
  -- large N
  have hbig : ∀ᶠ N : ℕ in atTop, C0 + |C1| ≤ η * (B - δ) * ε / 2 * N := by
    have : Tendsto (fun N : ℕ => η * (B - δ) * ε / 2 * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact this.eventually_ge_atTop _
  filter_upwards [hup, hbig] with N hN hNbig
  intro M hMN hlen
  set s := Ioc M N
  have hcard : (s.card : ℝ) = N - M := by
    simp only [s, Nat.card_Ioc]; push_cast [Nat.cast_sub hMN]; ring
  -- the shifted sum: each term ≤ B + |d j - B| for early j
  set e : ℕ → ℝ := fun j => if j ≤ J then |d j - B| else 0
  have hdle : ∀ j ∈ s, d j - e j ≤ B := by
    intro j _
    by_cases hj : j ≤ J
    · simp only [e, hj, ite_true]; linarith [le_abs_self (d j - B)]
    · simp only [e, hj, ite_false, sub_zero]
      exact hJ j (by omega)
  have hcount := sum_le_count s (fun j => d j - e j) B δ hdle
  have hfilter : (s.filter (fun j => δ < d j - e j)).card ≤ (s.filter (fun j => δ < d j)).card := by
    apply card_le_card; intro j hj
    simp only [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have : 0 ≤ e j := by simp only [e]; split_ifs <;> simp [abs_nonneg]
    linarith [hj.2]
  have he : ∑ j ∈ s, e j ≤ C0 := by
    calc ∑ j ∈ s, e j ≤ ∑ j ∈ range (J + 1), |d j - B| := by
          rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ J)]
          have h0 : ∑ j ∈ s.filter (fun j => ¬ j ≤ J), e j = 0 := by
            apply sum_eq_zero; intro j hj; simp only [e, (mem_filter.1 hj).2, ite_false]
          rw [h0, add_zero]
          calc ∑ j ∈ s.filter (fun j => j ≤ J), e j
              = ∑ j ∈ s.filter (fun j => j ≤ J), |d j - B| := by
                apply sum_congr rfl; intro j hj; simp only [e, (mem_filter.1 hj).2, ite_true]
            _ ≤ ∑ j ∈ range (J + 1), |d j - B| := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro j hj; simp only [mem_filter] at hj; exact mem_range.2 (by omega)
                · intro i _ _; exact abs_nonneg _
      _ = C0 := rfl
  have htel : ∑ j ∈ s, d j = log (q M) - log (q N) := sum_Ioc_telescope (fun j => log (q j)) hMN
  have hsplit : ∑ j ∈ s, (d j - e j) = ∑ j ∈ s, d j - ∑ j ∈ s, e j := sum_sub_distrib _ _
  have hlowM := hC1 M
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMle : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hF : (B - δ) * ((s.filter (fun j => δ < d j)).card : ℝ) ≥
      (L - δ) * (N - M) - η * (B - δ) * (N - M) := by
    have hf : ((s.filter (fun j => δ < d j - e j)).card : ℝ) ≤ (s.filter (fun j => δ < d j)).card := by
      exact_mod_cast hfilter
    have key : log (q M) - log (q N) - C0 ≤ (B - δ) * (s.filter (fun j => δ < d j)).card + δ * (N - M) := by
      have := hcount; rw [hsplit, htel, hcard] at this
      nlinarith [he, hf, hBd]
    have hη'N : 2 * η' * N ≤ η * (B - δ) / 2 * (N - M) := by
      rw [hη']; nlinarith [hlen, hε, hη, hBd]
    have hCs : C0 + |C1| ≤ η * (B - δ) / 2 * (N - M) := by
      have : η * (B - δ) * ε / 2 * N ≤ η * (B - δ) / 2 * (N - M) := by
        have hk : 0 ≤ η * (B - δ) / 2 := by positivity
        nlinarith [hlen]
      linarith
    nlinarith [le_abs_self C1, hN, hlowM]
  have hrhs : ((L - δ) / (B - δ) - η) * ((N : ℝ) - M) =
      ((L - δ) * (N - M) - η * (B - δ) * (N - M)) / (B - δ) := by
    field_simp
  rw [hrhs, div_le_iff₀ hBd]
  linarith [hF]


lemma log_sub_log_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < log a - log b ↔ b < a := by
  rw [sub_pos]; exact log_lt_log_iff hb ha

/-- Theorem 4(c), density of strict decreases: if `q_j^(1/j) → ρ = e^{-L} < 1` (Theorem 3) and
`q_j ≥ c q_{j-1}` eventually for some `c > ρ^(12/7)` (the liminf bound of Theorem 4(c)), then on intervals
`(M, N]` with `N - M ≥ εN` the proportion of `j` with `q_j < q_{j-1}` is eventually at least some
`κ > 7/12`. -/
theorem density_decreases (q : ℕ → ℝ) (hq : ∀ j, 0 < q j) {L : ℝ} (hL : 0 < L)
    (hrate : Tendsto (fun j : ℕ => log (q j) / j) atTop (𝓝 (-L)))
    {c : ℝ} (hc : exp (-(12 / 7) * L) < c) (hstep : ∀ᶠ j : ℕ in atTop, c * q (j - 1) ≤ q j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 7 / 12 < κ ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N → ε * N ≤ ((N : ℝ) - M) →
      κ * ((N : ℝ) - M) ≤ ((Ioc M N).filter (fun j => q j < q (j - 1))).card := by
  have hcpos : 0 < c := (exp_pos _).trans hc
  have hlogc : -(12 / 7) * L < log c := by rw [← log_exp (-(12 / 7) * L)]; exact log_lt_log (exp_pos _) hc
  set B := max (-log c) (L / 2) with hB
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hBlt : B < 12 / 7 * L := max_lt (by linarith) (by linarith)
  have hstep' : ∀ᶠ j : ℕ in atTop, log (q (j - 1)) - log (q j) ≤ B := by
    filter_upwards [hstep] with j hj
    have := log_le_log (by have := hq (j - 1); positivity) hj
    rw [log_mul hcpos.ne' (hq _).ne'] at this
    linarith [le_max_left (-log c) (L / 2)]
  have hratio : 7 / 12 < L / B := by rw [lt_div_iff₀ hBpos]; linarith
  set κ := (L / B + 7 / 12) / 2 with hκ
  refine ⟨κ, by rw [hκ]; linarith, ?_⟩
  have h := density_large_steps q (δ := 0) le_rfl hL hBpos hrate hstep' hε
    (η := L / B - κ) (by rw [hκ]; linarith)
  filter_upwards [h] with N hN M hMN hlen
  have e1 := hN M hMN hlen
  simp only [sub_zero] at e1
  have hfil : (Ioc M N).filter (fun j => 0 < log (q (j - 1)) - log (q j)) =
      (Ioc M N).filter (fun j => q j < q (j - 1)) :=
    filter_congr (fun j _ => log_sub_log_pos_iff (hq _) (hq _))
  rw [hfil] at e1
  have : L / B - (L / B - κ) = κ := by ring
  rw [this] at e1; exact e1

/-- Theorem 4(c), the factor `8/9`: if moreover `ρ = e^{-L} ≤ R(7,1)` (Theorem 4(b)), the proportion of
`j` with `q_j < (8/9) q_{j-1}` is eventually at least some `κ > 1/2`. -/
theorem density_eight_ninths (q : ℕ → ℝ) (hq : ∀ j, 0 < q j) {L : ℝ} (hL : 0 < L)
    (hrate : Tendsto (fun j : ℕ => log (q j) / j) atTop (𝓝 (-L)))
    (hρ : exp (-L) ≤ R 7 1)
    {c : ℝ} (hc : exp (-(12 / 7) * L) < c) (hstep : ∀ᶠ j : ℕ in atTop, c * q (j - 1) ≤ q j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 1 / 2 < κ ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N → ε * N ≤ ((N : ℝ) - M) →
      κ * ((N : ℝ) - M) ≤ ((Ioc M N).filter (fun j => q j < 8 / 9 * q (j - 1))).card := by
  set δ := log (9 / 8 : ℝ) with hδdef
  have hδ : 0 < δ := log_pos (by norm_num)
  -- from (b): L > (7/2) δ
  have hpi := pi_pos
  have hx : 0 < 256 / (24 * π ^ 3) := by positivity
  have hR : 0 < R 7 1 := by rw [R_seven_one]; positivity
  have hlogR : 14 * log (R 7 1) = log (256 / (24 * π ^ 3) * (3 / 7) ^ 3 * (4 / 7) ^ 4) := by
    rw [R_seven_one, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hx, log_rpow (by norm_num), log_rpow (by norm_num),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast; ring
  have hlt := log_lt_log (by positivity) R_seven_one_pow_lt
  rw [← hlogR, log_pow] at hlt
  have h89 : log ((8 : ℝ) / 9) = -δ := by
    rw [hδdef, show ((8 : ℝ) / 9) = (9 / 8)⁻¹ by norm_num, log_inv]
  rw [h89] at hlt
  have hLR : -L ≤ log (R 7 1) := by rw [← log_exp (-L)]; exact log_le_log (exp_pos _) hρ
  have hLδ : 7 / 2 * δ < L := by push_cast at hlt; linarith
  have hcpos : 0 < c := (exp_pos _).trans hc
  have hlogc : -(12 / 7) * L < log c := by rw [← log_exp (-(12 / 7) * L)]; exact log_lt_log (exp_pos _) hc
  set B := max (-log c) L with hB
  have hBδ : δ < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hBlt : B < 2 * L - δ := max_lt (by linarith) (by linarith)
  have hstep' : ∀ᶠ j : ℕ in atTop, log (q (j - 1)) - log (q j) ≤ B := by
    filter_upwards [hstep] with j hj
    have := log_le_log (by have := hq (j - 1); positivity) hj
    rw [log_mul hcpos.ne' (hq _).ne'] at this
    linarith [le_max_left (-log c) L]
  have hBd : 0 < B - δ := by linarith
  have hratio : 1 / 2 < (L - δ) / (B - δ) := by rw [lt_div_iff₀ hBd]; linarith
  set κ := ((L - δ) / (B - δ) + 1 / 2) / 2 with hκ
  refine ⟨κ, by rw [hκ]; linarith, ?_⟩
  have h := density_large_steps q hδ.le (by linarith) hBδ hrate hstep' hε
    (η := (L - δ) / (B - δ) - κ) (by rw [hκ]; linarith)
  filter_upwards [h] with N hN M hMN hlen
  have e1 := hN M hMN hlen
  have hfil : (Ioc M N).filter (fun j => δ < log (q (j - 1)) - log (q j)) =
      (Ioc M N).filter (fun j => q j < 8 / 9 * q (j - 1)) := by
    apply filter_congr; intro j _
    have h1 := hq j; have h2 := hq (j - 1)
    rw [← log_div h2.ne' h1.ne', hδdef, log_lt_log_iff (by norm_num) (div_pos h2 h1),
      lt_div_iff₀ h1]
    constructor <;> intro h <;> linarith
  rw [hfil] at e1
  have : (L - δ) / (B - δ) - ((L - δ) / (B - δ) - κ) = κ := by ring
  rw [this] at e1; exact e1


/-- Hölder interpolation, the reason `log M_k(d)` is convex in `d` (Section 8, before Lemma 8.2):
for a positive weight `w`, `∫ w^{-(θa+(1-θ)b)} ≤ (∫ w^{-a})^θ (∫ w^{-b})^{1-θ}`. -/
theorem moment_interp {α : Type*} [MeasurableSpace α] (μ : Measure α) {w : α → ℝ} (hw : Measurable w)
    (hpos : ∀ x, 0 < w x) (a b : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (w x ^ (-(θ * a + (1 - θ) * b))) ∂μ ≤
      (∫⁻ x, ENNReal.ofReal (w x ^ (-a)) ∂μ) ^ θ * (∫⁻ x, ENNReal.ofReal (w x ^ (-b)) ∂μ) ^ (1 - θ) := by
  have hfa : AEMeasurable (fun x => ENNReal.ofReal (w x ^ (-a))) μ :=
    (ENNReal.measurable_ofReal.comp (hw.pow_const _)).aemeasurable
  have hfb : AEMeasurable (fun x => ENNReal.ofReal (w x ^ (-b))) μ :=
    (ENNReal.measurable_ofReal.comp (hw.pow_const _)).aemeasurable
  have key := ENNReal.lintegral_mul_norm_pow_le hfa hfb hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  refine le_trans (le_of_eq ?_) key
  apply lintegral_congr; intro x
  have hx := hpos x
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← rpow_mul hx.le, ← rpow_mul hx.le, ← rpow_add hx]
  congr 2; ring

/-- The secant comparison used in the proof of Theorem 4(c): if `M_b ≤ M_a^θ M_c^{1-θ}` with
`θ = (c-b)/(c-a)` and `a < b < c`, then `M_c / M_b ≥ (M_b / M_a)^((c-b)/(b-a))`. With `a = β(k+1)`,
`b = k+1`, `c = k+2` this is the displayed inequality `M_k(k+2)/q_k ≥ (q_k/M_k(β(k+1)))^{1/((1-β)(k+1))}`. -/
theorem secant_of_interp {a b c Ma Mb Mc : ℝ} (hab : a < b) (hbc : b < c)
    (ha : 0 < Ma) (hb : 0 < Mb) (hc : 0 < Mc)
    (h : Mb ≤ Ma ^ ((c - b) / (c - a)) * Mc ^ (1 - (c - b) / (c - a))) :
    (Mb / Ma) ^ ((c - b) / (b - a)) ≤ Mc / Mb := by
  have hca : 0 < c - a := by linarith
  have hba : 0 < b - a := by linarith
  have hl := log_le_log hb h
  rw [log_mul (by positivity) (by positivity), log_rpow ha, log_rpow hc] at hl
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity),
    log_div hb.ne' ha.ne', log_div hc.ne' hb.ne']
  have e : 1 - (c - b) / (c - a) = (b - a) / (c - a) := by field_simp; ring
  rw [e] at hl
  have hl' : (c - a) * log Mb ≤ (c - b) * log Ma + (b - a) * log Mc := by
    have := mul_le_mul_of_nonneg_left hl hca.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hca.ne', mul_div_cancel₀ _ hca.ne'] at this
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hba]
  nlinarith [hl']

end GasullHurwitz.Adjacent
