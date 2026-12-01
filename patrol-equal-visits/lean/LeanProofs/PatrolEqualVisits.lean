import Mathlib

/-!
# Equal visits are best (patrol conjecture of Mellor, Glazebrook, Lin and Shone)

Formalises Theorem 1 of `patrol-equal-visits/paper/mellor.tex`
(Jandhyala, preprint v1, 29 Nov 2026).

**Setting.** One location, detection rate `lam > 0`, `m ≥ 1` visits per cycle with search times
`x j ≥ 0` (total `s > 0`) and gaps `y j` (total `Y > 0`), indices in `Fin m` (so `j + 1` wraps round
the cycle). `F j` is the expected remaining time for an attacker present when search `j` begins; it
is any solution of the paper's recursion (1), `F j = (1 - e j)/lam + e j (y j + F (j+1))` with
`e j = exp(-lam x j)`. A solution exists and is unique (`isRec_existsUnique`).

`ET` is the attacker's expected undetected time `E[T]`, defined exactly as in the paper's derivation
of (2): `1/c` times the integral over the cycle of the expected remaining time of an attacker
arriving at each moment, split into the `2m` pieces the paper names (arriving `r` before the end
of gap `j`:
`r + F (j+1)`; arriving `r` before the end of search `j`:
`(1 - e^{-lam r})/lam + e^{-lam r} (y j + F (j+1))`). The probabilistic model behind these two
conditional expectations and behind the recursion is taken as the definition (as in the paper),
not derived from a probability space.

**Theorem (`main`).**
`E[T] ≥ 1/lam + (1/c) [Y/lam + Y² / (2 m tanh(lam s / 2m))]`, with equality iff `x j = s/m` and
`y j = Y/m` for every `j`.

**Route (a simplification of the paper's, recorded as a deviation).** The paper writes `E[T]` as a
quadratic form `yᵀKy` with a Green's-function kernel, computes `1ᵀK⁻¹1` by interpolation (Lemma 3),
then applies Cauchy-Schwarz in the `K`-inner product and Jensen. Formalising, the same two
inequalities apply directly to the recursion: with `H j = y j + F (j+1) - 1/lam`,

* `c E[T] = c/lam + Y/lam + (1/2) Σ H_j² (1 - e_j²)`   (`c_mul_ET`), and
* `Y = Σ H_j (1 - e_j)`                                 (`Y_eq`),

so weighted Cauchy-Schwarz with weights `w_j = (1-e_j)/(1+e_j) = tanh(lam x_j / 2)` gives
`Σ H_j²(1-e_j²) ≥ Y² / Σ tanh(lam x_j/2)` (this is Lemma 3 plus Cauchy-Schwarz in one step: the
vector `(H_j (1+e_j))` is the paper's `K`-coordinates, diagonalised by the Markov structure the
paper's closing remark mentions), and Jensen for the strictly concave `tanh` on `[0, ∞)` gives
`Σ tanh(lam x_j/2) ≤ m tanh(lam s/2m)`. Zero search times need no separate case: their weight
is `0`.
The equality analysis is the paper's: Jensen forces equal `x`, then Cauchy-Schwarz forces equal `y`.
-/

open Real Finset

namespace PatrolEqualVisits

variable {m : ℕ} [NeZero m]

/-- Survival factor of search `j`: `e j = exp(-lam x j)`. -/
noncomputable def e (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ := exp (-(lam * x j))

/-- The paper's recursion (1), indices mod `m`. -/
def IsRec (lam : ℝ) (x y F : Fin m → ℝ) : Prop :=
  ∀ j, F j = (1 - e lam x j) / lam + e lam x j * (y j + F (j + 1))

/-- `E[T]`: `1/c` times the integral over the cycle (`c = s + Y`) of the expected remaining time,
split into the gap pieces and the search pieces. -/
noncomputable def ET (lam : ℝ) (x y F : Fin m → ℝ) : ℝ :=
  (1 / (∑ j, x j + ∑ j, y j)) * ∑ j, ((∫ r in (0 : ℝ)..y j, (r + F (j + 1))) +
    ∫ r in (0 : ℝ)..x j, ((1 - exp (-(lam * r))) / lam + exp (-(lam * r)) * (y j + F (j + 1))))

/-- The paper's lower bound `1/lam + (1/c)[Y/lam + Y²/(2 m tanh(lam s/2m))]`. -/
noncomputable def bound (m : ℕ) (lam c s Y : ℝ) : ℝ :=
  1 / lam + (1 / c) * (Y / lam + Y ^ 2 / (2 * m * tanh (lam * s / (2 * m))))

/-! ### Reindexing round the cycle -/

lemma sum_succ (f : Fin m → ℝ) : ∑ j, f (j + 1) = ∑ j, f j :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) (fun j => f (j + 1)) f (fun _ => rfl)

/-! ### The two integrals -/

lemma int_gap (y K : ℝ) : ∫ r in (0 : ℝ)..y, (r + K) = y ^ 2 / 2 + y * K := by
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
    intervalIntegrable_const]
  simp [integral_id]

lemma int_search {lam : ℝ} (hlam : lam ≠ 0) (x K : ℝ) :
    ∫ r in (0 : ℝ)..x, ((1 - exp (-(lam * r))) / lam + exp (-(lam * r)) * K) =
      x / lam + (1 - exp (-(lam * x))) * (K - 1 / lam) / lam := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) x, HasDerivAt
      (fun r => r / lam - exp (-(lam * r)) * (K - 1 / lam) / lam)
      ((1 - exp (-(lam * r))) / lam + exp (-(lam * r)) * K) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => -(lam * r)) (-lam) r := by
      convert (hasDerivAt_id r).const_mul (-lam) using 1
      · funext t; simp
      · simp
    have h2 := (h1.exp.mul_const (K - 1 / lam)).div_const lam
    have h3 := ((hasDerivAt_id r).div_const lam).sub h2
    convert h3 using 1
    · funext t; simp [Pi.sub_apply]
    · field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

/-! ### The recursion in the variables `H` -/

/-- `H j = y j + F (j+1) - 1/lam`, the remaining time just after search `j` ends, less `1/lam`. -/
noncomputable def H (lam : ℝ) (y F : Fin m → ℝ) (j : Fin m) : ℝ := y j + F (j + 1) - 1 / lam

lemma rec_H {lam : ℝ} (hlam : lam ≠ 0) {x y F : Fin m → ℝ} (hF : IsRec lam x y F) (j : Fin m) :
    F j - 1 / lam = e lam x j * H lam y F j := by
  rw [hF j, H]
  field_simp
  ring

/-- `Y = Σ H_j (1 - e_j)`. -/
lemma Y_eq {lam : ℝ} (hlam : lam ≠ 0) {x y F : Fin m → ℝ} (hF : IsRec lam x y F) :
    ∑ j, y j = ∑ j, H lam y F j * (1 - e lam x j) := by
  have h1 : ∑ j, e lam x j * H lam y F j = ∑ j, (F (j + 1) - 1 / lam) := by
    rw [sum_succ (fun j => F j - 1 / lam)]
    exact Finset.sum_congr rfl fun j _ => (rec_H hlam hF j).symm
  have h2 : ∑ j, H lam y F j * (1 - e lam x j) =
      ∑ j, H lam y F j - ∑ j, e lam x j * H lam y F j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [H]

/-- The paper's identity (2) in the variables `H`:
`c E[T] = c/lam + Y/lam + (1/2) Σ H_j² (1 - e_j²)`. -/
lemma c_mul_ET {lam : ℝ} (hlam : lam ≠ 0) {x y F : Fin m → ℝ} (hF : IsRec lam x y F)
    (hc : ∑ j, x j + ∑ j, y j ≠ 0) :
    (∑ j, x j + ∑ j, y j) * ET lam x y F =
      (∑ j, x j + ∑ j, y j) / lam + (∑ j, y j) / lam +
        (1 / 2) * ∑ j, H lam y F j ^ 2 * (1 - e lam x j ^ 2) := by
  have hY := Y_eq hlam hF
  -- the integrals
  have hint : ∑ j, ((∫ r in (0 : ℝ)..y j, (r + F (j + 1))) +
      ∫ r in (0 : ℝ)..x j, ((1 - exp (-(lam * r))) / lam + exp (-(lam * r)) * (y j + F (j + 1))))
      = ∑ j, (y j ^ 2 / 2 + y j * F (j + 1) + (x j / lam
          + H lam y F j * (1 - e lam x j) / lam)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [int_gap, int_search hlam, H, e]
    ring
  -- the gap terms
  have hG : ∀ j, F (j + 1) - 1 / lam = e lam x (j + 1) * H lam y F (j + 1) :=
    fun j => rec_H hlam hF (j + 1)
  have hsq : ∑ j, (F (j + 1) - 1 / lam) ^ 2 = ∑ j, e lam x j ^ 2 * H lam y F j ^ 2 := by
    rw [← sum_succ (fun j => e lam x j ^ 2 * H lam y F j ^ 2)]
    exact Finset.sum_congr rfl fun j _ => by rw [hG j]; ring
  have hgap : ∑ j, (y j ^ 2 / 2 + y j * F (j + 1)) = (∑ j, y j) / lam +
      (1 / 2) * ∑ j, H lam y F j ^ 2 * (1 - e lam x j ^ 2) := by
    have : ∀ j, y j ^ 2 / 2 + y j * F (j + 1) =
        y j / lam + (1 / 2) * (H lam y F j ^ 2 - (F (j + 1) - 1 / lam) ^ 2) := by
      intro j; simp only [H]; field_simp; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsq,
      ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ET, ← mul_assoc, mul_one_div_cancel hc, one_mul, hint, Finset.sum_add_distrib, hgap,
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hY]
  ring

/-! ### `tanh` -/

lemma tanh_half_eq (t : ℝ) : tanh (t / 2) = (1 - exp (-t)) / (1 + exp (-t)) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h1 : exp (-t) = exp (-(t / 2)) * exp (-(t / 2)) := by rw [← exp_add]; ring_nf
  have h2 : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (-(t / 2)) := exp_pos _
  have h4 : 0 < exp (t / 2) := exp_pos _
  rw [h1, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [h2]

lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt tanh (1 / cosh t ^ 2) t := by
  have hfun : tanh = fun t => sinh t / cosh t := funext tanh_eq_sinh_div_cosh
  rw [hfun]
  convert (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne' using 1
  rw [cosh_sq', ← cosh_sq']
  have := cosh_sq t
  field_simp
  nlinarith [cosh_sq t, sinh_sq t]

lemma tanh_strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) tanh := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
  · have hfun : tanh = fun t => sinh t / cosh t := funext tanh_eq_sinh_div_cosh
    rw [hfun]
    exact (continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne').continuousOn
  · have hd : deriv tanh = fun t => 1 / cosh t ^ 2 := funext fun t => (hasDerivAt_tanh t).deriv
    rw [hd, interior_Ici]
    intro a ha b hb hab
    have h := cosh_strictMonoOn (Set.mem_Ici.2 (le_of_lt ha)) (Set.mem_Ici.2 (le_of_lt hb)) hab
    have ha' := cosh_pos a
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_left₀ h ha'.le two_ne_zero

lemma tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tanh t := by
  have := tanh_half_eq (2 * t)
  rw [show 2 * t / 2 = t by ring] at this
  rw [this]
  apply div_nonneg
  · have : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  · positivity

lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < tanh t := by
  have := tanh_half_eq (2 * t)
  rw [show 2 * t / 2 = t by ring] at this
  rw [this]
  apply div_pos
  · have : exp (-(2 * t)) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  · positivity

/-- **Jensen** (`tanh` strictly concave on `[0,∞)`): `Σ tanh(lam x_j/2) ≤ m tanh(lam s/2m)`, with
equality iff all `x_j` are equal to `s/m`. -/
lemma jensen {lam : ℝ} (hlam : 0 < lam) {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j, tanh (lam * x j / 2) ≤ m * tanh (lam * (∑ j, x j) / (2 * m)) ∧
    (∑ j, tanh (lam * x j / 2) = m * tanh (lam * (∑ j, x j) / (2 * m)) ↔
      ∀ j, x j = (∑ j, x j) / m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  have hw : ∀ j ∈ (univ : Finset (Fin m)), (0 : ℝ) < 1 / m := fun _ _ => by positivity
  have hw1 : ∑ _j : Fin m, (1 : ℝ) / m = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hmem : ∀ j ∈ (univ : Finset (Fin m)), lam * x j / 2 ∈ Set.Ici (0 : ℝ) :=
    fun j _ => Set.mem_Ici.2 (by have := hx j; positivity)
  have hcen : ∑ j, (1 / (m : ℝ)) • (lam * x j / 2) = lam * (∑ j, x j) / (2 * m) := by
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  have hJ := tanh_strictConcaveOn.concaveOn.le_map_sum (fun j hj => (hw j hj).le) hw1 hmem
  have hE := tanh_strictConcaveOn.map_sum_eq_iff hw hw1 hmem
  rw [hcen] at hJ hE
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ hE
  constructor
  · have := mul_le_mul_of_nonneg_left hJ hm.le
    rwa [← mul_assoc, mul_one_div_cancel hm.ne', one_mul] at this
  · constructor
    · intro h
      have h' : tanh (lam * (∑ j, x j) / (2 * m)) = 1 / m * ∑ j, tanh (lam * x j / 2) := by
        rw [h]; field_simp
      intro j
      have h2 := (hE.1 h') j (Finset.mem_univ _)
      calc x j = (lam * x j / 2) * (2 / lam) := by field_simp
        _ = (lam * (∑ j, x j) / (2 * m)) * (2 / lam) := by rw [h2]
        _ = (∑ j, x j) / m := by field_simp
    · intro h
      have : ∀ j, tanh (lam * x j / 2) = tanh (lam * (∑ j, x j) / (2 * m)) := by
        intro j; rw [h j]; congr 1; field_simp
      rw [Finset.sum_congr rfl fun j _ => this j]; simp

/-! ### Weighted Cauchy-Schwarz (Lagrange's identity) -/

omit [NeZero m] in
lemma lagrange (w a : Fin m → ℝ) :
    (∑ j, w j) * (∑ j, w j * a j ^ 2) - (∑ j, w j * a j) ^ 2 =
      (1 / 2) * ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2 := by
  have e1 : ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2 =
      ∑ i, ∑ j, (w i * a i ^ 2) * w j + ∑ i, ∑ j, w i * (w j * a j ^ 2) -
        2 * ∑ i, ∑ j, (w i * a i) * (w j * a j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

/-! ### The theorem -/

/-- **Theorem 1 (Jandhyala; Conjecture 4.3 of Mellor-Glazebrook-Lin-Shone, single-location form).**
For detection rate `lam > 0`, search times `x j ≥ 0` with total `s > 0`, gaps with total `Y > 0`,
cycle length `c = s + Y`, and `F` the solution of the recursion (1):
`E[T] ≥ 1/lam + (1/c)[Y/lam + Y²/(2 m tanh(lam s/2m))]`, with equality iff
`x j = s/m` and `y j = Y/m` for every `j`. -/
theorem main {lam : ℝ} (hlam : 0 < lam) {x y F : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : 0 < ∑ j, x j) (hY : 0 < ∑ j, y j) (hF : IsRec lam x y F) :
    bound m lam (∑ j, x j + ∑ j, y j) (∑ j, x j) (∑ j, y j) ≤ ET lam x y F ∧
    (ET lam x y F = bound m lam (∑ j, x j + ∑ j, y j) (∑ j, x j) (∑ j, y j) ↔
      (∀ j, x j = (∑ j, x j) / m) ∧ ∀ j, y j = (∑ j, y j) / m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcET := c_mul_ET hlam.ne' hF (by linarith)
  have hYH := Y_eq hlam.ne' hF
  have hrec := rec_H hlam.ne' hF
  have hyH : ∀ j, y j = H lam y F j - (F (j + 1) - 1 / lam) := fun j => by simp only [H]; ring
  generalize hs_def : ∑ j, x j = s at *
  generalize hY_def : ∑ j, y j = Y at *
  generalize hET_def : ET lam x y F = ET0 at *
  generalize hee : e lam x = ee at *
  generalize hHH : H lam y F = HH at *
  have he_pos : ∀ j, 0 < ee j := fun j => by rw [← hee]; exact exp_pos _
  have hc : 0 < s + Y := by linarith
  -- weights `w j = tanh(lam x_j/2)` and coordinates `a j = H_j (1 + e_j)`
  set w : Fin m → ℝ := fun j => (1 - ee j) / (1 + ee j) with hw_def
  set a : Fin m → ℝ := fun j => HH j * (1 + ee j) with ha_def
  have hw_tanh : ∀ j, w j = tanh (lam * x j / 2) := by
    intro j; rw [tanh_half_eq]; change (1 - ee j) / (1 + ee j) = _; rw [← hee]; rfl
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    rw [hw_tanh]; exact tanh_nonneg_of_nonneg (by have := hx j; positivity)
  have hwa : ∀ j, w j * a j = HH j * (1 - ee j) := by
    intro j; have := he_pos j; simp only [hw_def, ha_def]; field_simp
  have hwa2 : ∀ j, w j * a j ^ 2 = HH j ^ 2 * (1 - ee j ^ 2) := by
    intro j; have := he_pos j; simp only [hw_def, ha_def]; field_simp; ring
  have hYa : Y = ∑ j, w j * a j := by
    rw [hYH]; exact Finset.sum_congr rfl fun j _ => (hwa j).symm
  generalize hS : ∑ j, HH j ^ 2 * (1 - ee j ^ 2) = S at *
  have hSa : S = ∑ j, w j * a j ^ 2 := by
    rw [← hS]; exact Finset.sum_congr rfl fun j _ => (hwa2 j).symm
  -- Jensen
  obtain ⟨hJ, hJeq⟩ := jensen hlam hx
  rw [hs_def] at hJ hJeq
  have hWt_tanh : ∑ j, w j = ∑ j, tanh (lam * x j / 2) := Finset.sum_congr rfl fun j _ => hw_tanh j
  generalize hT : (m : ℝ) * tanh (lam * s / (2 * m)) = T at hJ hJeq
  have hT_pos : 0 < T := by rw [← hT]; exact mul_pos hm (tanh_pos_of_pos (by positivity))
  have hWt_pos : 0 < ∑ j, w j := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
      by_contra h; push Not at h
      have : ∑ j, x j ≤ 0 := Finset.sum_nonpos fun j _ => h j
      linarith
    rw [hWt_tanh]
    exact Finset.sum_pos' (fun j _ => tanh_nonneg_of_nonneg (by have := hx j; positivity))
      ⟨j, Finset.mem_univ _, tanh_pos_of_pos (by positivity)⟩
  have hWT : ∑ j, w j ≤ T := by rw [hWt_tanh]; exact hJ
  generalize hWt : ∑ j, w j = Wt at *
  -- Cauchy-Schwarz via Lagrange
  have hL := lagrange w a
  rw [← hSa, hWt, ← hYa] at hL
  have hdev : 0 ≤ (1 / 2) * ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (sq_nonneg _))
  have hCS : Y ^ 2 ≤ Wt * S := by linarith
  -- the identity for E[T]
  have hET : ET0 = 1 / lam + (1 / (s + Y)) * (Y / lam + S / 2) := by
    apply mul_left_cancel₀ hc.ne'
    rw [hcET]; field_simp; ring
  have hbound : bound m lam (s + Y) s Y =
      1 / lam + (1 / (s + Y)) * (Y / lam + Y ^ 2 / (2 * T)) := by
    rw [← hT]; simp only [bound]; ring_nf
  have hY2 : 0 < Y ^ 2 := by positivity
  have step1 : Y ^ 2 / (2 * T) ≤ Y ^ 2 / (2 * Wt) :=
    div_le_div_of_nonneg_left hY2.le (by positivity) (by linarith)
  have step2 : Y ^ 2 / (2 * Wt) ≤ S / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcinv : 0 < 1 / (s + Y) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hET, hbound]
    have := mul_le_mul_of_nonneg_left (add_le_add_right (step1.trans step2) (Y / lam)) hcinv.le
    linarith
  constructor
  · -- equality forces both inequalities to be tight
    intro heq
    rw [hET, hbound] at heq
    have h1 : Y ^ 2 / (2 * T) = S / 2 := by
      have h0 : (1 / (s + Y)) * (Y / lam + S / 2) =
          (1 / (s + Y)) * (Y / lam + Y ^ 2 / (2 * T)) := by
        linarith
      have := mul_left_cancel₀ hcinv.ne' h0
      linarith
    have hT_eq : Wt = T := by
      by_contra hne
      have hlt : Wt < T := lt_of_le_of_ne hWT hne
      have : Y ^ 2 / (2 * T) < Y ^ 2 / (2 * Wt) :=
        div_lt_div_of_pos_left hY2 (by positivity) (by linarith)
      linarith
    have hxeq : ∀ j, x j = s / m := hJeq.1 (by rw [← hWt_tanh]; exact hT_eq)
    have hS_eq : Wt * S = Y ^ 2 := by
      rw [hT_eq]; field_simp at h1; linarith
    have hxpos : ∀ j, 0 < x j := fun j => by rw [hxeq j]; positivity
    have hwpos : ∀ j, 0 < w j := fun j => by
      rw [hw_tanh]; exact tanh_pos_of_pos (by have := hxpos j; positivity)
    have hzero : ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2 = 0 := by linarith
    have hnn : ∀ i ∈ (univ : Finset (Fin m)), 0 ≤ ∑ j, w i * w j * (a i - a j) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (sq_nonneg _)
    have haeq : ∀ i j, a i = a j := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero i (Finset.mem_univ _)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (sq_nonneg _)).1 hi j (Finset.mem_univ _)
      have hpos : 0 < w i * w j := mul_pos (hwpos i) (hwpos j)
      have hsq : (a i - a j) ^ 2 = 0 := by
        rcases mul_eq_zero.1 hij with h | h
        · exact absurd h hpos.ne'
        · exact h
      have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hsq
      linarith
    have heeq : ∀ j, ee j = ee 0 := fun j => by rw [← hee]; simp only [e, hxeq j, hxeq 0]
    have hHeq : ∀ j, HH j = HH 0 := by
      intro j
      have h := haeq j 0
      simp only [ha_def, heeq j] at h
      have : 0 < 1 + ee 0 := by linarith [he_pos 0]
      exact mul_right_cancel₀ this.ne' h
    have hyj : ∀ j, y j = HH 0 * (1 - ee 0) := by
      intro j
      rw [hyH j, hrec (j + 1), hHeq j, hHeq (j + 1), heeq (j + 1)]
      ring
    refine ⟨hxeq, fun j => ?_⟩
    have hsum : Y = m * (HH 0 * (1 - ee 0)) := by
      rw [← hY_def, Finset.sum_congr rfl fun j _ => hyj j]; simp
    rw [hyj j, hsum]; field_simp
  · -- the equal pattern attains the bound
    rintro ⟨hxeq, hyeq⟩
    rw [hET, hbound]
    have hT_eq : Wt = T := by rw [hWt_tanh]; exact hJeq.2 hxeq
    set e0 := exp (-(lam * (s / m))) with he0
    have heeq : ∀ j, ee j = e0 := fun j => by rw [← hee]; simp only [e, hxeq j, he0]
    have he0lt : e0 < 1 := exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hlam (by positivity)))
    have he0pos : 0 < e0 := exp_pos _
    -- uniqueness for the constant recursion: `F - 1/lam` is the constant `g`
    set g := e0 * (Y / m) / (1 - e0) with hg
    set D : Fin m → ℝ := fun j => F j - 1 / lam - g with hD
    have hDrec : ∀ j, D j = e0 * D (j + 1) := by
      intro j
      have h1 := hrec j
      have h2 := hyH j
      rw [hyeq j] at h2
      rw [heeq j] at h1
      have hg' : g * (1 - e0) = e0 * (Y / m) := by
        have : (1 - e0) ≠ 0 := by linarith
        rw [hg]; field_simp
      simp only [hD]
      linear_combination h1 - e0 * h2 - hg'
    have hD0 : ∀ j, D j = 0 := by
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ (fun j => |D j|) univ_nonempty
      have hmax : |D k| ≤ 0 := by
        have h1 : |D k| = e0 * |D (k + 1)| := by
          rw [hDrec k, abs_mul, abs_of_pos he0pos]
        have h2 := hk (k + 1) (Finset.mem_univ _)
        nlinarith [abs_nonneg (D (k + 1))]
      intro j
      exact abs_nonpos_iff.1 ((hk j (Finset.mem_univ _)).trans hmax)
    have hHc : ∀ j, HH j = Y / m + g := by
      intro j
      have h1 := hD0 (j + 1)
      have h2 := hyH j
      rw [hyeq j] at h2
      simp only [hD] at h1
      linarith
    have hdev0 : ∑ i, ∑ j, w i * w j * (a i - a j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp [ha_def, hHc i, hHc j, heeq i, heeq j]
    have hS_eq : Wt * S = Y ^ 2 := by linarith
    have : S / 2 = Y ^ 2 / (2 * T) := by
      rw [← hT_eq]; field_simp; linarith
    rw [this]

open Fin.NatCast in
/-- The recursion (1) has a solution (and it is unique), so `main` is not vacuous. The linear map
`D ↦ (D j - e_j D (j+1))_j` is injective (the maximum of `|D|` propagates round the cycle and some
`e_j < 1`), hence surjective. -/
theorem isRec_existsUnique {lam : ℝ} (hlam : 0 < lam) {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hs : 0 < ∑ j, x j) (y : Fin m → ℝ) : ∃! F, IsRec lam x y F := by
  set ee := e lam x with hee
  have he_le : ∀ j, ee j ≤ 1 := fun j => exp_le_one_iff.2 (by have := hx j; nlinarith)
  have he_pos : ∀ j, 0 < ee j := fun j => exp_pos _
  obtain ⟨k0, hk0⟩ : ∃ j, 0 < x j := by
    by_contra h; push Not at h
    have : ∑ j, x j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith
  have he_lt : ee k0 < 1 := exp_lt_one_iff.2 (by nlinarith)
  let Φ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun D j => D j - ee j * D (j + 1)
      map_add' := by intro D D'; ext j; simp; ring
      map_smul' := by intro r D; ext j; simp; ring }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro D hD
    have hrec : ∀ j, D j = ee j * D (j + 1) := fun j => by
      have := congrFun hD j; simp [Φ] at this; linarith
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ (fun j => |D j|) univ_nonempty
    -- the maximum propagates forward
    have hprop : ∀ j, |D j| = |D k| → |D (j + 1)| = |D k| := by
      intro j hj
      have h1 : |D j| = ee j * |D (j + 1)| := by rw [hrec j, abs_mul, abs_of_pos (he_pos j)]
      have h2 := hk (j + 1) (Finset.mem_univ _)
      have h3 : ee j * |D (j + 1)| ≤ |D (j + 1)| :=
        mul_le_of_le_one_left (abs_nonneg _) (he_le j)
      linarith
    have hall : ∀ n : ℕ, |D (k + (n : Fin m))| = |D k| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hprop _ ih
    have hall' : ∀ j, |D j| = |D k| := by
      intro j
      have := hall ((j - k : Fin m) : ℕ)
      rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
    have hzero : |D k| = 0 := by
      have h1 : |D k0| = ee k0 * |D (k0 + 1)| := by rw [hrec k0, abs_mul, abs_of_pos (he_pos k0)]
      rw [hall' k0, hall' (k0 + 1)] at h1
      have : (1 - ee k0) * |D k| = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    funext j
    exact abs_eq_zero.1 ((hall' j).trans hzero)
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨G, hG⟩ := hsurj (fun j => ee j * y j)
  have hGj : ∀ j, G j - ee j * G (j + 1) = ee j * y j := fun j => congrFun hG j
  refine ⟨fun j => G j + 1 / lam, ?_, ?_⟩
  · intro j
    simp only
    rw [← hee]
    have := hGj j
    rw [show (1 - ee j) / lam + ee j * (y j + (G (j + 1) + 1 / lam)) =
      1 / lam + ee j * y j + ee j * G (j + 1) by ring]
    linarith
  · intro F hF
    have h1 : Φ (fun j => F j - 1 / lam) = fun j => ee j * y j := by
      funext j
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hF j, ← hee]
      ring
    have := hinj (h1.trans hG.symm)
    funext j
    have := congrFun this j
    rw [← this]; ring

/-- **Single-location form of the corollary (Conjecture 4.3).** Replacing a pattern by equal
searches and equal gaps with the same totals weakly lowers `E[T]`, strictly unless the pattern was
already equal. (The paper's corollary adds the bookkeeping that averaging every location's visits on
a Hamiltonian cycle gives each location equal gaps `(c - s_i)/m`; that arithmetic is not
formalised here.) -/
theorem equal_pattern_best {lam : ℝ} (hlam : 0 < lam) {x y F x' y' F' : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hs : 0 < ∑ j, x j) (hY : 0 < ∑ j, y j) (hF : IsRec lam x y F)
    (hx' : ∀ j, x' j = (∑ j, x j) / m) (hy' : ∀ j, y' j = (∑ j, y j) / m)
    (hF' : IsRec lam x' y' F') :
    ET lam x' y' F' ≤ ET lam x y F ∧
      (ET lam x' y' F' = ET lam x y F →
        (∀ j, x j = (∑ j, x j) / m) ∧ ∀ j, y j = (∑ j, y j) / m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hsx : ∑ j, x' j = ∑ j, x j := by
    simp only [hx', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hsy : ∑ j, y' j = ∑ j, y j := by
    simp only [hy', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hx'nn : ∀ j, 0 ≤ x' j := fun j => by rw [hx' j]; positivity
  obtain ⟨h1, h1eq⟩ := main hlam hx hs hY hF
  obtain ⟨-, h2eq⟩ := main hlam hx'nn (hsx ▸ hs) (hsy ▸ hY) hF'
  rw [hsx, hsy] at h2eq
  have hE' := h2eq.2 ⟨hx', hy'⟩
  refine ⟨hE' ▸ h1, fun h => h1eq.1 (h.symm.trans hE')⟩

end PatrolEqualVisits

#print axioms PatrolEqualVisits.main
#print axioms PatrolEqualVisits.isRec_existsUnique
#print axioms PatrolEqualVisits.c_mul_ET
#print axioms PatrolEqualVisits.jensen
#print axioms PatrolEqualVisits.equal_pattern_best
