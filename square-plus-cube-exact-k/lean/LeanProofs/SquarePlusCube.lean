import Mathlib

/-!
# Integers that are a square plus a cube in exactly `k` ways

Formalisation of V. Jandhyala, *Integers that are a square plus a cube in exactly k ways*
(preprint v1, 23 December 2026; folder `square-plus-cube-exact-k`).

`r N` counts `N = x² + y³` with `x, y ≥ 1`. The curve is `E : Y² = X³ + 2` with Mathlib's group
law, `P = (-1, 1)`, `D n` the square root of the denominator of `X(nP)`, and
`𝒜 = A = {m ≥ 1 : X(mP) < 0}`.

Proved outright: Lemma 1 (`rep_point`, `ofRep`, and the bijection inside `count_formula`); that
denominators of `X` and `Y` are `d²` and `d³` (`den_of_weierstrass`); no rational point has `Y = 0`
(`no_two_torsion`); the ternary-digit step of Theorem 3 (`pattern`, `divisors_count`); the case
`k = 0` of Theorem 1 (`main_zero`, the counting argument, unconditional); and every step from the
cited inputs to the theorems.

Cited inputs, each a `Prop` taken as a hypothesis:
* `MordellWeil` — Lemma 2, `E(ℚ) = ℤP` (certified computation; Cremona 1728a1);
* `StrongDiv` — Lemma 3, `gcd(D_m, D_n) = D_gcd(m,n)` (formal groups, AEC VII.2.2);
* `Growth` — Lemma 4, `D_g < D_m` for `m ∈ 𝒜`, `g ∣ m`, `g < m` (Silverman's bounds, certified);
* `MiddleThird` — Lemma 5 through the elliptic logarithm (paper's lemma; not in Mathlib);
* `Vinogradov` — equidistribution of `{pθ}`, `p` prime (Vinogradov; Vaughan 1977);
* `Siegel` — finiteness of integral points on `Y² = X³ + k`, `k ≠ 0` (AEC IX.3.2.1).

Main results: `count_formula` and `formula` (Theorem 2), `arc` (Theorem 3), `main` (Theorem 1).

Deviation from the paper: Theorem 3 does not read off ternary digits. It takes `{pθ}` near
`u₀ = 1/(2·3^c)` (ternary `0.0…0111…`, `c` zeros, `c` the number of `i < k` with `3^i ∈ 𝒜`), and
`pattern` shows directly that `{3^i u}` lies in the middle third exactly for `c ≤ i < k`. This is
the paper's digit string with the `k - c` ones placed last.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace SquarePlusCube

def E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 2⟩

instance : E.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]⟩

lemma E_eq {x y : ℚ} : E.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 2 := by
  rw [Affine.equation_iff]; simp only [E]; constructor <;> intro h <;> linarith

lemma E_ns {x y : ℚ} (h : y ^ 2 = x ^ 3 + 2) : E.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular).1 (E_eq.2 h)

/-- The generator `P = (-1, 1)`. -/
noncomputable def P : E.toAffine.Point := .some (-1) 1 (E_ns (by norm_num))

/-- The denominator of the `X`-coordinate, `0` at the identity. -/
def xden : E.toAffine.Point → ℕ
  | .zero => 0
  | .some x _ _ => x.den

/-- `D n`, with `X(nP) = A_n / D_n²` in lowest terms (`D 0 = 0`). -/
noncomputable def D (n : ℕ) : ℕ := Nat.sqrt (xden (n • P))

/-- `X(Q) < 0`. -/
def XNeg : E.toAffine.Point → Prop
  | .zero => False
  | .some x _ _ => x < 0

/-- The set `𝒜 = {m ≥ 1 : X(mP) < 0}`. -/
def A : Set ℕ := {m | 1 ≤ m ∧ XNeg (m • P)}

/-- Representations `N = x² + y³` with `x, y ≥ 1`. -/
def reps (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter fun xy =>
    1 ≤ xy.1 ∧ 1 ≤ xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 3 = N

/-- `r(N)`, the number of representations `N = x² + y³` in positive integers (OEIS A078359). -/
def r (N : ℕ) : ℕ := (reps N).card

lemma mem_reps {N x y : ℕ} : (x, y) ∈ reps N ↔ 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 + y ^ 3 = N := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hx, hy, h⟩
    refine ⟨⟨?_, ?_⟩, hx, hy, h⟩
    · have : x ≤ x ^ 2 := by nlinarith
      omega
    · have : y ≤ y ^ 3 := by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 3 := Nat.pow_le_pow_right hy (by norm_num)
      omega

/-! ### Arithmetic of points with integral coefficients -/

/-- On `y² = x³ + A x + B` with integer `A`, `B`: `den x = d²` and `den y = d³`. -/
lemma den_of_weierstrass {A B : ℤ} {x y : ℚ} (h : y ^ 2 = x ^ 3 + A * x + B) :
    ∃ d : ℕ, x.den = d ^ 2 ∧ y.den = d ^ 3 := by
  set a := x.num; set b : ℤ := (x.den : ℤ); set c := y.num; set e : ℤ := (y.den : ℤ)
  have hb : 0 < b := by simp [b, x.den_pos]
  have he : 0 < e := by simp [e, y.den_pos]
  have hx : x = a / b := (Rat.num_div_den x).symm
  have hy : y = c / e := (Rat.num_div_den y).symm
  have hab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast x.reduced
  have hce : IsCoprime c e := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast y.reduced
  have key : c ^ 2 * b ^ 3 = e ^ 2 * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
    rw [hx, hy] at h
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp at h
    exact_mod_cast (by linear_combination h :
      (c : ℚ) ^ 2 * b ^ 3 = e ^ 2 * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3))
  have h1 : e ^ 2 ∣ b ^ 3 := by
    have : e ^ 2 ∣ c ^ 2 * b ^ 3 := ⟨_, key⟩
    exact (hce.pow.symm).dvd_of_dvd_mul_left this
  have h2 : b ^ 3 ∣ e ^ 2 := by
    have hS : IsCoprime (b ^ 3) (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
      have : a ^ 3 + A * a * b ^ 2 + B * b ^ 3 = a ^ 3 + b * (A * a * b + B * b ^ 2) := by ring
      rw [this]
      exact (IsCoprime.add_mul_left_right hab.symm.pow_right _).pow_left
    have : b ^ 3 ∣ e ^ 2 * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := ⟨c ^ 2, by rw [← key]; ring⟩
    exact hS.dvd_of_dvd_mul_right this
  have heq : e ^ 2 = b ^ 3 := Int.dvd_antisymm (by positivity) (by positivity) h1 h2
  have heqN : y.den ^ 2 = x.den ^ 3 := by simp only [e, b] at heq; exact_mod_cast heq
  have hbe : x.den ∣ y.den := by
    rw [← Nat.pow_dvd_pow_iff (n := 2) (by norm_num), heqN]
    exact ⟨x.den, by ring⟩
  obtain ⟨k, hk⟩ := hbe
  have hxk : x.den = k ^ 2 := by
    rw [hk] at heqN
    have hpos : 0 < x.den ^ 2 := by positivity
    have : x.den ^ 2 * k ^ 2 = x.den ^ 2 * x.den := by rw [← mul_pow, heqN]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
  refine ⟨k, hxk, ?_⟩
  rw [hk, hxk]; ring

lemma xden_neg (Q : E.toAffine.Point) : xden (-Q) = xden Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; rfl

lemma xneg_neg (Q : E.toAffine.Point) : XNeg (-Q) ↔ XNeg Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; rfl

lemma xden_sq (Q : E.toAffine.Point) : xden Q = Nat.sqrt (xden Q) ^ 2 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have he := E_eq.1 h.1
    obtain ⟨d, hd, -⟩ := den_of_weierstrass (A := 0) (B := 2) (x := x) (y := y)
      (by push_cast; linarith)
    show x.den = Nat.sqrt x.den ^ 2
    rw [hd, Nat.sqrt_eq']

lemma D_sq (n : ℕ) : D n ^ 2 = xden (n • P) := (xden_sq _).symm

lemma xden_natAbs (m : ℤ) : xden (m.natAbs • P) = xden (m • P) := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_rhs => rw [hm]
    rw [natCast_zsmul]
  · conv_rhs => rw [hm]
    rw [neg_zsmul, natCast_zsmul, xden_neg]

lemma xneg_natAbs (m : ℤ) : XNeg (m.natAbs • P) ↔ XNeg (m • P) := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_rhs => rw [hm]
    rw [natCast_zsmul]
  · conv_rhs => rw [hm]
    rw [neg_zsmul, natCast_zsmul, xneg_neg]

lemma den_dvd_of_mul_eq {q : ℚ} {n : ℕ} {k : ℤ} (hn : n ≠ 0) (h : q * n = k) : q.den ∣ n := by
  have hq : q = Rat.divInt k n := by
    rw [Rat.divInt_eq_div, ← h]; push_cast; field_simp
  have := Rat.den_dvd k n
  rw [← hq] at this
  exact_mod_cast this

lemma mul_eq_of_den_dvd {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, q * n = k := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨q.num * c, ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- `2` is not the cube of a rational number, so no rational point of `E` has `Y = 0`. -/
lemma no_two_torsion {x : ℚ} (h : x ^ 3 + 2 = 0) : False := by
  have hd : x.den = 1 := by
    set n := x.num; set d : ℤ := (x.den : ℤ)
    have hd : 0 < d := by simp [d, x.den_pos]
    have hq : x = n / d := (Rat.num_div_den x).symm
    have hnd : IsCoprime n d := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast x.reduced
    have key : n ^ 3 = d * (-2 * d ^ 2) := by
      rw [hq] at h
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp at h
      exact_mod_cast (by linear_combination h : (n : ℚ) ^ 3 = d * (-2 * d ^ 2))
    have hu : IsUnit d := hnd.symm.pow_right.isUnit_of_dvd' (dvd_refl d) ⟨_, key⟩
    have : d = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h
      · exact h
      · omega
    simp only [d] at this; exact_mod_cast this
  have hx : ((x.num : ℚ)) = x := (Rat.den_eq_one_iff x).1 hd
  rw [← hx] at h
  have h' : x.num ^ 3 = -2 := by exact_mod_cast (by linarith : (x.num : ℚ) ^ 3 = -2)
  have h1 : -2 < x.num := by nlinarith [sq_nonneg x.num, sq_nonneg (x.num + 1)]
  have h2 : x.num < 0 := by nlinarith [sq_nonneg x.num]
  have : x.num = -1 := by omega
  rw [this] at h'; norm_num at h'

/-- A rational number whose square is an integer is an integer. -/
lemma den_eq_one_of_sq {q : ℚ} {N : ℤ} (h : q ^ 2 = N) : q.den = 1 := by
  have h1 : (q ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast N
  rw [Rat.den_pow] at h1
  simpa [Nat.pow_eq_one] using h1

/-! ### Lemma 1: representations are points -/

lemma rep_point {d x y : ℕ} (hd : 1 ≤ d) (h : x ^ 2 + y ^ 3 = 2 * d ^ 6) :
    ((x : ℚ) / d ^ 3) ^ 2 = (-(y : ℚ) / d ^ 2) ^ 3 + 2 := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h' : (x : ℚ) ^ 2 + (y : ℚ) ^ 3 = 2 * (d : ℚ) ^ 6 := by exact_mod_cast h
  field_simp
  linear_combination h'

open scoped Classical in
/-- The point `(X, Y) = (-y/d², x/d³)` of a representation `2d⁶ = x² + y³`. -/
noncomputable def ofRep (d x y : ℕ) : E.toAffine.Point :=
  if h : ((x : ℚ) / d ^ 3) ^ 2 = (-(y : ℚ) / d ^ 2) ^ 3 + 2 then .some _ _ (E_ns h) else 0

lemma ofRep_eq {d x y : ℕ} (h : ((x : ℚ) / d ^ 3) ^ 2 = (-(y : ℚ) / d ^ 2) ^ 3 + 2) :
    ofRep d x y = .some _ _ (E_ns h) := by
  rw [ofRep, dite_eq_left_of_eq_true (eq_true h)]

/-- **Lemma 2 of the paper** (`lem:group`): `E(ℚ) = ℤ P`, i.e. every rational point is `m P` for a
unique `m ∈ ℤ` (trivial torsion, rank `1`, `P` a generator). A computational fact, certified by the
paper's `verify/certificate.gp` (2-descent, and the search below Silverman's bound, Math. Comp. 55
(1990), Thm 1.1); `E` is Cremona's curve 1728a1, and the statement is also in Khawaja–Jarvis,
Algebra Number Theory 19 (2025). -/
def MordellWeil : Prop := ∀ Q : E.toAffine.Point, ∃! m : ℤ, Q = m • P

noncomputable def decomp (hMW : MordellWeil) (Q : E.toAffine.Point) : ℤ :=
  Classical.choose (hMW Q).exists

lemma decomp_spec (hMW : MordellWeil) (Q : E.toAffine.Point) : Q = decomp hMW Q • P :=
  Classical.choose_spec (hMW Q).exists

lemma decomp_eq (hMW : MordellWeil) {Q : E.toAffine.Point} {m : ℤ} (h : Q = m • P) :
    decomp hMW Q = m :=
  (hMW Q).unique (decomp_spec hMW Q) h

lemma nsmul_ne_zero (hMW : MordellWeil) {n : ℕ} (hn : 1 ≤ n) : n • P ≠ 0 := by
  intro h
  have h1 : (0 : E.toAffine.Point) = ((n : ℤ)) • P := by rw [natCast_zsmul, h]
  have h2 : (0 : E.toAffine.Point) = (0 : ℤ) • P := by rw [zero_zsmul]
  have := (hMW 0).unique h1 h2
  omega

lemma D_pos (hMW : MordellWeil) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ D n := by
  have hsq := D_sq n
  have : 1 ≤ xden (n • P) := by
    rcases h : n • P with _ | ⟨x, y, hxy⟩
    · exact absurd h (nsmul_ne_zero hMW hn)
    · exact x.den_pos
  rw [← hsq] at this
  rcases Nat.eq_zero_or_pos (D n) with h0 | h0
  · rw [h0] at this; norm_num at this
  · exact h0

/-- **Theorem 2** (`thm:formula`, first formula): `r(2d⁶) = #{m ∈ 𝒜 : D_m ∣ d}`. -/
theorem count_formula (hMW : MordellWeil) {d : ℕ} (hd : 1 ≤ d) :
    r (2 * d ^ 6) = {m : ℕ | m ∈ A ∧ D m ∣ d}.ncard := by
  classical
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [r, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun xy _ => (decomp hMW (ofRep d xy.1 xy.2)).natAbs) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, h⟩ := mem_reps.1 hxy
    have he := rep_point hd h
    have hQ := decomp_spec hMW (ofRep d x y)
    set m := decomp hMW (ofRep d x y)
    rw [ofRep_eq he] at hQ
    have hm0 : m ≠ 0 := by
      intro h0; rw [h0, zero_zsmul] at hQ; exact Affine.Point.some_ne_zero _ hQ
    refine ⟨⟨Int.natAbs_pos.2 hm0, ?_⟩, ?_⟩
    · rw [xneg_natAbs, ← hQ]
      show -(y : ℚ) / d ^ 2 < 0
      have : (0 : ℚ) < y := by exact_mod_cast hy
      have : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) this
    · rw [← Nat.pow_dvd_pow_iff two_ne_zero, D_sq, xden_natAbs, ← hQ]
      show (-(y : ℚ) / d ^ 2).den ∣ d ^ 2
      apply den_dvd_of_mul_eq (k := -y) (by positivity)
      push_cast; field_simp
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy hxy' he
    obtain ⟨hx, hy, h⟩ := mem_reps.1 hxy
    obtain ⟨hx', hy', h'⟩ := mem_reps.1 hxy'
    have hQ := decomp_spec hMW (ofRep d x y)
    have hQ' := decomp_spec hMW (ofRep d x' y')
    set m := decomp hMW (ofRep d x y)
    set m' := decomp hMW (ofRep d x' y')
    rw [ofRep_eq (rep_point hd h)] at hQ
    rw [ofRep_eq (rep_point hd h')] at hQ'
    rcases Int.natAbs_eq_natAbs_iff.1 he with hm | hm
    · rw [hm, ← hQ'] at hQ
      simp only [Affine.Point.some.injEq] at hQ
      obtain ⟨h1, h2⟩ := hQ
      have e1 : (y : ℚ) = y' := by field_simp at h1; linarith
      have e2 : (x : ℚ) = x' := by field_simp at h2; linarith
      simp only [Prod.mk.injEq]
      exact ⟨by exact_mod_cast e2, by exact_mod_cast e1⟩
    · rw [hm, neg_zsmul, ← hQ', Affine.Point.neg_some] at hQ
      rw [Affine.Point.some.injEq] at hQ
      obtain ⟨-, h2⟩ := hQ
      simp only [Affine.negY, E] at h2
      have : (x : ℚ) + x' = 0 := by field_simp at h2; linarith
      have : (1 : ℚ) ≤ x := by exact_mod_cast hx
      have : (1 : ℚ) ≤ x' := by exact_mod_cast hx'
      linarith
  · rintro m ⟨⟨hm1, hneg⟩, hD⟩
    rcases hQ : m • P with _ | ⟨X, Y, hXY⟩
    · exact absurd hQ (nsmul_ne_zero hMW hm1)
    have hX : X < 0 := by rw [hQ] at hneg; exact hneg
    have hE := E_eq.1 hXY.1
    have hY0 : Y ≠ 0 := by
      intro h0; rw [h0] at hE; exact no_two_torsion (x := X) (by linarith)
    -- `d² X` is an integer
    have hden : X.den ∣ d ^ 2 := by
      have := D_sq m
      rw [hQ] at this
      change D m ^ 2 = X.den at this
      rw [← this]; exact pow_dvd_pow_of_dvd hD 2
    obtain ⟨k, hk⟩ := mul_eq_of_den_dvd hden
    -- choose the sign with positive `Y`
    obtain ⟨ε, hε, Y', hY', hYpos, hQε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Y' : ℚ,
        ∃ h' : E.toAffine.Nonsingular X Y', 0 < Y' ∧ (ε * m) • P = .some X Y' h' := by
      rcases lt_or_gt_of_ne hY0 with hneg' | hpos'
      · refine ⟨-1, Or.inr rfl, -Y, (by
          rw [show -Y = E.toAffine.negY X Y by simp [Affine.negY, E]]
          exact (Affine.nonsingular_neg ..).mpr hXY), by linarith, ?_⟩
        rw [neg_one_mul, neg_zsmul, natCast_zsmul, hQ, Affine.Point.neg_some]
        simp [Affine.negY, E]
      · exact ⟨1, Or.inl rfl, Y, hXY, hpos', by rw [one_mul, natCast_zsmul, hQ]⟩
    have hE' := E_eq.1 hY'.1
    -- the representation
    set yq : ℚ := -(d : ℚ) ^ 2 * X with hyq
    have hyq_int : yq = ((-k : ℤ) : ℚ) := by rw [hyq]; push_cast at hk ⊢; linarith
    set xq : ℚ := (d : ℚ) ^ 3 * Y' with hxq
    have hxq_sq : xq ^ 2 = ((2 * (d : ℤ) ^ 6 + k ^ 3 : ℤ) : ℚ) := by
      rw [hxq]; push_cast
      have : (k : ℚ) = X * d ^ 2 := by push_cast at hk; linarith
      rw [this]; linear_combination (d : ℚ) ^ 6 * hE'
    have hxd := den_eq_one_of_sq hxq_sq
    have hypos : 0 < yq := by rw [hyq]; have : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
                              nlinarith
    have hxpos : 0 < xq := by rw [hxq]; positivity
    have nat_of : ∀ w : ℚ, 0 < w → w.den = 1 → ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = w := by
      intro w hw hd1
      refine ⟨w.num.toNat, ?_, ?_⟩
      · have : 0 < w.num := Rat.num_pos.2 hw
        omega
      · have h0 : 0 ≤ w.num := (Rat.num_pos.2 hw).le
        rw [← (Rat.den_eq_one_iff w).1 hd1]
        exact_mod_cast Int.toNat_of_nonneg h0
    obtain ⟨xn, hxn, hxn'⟩ := nat_of xq hxpos hxd
    obtain ⟨yn, hyn, hyn'⟩ := nat_of yq hypos (by rw [hyq_int]; exact Rat.den_intCast _)
    have hrep : xn ^ 2 + yn ^ 3 = 2 * d ^ 6 := by
      have : (xn : ℚ) ^ 2 + (yn : ℚ) ^ 3 = 2 * (d : ℚ) ^ 6 := by
        rw [hxn', hyn', hxq, hyq]; linear_combination (d : ℚ) ^ 6 * hE'
      exact_mod_cast this
    refine ⟨(xn, yn), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_reps]; exact ⟨hxn, hyn, hrep⟩
    · simp only
      have hpt : ofRep d xn yn = (ε * m) • P := by
        rw [ofRep_eq (rep_point hd hrep), hQε]
        simp only [Affine.Point.some.injEq]
        constructor
        · rw [hyn', hyq]; field_simp
        · rw [hxn', hxq]; field_simp
      rw [decomp_eq hMW hpt]
      rcases hε with rfl | rfl <;> simp

/-! ### Divisibility and growth -/

/-- **Lemma 3 of the paper** (`lem:strong`, strong divisibility): `gcd(D_m, D_n) = D_gcd(m,n)`.
The paper's proof is the formal-group filtration of `E(ℚ_ℓ)` for the minimal model `E`
(Silverman, *AEC*, Prop. VII.2.2); not in Mathlib. -/
def StrongDiv : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd (D m) (D n) = D (Nat.gcd m n)

/-- **Lemma 4 of the paper** (`lem:growth`): if `m ∈ 𝒜`, `g ∣ m` and `g < m` then `D_g < D_m`.
Certified by computation: Silverman's height-difference bounds (Math. Comp. 55 (1990), Thm 1.1),
the certified interval `0.7545 < ĥ(P)` and `D_1 = 1 < D_2 = 2 < D_3 = 21`
(verify/certificate.gp). -/
def Growth : Prop := ∀ g m : ℕ, m ∈ A → g ∣ m → g < m → D g < D m

/-- The bound behind Lemma 4: every affine rational point has `X³ ≥ -2`, i.e. `X ≥ -2^{1/3}`. -/
lemma X_cube_ge {X Y : ℚ} (h : E.toAffine.Nonsingular X Y) : -2 ≤ X ^ 3 := by
  have := E_eq.1 h.1; nlinarith [sq_nonneg Y]

lemma A_dvd_iff (hSD : StrongDiv) (hG : Growth) {n m : ℕ} (hn : 1 ≤ n) :
    (m ∈ A ∧ D m ∣ D n) ↔ (m ∣ n ∧ m ∈ A) := by
  constructor
  · rintro ⟨hm, hdiv⟩
    have hm1 : 1 ≤ m := hm.1
    have hg1 : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm1
    have h1 : D m ∣ D (Nat.gcd m n) := by
      rw [← hSD m n hm1 hn]; exact Nat.dvd_gcd dvd_rfl hdiv
    have h2 : D (Nat.gcd m n) ∣ D m := by
      have := hSD (Nat.gcd m n) m hg1 hm1
      rw [Nat.gcd_eq_left (Nat.gcd_dvd_left m n)] at this
      rw [← this]; exact Nat.gcd_dvd_right _ _
    have heq : D (Nat.gcd m n) = D m := Nat.dvd_antisymm h2 h1
    refine ⟨?_, hm⟩
    by_contra hmn
    have hlt : Nat.gcd m n < m := lt_of_le_of_ne (Nat.le_of_dvd hm1 (Nat.gcd_dvd_left m n))
      (fun h => hmn (h ▸ Nat.gcd_dvd_right m n))
    have := hG _ m hm (Nat.gcd_dvd_left m n) hlt
    omega
  · rintro ⟨h, hm⟩
    refine ⟨hm, ?_⟩
    have := hSD m n hm.1 hn
    rw [Nat.gcd_eq_left h] at this
    rw [← this]; exact Nat.gcd_dvd_right _ _

/-- **Theorem 2** (`thm:formula`, second formula): `r(2 D_n⁶) = #{m ∣ n : m ∈ 𝒜}`. -/
theorem formula (hMW : MordellWeil) (hSD : StrongDiv) (hG : Growth) {n : ℕ} (hn : 1 ≤ n) :
    r (2 * D n ^ 6) = {m : ℕ | m ∣ n ∧ m ∈ A}.ncard := by
  rw [count_formula hMW (D_pos hMW hn)]
  congr 1
  ext m
  exact A_dvd_iff hSD hG hn

/-! ### The middle third -/

/-- **Lemma 5 of the paper** (`lem:third`) read through the elliptic logarithm: there is an
irrational `θ` (the elliptic logarithm of `P`, `θ = 0.5645982…`) such that for `m ≥ 1`,
`m ∈ 𝒜` iff `{mθ} ∈ (1/3, 2/3)`. This is the paper's lemma, not a published theorem: it rests on
the isomorphism `E(ℝ) ≅ ℝ/ℤ` (Silverman, *AEC*, Cor. V.2.3.1, `E(ℝ)` connected) and the two real
flexes `(0, ±√2)`, neither in Mathlib. -/
def MiddleThird : Prop :=
  ∃ θ : ℝ, Irrational θ ∧ ∀ m : ℕ, 1 ≤ m →
    (m ∈ A ↔ Int.fract ((m : ℝ) * θ) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))

/-- **Vinogradov's theorem** (Vinogradov, *The Method of Trigonometrical Sums in the Theory of
Numbers*, 1954; Vaughan, C. R. Acad. Sci. Paris 285 (1977)): for irrational `θ` the fractional
parts `{pθ}`, `p` prime, are equidistributed in `[0, 1)`; in particular every open subinterval
contains `{pθ}` for infinitely many primes `p`. -/
def Vinogradov : Prop :=
  ∀ θ : ℝ, Irrational θ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    {p : ℕ | p.Prime ∧ Int.fract ((p : ℝ) * θ) ∈ Set.Ioo a b}.Infinite

/-- The digit pattern near `u₀ = 1/(2·3^c)` (ternary `0.0…0111…`, `c` zeros): for `|u - u₀| < δ`
and `i < k`, `{3^i u}` is in the middle third exactly when `i ≥ c`. -/
lemma pattern {k c : ℕ} {u : ℝ}
    (hu : |u - 1 / (2 * 3 ^ c)| < 1 / (12 * 3 ^ (k + c))) {i : ℕ} (hi : i < k) :
    Int.fract ((3 : ℝ) ^ i * u) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) ↔ c ≤ i := by
  set e := (3 : ℝ) ^ i * u - (3 : ℝ) ^ i / (2 * 3 ^ c) with he
  have h3c : (0 : ℝ) < 3 ^ c := by positivity
  have hbound : |e| < 1 / (12 * 3 ^ c) := by
    have : e = (3 : ℝ) ^ i * (u - 1 / (2 * 3 ^ c)) := by rw [he]; ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    have hk : (3 : ℝ) ^ i * 3 ^ (k - i) = 3 ^ k := by rw [← pow_add]; congr 1; omega
    have h1 : (1 : ℝ) ≤ 3 ^ (k - i) := one_le_pow₀ (by norm_num)
    calc (3 : ℝ) ^ i * |u - 1 / (2 * 3 ^ c)| < 3 ^ i * (1 / (12 * 3 ^ (k + c))) :=
          mul_lt_mul_of_pos_left hu (by positivity)
      _ = 1 / (12 * 3 ^ c) / 3 ^ (k - i) := by
          rw [pow_add, ← hk]; field_simp
      _ ≤ 1 / (12 * 3 ^ c) := div_le_self (by positivity) h1
  have hsmall : 1 / (12 * 3 ^ c) ≤ (1 / 12 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 3 ^ c := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.1 hbound
  constructor
  · intro hin
    by_contra hci
    push Not at hci
    -- `3^i u ∈ (0, 1/3)`
    have hci' : (3 : ℝ) ^ i * 3 ^ (c - i) = 3 ^ c := by rw [← pow_add]; congr 1; omega
    have h1 : (1 : ℝ) ≤ 3 ^ (c - i) := one_le_pow₀ (by norm_num)
    have hv : (3 : ℝ) ^ i / (2 * 3 ^ c) = 1 / (2 * 3 ^ (c - i)) := by
      rw [← hci']; field_simp
    have hlow : 1 / (12 * 3 ^ c) < (3 : ℝ) ^ i / (2 * 3 ^ c) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hup : (3 : ℝ) ^ i / (2 * 3 ^ c) ≤ 1 / 6 := by
      rw [hv, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ 3 ^ (c - i) := by
        calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (c - i) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hpos : 0 < (3 : ℝ) ^ i * u := by linarith
    have hlt : (3 : ℝ) ^ i * u < 1 / 3 := by linarith
    rw [Int.fract_eq_self.2 ⟨hpos.le, by linarith⟩] at hin
    linarith [hin.1]
  · intro hci
    obtain ⟨K, hK⟩ : Odd (3 ^ (i - c)) := Odd.pow (by decide)
    have hv : (3 : ℝ) ^ i / (2 * 3 ^ c) = K + 1 / 2 := by
      have : (3 : ℝ) ^ i = 3 ^ c * 3 ^ (i - c) := by rw [← pow_add]; congr 1; omega
      rw [this, show ((3 : ℝ) ^ (i - c)) = ((3 ^ (i - c) : ℕ) : ℝ) by push_cast; rfl, hK]
      push_cast; field_simp
    have hx : (3 : ℝ) ^ i * u = (K : ℤ) + (1 / 2 + e) := by
      rw [he, hv]; push_cast; ring
    rw [hx, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor <;> linarith

lemma fract_pow_mul (i : ℕ) (v : ℝ) :
    Int.fract ((3 : ℝ) ^ i * v) = Int.fract ((3 : ℝ) ^ i * Int.fract v) := by
  conv_lhs => rw [← Int.floor_add_fract v, mul_add]
  rw [show (3 : ℝ) ^ i * (⌊v⌋ : ℝ) = ((3 ^ i * ⌊v⌋ : ℤ) : ℝ) by push_cast; ring,
    Int.fract_intCast_add]

/-- The divisors of `3^r p` (`p` a prime other than `3`) in `𝒜`, split as `3^i` and `3^i p`. -/
lemma divisors_count {r p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    {m : ℕ | m ∣ 3 ^ r * p ∧ m ∈ A}.ncard =
      {i : ℕ | i ≤ r ∧ 3 ^ i ∈ A}.ncard + {i : ℕ | i ≤ r ∧ 3 ^ i * p ∈ A}.ncard := by
  have h3p : ∀ i j : ℕ, 3 ^ i ≠ 3 ^ j * p := by
    intro i j h
    have : p ∣ 3 ^ i := ⟨3 ^ j, by rw [h]; ring⟩
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow this)
    exact hp3 this
  have hsplit : {m : ℕ | m ∣ 3 ^ r * p ∧ m ∈ A} =
      (fun i => 3 ^ i) '' {i : ℕ | i ≤ r ∧ 3 ^ i ∈ A} ∪
        (fun i => 3 ^ i * p) '' {i : ℕ | i ≤ r ∧ 3 ^ i * p ∈ A} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hm, hA⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 hm
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 ha
      rcases (Nat.dvd_prime hp).1 hb with rfl | rfl
      · left; exact ⟨i, ⟨hi, by simpa using hA⟩, by simp⟩
      · right; exact ⟨i, ⟨hi, hA⟩, rfl⟩
    · rintro (⟨i, ⟨hi, hA⟩, rfl⟩ | ⟨i, ⟨hi, hA⟩, rfl⟩)
      · exact ⟨Dvd.dvd.mul_right (pow_dvd_pow 3 hi) p, hA⟩
      · exact ⟨Nat.mul_dvd_mul_right (pow_dvd_pow 3 hi) p, hA⟩
  have hinj1 : Function.Injective (fun i : ℕ => 3 ^ i) := Nat.pow_right_injective (by norm_num)
  have hinj2 : Function.Injective (fun i : ℕ => 3 ^ i * p) := by
    intro i j h
    exact Nat.pow_right_injective (by norm_num) (Nat.eq_of_mul_eq_mul_right hp.pos h)
  have hfin1 : {i : ℕ | i ≤ r ∧ 3 ^ i ∈ A}.Finite :=
    (Set.finite_Iic r).subset (fun i hi => hi.1)
  have hfin2 : {i : ℕ | i ≤ r ∧ 3 ^ i * p ∈ A}.Finite :=
    (Set.finite_Iic r).subset (fun i hi => hi.1)
  have hdisj : Disjoint ((fun i => 3 ^ i) '' {i : ℕ | i ≤ r ∧ 3 ^ i ∈ A})
      ((fun i => 3 ^ i * p) '' {i : ℕ | i ≤ r ∧ 3 ^ i * p ∈ A}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
    exact h3p i j h.symm
  rw [hsplit, Set.ncard_union_eq hdisj (hfin1.image _) (hfin2.image _),
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2]

/-- **Theorem 3** (`thm:arc`): for every `k ≥ 1` there are infinitely many primes `p > 3` with
`r(2 D_n⁶) = k` for `n = 3^(k-1) p`. -/
theorem arc (hMW : MordellWeil) (hSD : StrongDiv) (hG : Growth) (hMT : MiddleThird)
    (hV : Vinogradov) {k : ℕ} (hk : 1 ≤ k) :
    {p : ℕ | p.Prime ∧ 3 < p ∧ r (2 * D (3 ^ (k - 1) * p) ^ 6) = k}.Infinite := by
  classical
  obtain ⟨θ, hθ, hA⟩ := hMT
  set c := {i : ℕ | i ≤ k - 1 ∧ 3 ^ i ∈ A}.ncard with hc
  have hck : c ≤ k := by
    have : {i : ℕ | i ≤ k - 1 ∧ 3 ^ i ∈ A} ⊆ Set.Iic (k - 1) := fun i hi => hi.1
    have h := Set.ncard_le_ncard this (Set.finite_Iic _)
    rw [Set.ncard_eq_toFinset_card' (Set.Iic (k - 1)), Set.toFinset_Iic, Nat.card_Iic] at h
    omega
  set u0 : ℝ := 1 / (2 * 3 ^ c)
  set δ : ℝ := 1 / (12 * 3 ^ (k + c))
  have h3c : (0 : ℝ) < 3 ^ c := by positivity
  have hδ : 0 < δ := by positivity
  have hδu : δ < u0 := by
    show 1 / (12 * 3 ^ (k + c)) < 1 / (2 * 3 ^ c)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add]
    have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hu0 : u0 ≤ 1 / 2 := by
    show 1 / (2 * 3 ^ c) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 3 ^ c := one_le_pow₀ (by norm_num)
    linarith
  have hδ1 : δ ≤ 1 / 12 := by
    show 1 / (12 * 3 ^ (k + c)) ≤ 1 / 12
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 3 ^ (k + c) := one_le_pow₀ (by norm_num)
    linarith
  have hprimes := hV θ hθ (u0 - δ) (u0 + δ) (by linarith) (by linarith) (by linarith)
  have hinf := hprimes.sdiff (Set.finite_Iic 3)
  refine hinf.mono ?_
  rintro p ⟨⟨hp, hpθ⟩, hp3⟩
  simp only [Set.mem_Iic, not_le] at hp3
  refine ⟨hp, hp3, ?_⟩
  have hn : 1 ≤ 3 ^ (k - 1) * p := Nat.mul_pos (by positivity) hp.pos
  rw [formula hMW hSD hG hn, divisors_count hp (by omega)]
  -- the second family: `3^i p ∈ 𝒜` iff `i ≥ c`
  have hsecond : {i : ℕ | i ≤ k - 1 ∧ 3 ^ i * p ∈ A} = {i : ℕ | c ≤ i ∧ i ≤ k - 1} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hi, hiA⟩
      have hm : 1 ≤ 3 ^ i * p := Nat.mul_pos (by positivity) hp.pos
      rw [hA _ hm] at hiA
      push_cast at hiA
      rw [mul_assoc, fract_pow_mul i ((p : ℝ) * θ)] at hiA
      have hu : |Int.fract ((p : ℝ) * θ) - u0| < δ := by
        rw [abs_lt]; constructor <;> linarith [hpθ.1, hpθ.2]
      exact ⟨(pattern hu (by omega)).1 hiA, hi⟩
    · rintro ⟨hci, hi⟩
      have hm : 1 ≤ 3 ^ i * p := Nat.mul_pos (by positivity) hp.pos
      refine ⟨hi, ?_⟩
      rw [hA _ hm]
      push_cast
      rw [mul_assoc, fract_pow_mul i ((p : ℝ) * θ)]
      have hu : |Int.fract ((p : ℝ) * θ) - u0| < δ := by
        rw [abs_lt]; constructor <;> linarith [hpθ.1, hpθ.2]
      exact (pattern hu (by omega)).2 hci
  rw [hsecond, ← hc]
  have : {i : ℕ | c ≤ i ∧ i ≤ k - 1} = Set.Icc c (k - 1) := rfl
  rw [this, Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc]
  omega

/-! ### Theorem 1 -/

/-- `k = 0`: at most `X^{1/2} · X^{1/3}` integers up to `X` are `x² + y³`, so infinitely many
positive integers have no representation (unconditional). -/
theorem main_zero : {N : ℕ | 0 < N ∧ r N = 0}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  set K := B + 2 with hK
  have hcover : Finset.Ioc B (K ^ 6) ⊆
      ((Finset.Icc 1 (K ^ 3)) ×ˢ (Finset.Icc 1 (K ^ 2))).image (fun xy => xy.1 ^ 2 + xy.2 ^ 3) := by
    intro N hN
    rw [Finset.mem_Ioc] at hN
    have hr : r N ≠ 0 := by
      intro h0
      have := hB ⟨by omega, h0⟩
      omega
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hr)
    obtain ⟨hx, hy, h⟩ := mem_reps.1 hxy
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, h⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hx2 : x ^ 2 ≤ (K ^ 3) ^ 2 := by
      have : x ^ 2 ≤ K ^ 6 := by omega
      calc x ^ 2 ≤ K ^ 6 := this
        _ = (K ^ 3) ^ 2 := by ring
    have hy3 : y ^ 3 ≤ (K ^ 2) ^ 3 := by
      have : y ^ 3 ≤ K ^ 6 := by omega
      calc y ^ 3 ≤ K ^ 6 := this
        _ = (K ^ 2) ^ 3 := by ring
    exact ⟨⟨hx, (Nat.pow_le_pow_iff_left two_ne_zero).1 hx2⟩,
      ⟨hy, (Nat.pow_le_pow_iff_left (by norm_num)).1 hy3⟩⟩
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_image_le (s := (Finset.Icc 1 (K ^ 3)) ×ˢ (Finset.Icc 1 (K ^ 2)))
    (f := fun xy : ℕ × ℕ => xy.1 ^ 2 + xy.2 ^ 3)
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    at h2
  rw [Nat.card_Ioc] at h1
  have hK5 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ (by omega)
  have h6 : K ^ 6 = K * K ^ 5 := by ring
  have h5 : K ^ 3 * K ^ 2 = K ^ 5 := by ring
  have : K * K ^ 5 ≥ (B + 2) * K ^ 5 := by rw [hK]
  have : (B + 2) * K ^ 5 = B * K ^ 5 + 2 * K ^ 5 := by ring
  have : B * K ^ 5 ≥ B := Nat.le_mul_of_pos_right B hK5
  omega

/-- **Siegel's theorem** for Mordell curves (Mordell 1922, Siegel 1929; Silverman, *AEC*,
Cor. IX.3.2.1): for every nonzero integer `k`, `Y² = X³ + k` has finitely many integral points. -/
def Siegel : Prop := ∀ k : ℤ, k ≠ 0 → {XY : ℤ × ℤ | XY.2 ^ 2 = XY.1 ^ 3 + k}.Finite

/-- Each value of `D` is taken for finitely many `n ≥ 1` (from Siegel's theorem). -/
lemma D_fibre_finite (hMW : MordellWeil) (hS : Siegel) (D0 : ℕ) :
    {n : ℕ | 1 ≤ n ∧ D n = D0}.Finite := by
  classical
  rcases Nat.eq_zero_or_pos D0 with h0 | hD0
  · refine Set.finite_empty.subset ?_
    rintro n ⟨hn, hD⟩; have := D_pos hMW hn; omega
  -- integral point attached to `n`
  let g : ℕ → ℤ × ℤ := fun n => match n • P with
    | .zero => (0, 0)
    | .some X Y _ => (⌊(D0 : ℚ) ^ 2 * X⌋, ⌊(D0 : ℚ) ^ 3 * Y⌋)
  have key : ∀ n, 1 ≤ n → D n = D0 → ∃ (X Y : ℚ) (h : E.toAffine.Nonsingular X Y),
      n • P = .some X Y h ∧ ((D0 : ℚ) ^ 2 * X = ⌊(D0 : ℚ) ^ 2 * X⌋) ∧
        ((D0 : ℚ) ^ 3 * Y = ⌊(D0 : ℚ) ^ 3 * Y⌋) ∧
          g n = (⌊(D0 : ℚ) ^ 2 * X⌋, ⌊(D0 : ℚ) ^ 3 * Y⌋) := by
    intro n hn hD
    rcases hQ : n • P with _ | ⟨X, Y, hXY⟩
    · exact absurd hQ (nsmul_ne_zero hMW hn)
    have hE := E_eq.1 hXY.1
    obtain ⟨d, hdX, hdY⟩ := den_of_weierstrass (A := 0) (B := 2) (x := X) (y := Y)
      (by push_cast; linarith)
    have hdD : d = D0 := by
      rw [← hD, D, hQ]; show d = Nat.sqrt X.den; rw [hdX, Nat.sqrt_eq']
    subst hdD
    have hX : ∃ k : ℤ, X * ((d ^ 2 : ℕ) : ℚ) = k := mul_eq_of_den_dvd (by rw [hdX])
    have hY : ∃ k : ℤ, Y * ((d ^ 3 : ℕ) : ℚ) = k := mul_eq_of_den_dvd (by rw [hdY])
    obtain ⟨kX, hkX⟩ := hX
    obtain ⟨kY, hkY⟩ := hY
    push_cast at hkX hkY
    refine ⟨X, Y, hXY, rfl, ?_, ?_, ?_⟩
    · rw [mul_comm, hkX, Int.floor_intCast]
    · rw [mul_comm, hkY, Int.floor_intCast]
    · simp only [g, hQ]
  have hsub : {n : ℕ | 1 ≤ n ∧ D n = D0} ⊆
      g ⁻¹' {XY : ℤ × ℤ | XY.2 ^ 2 = XY.1 ^ 3 + 2 * D0 ^ 6} := by
    rintro n ⟨hn, hD⟩
    obtain ⟨X, Y, hXY, -, hX, hY, hg⟩ := key n hn hD
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg]
    have hE := E_eq.1 hXY.1
    have : ((⌊(D0 : ℚ) ^ 3 * Y⌋ : ℤ) : ℚ) ^ 2 =
        ((⌊(D0 : ℚ) ^ 2 * X⌋ : ℤ) : ℚ) ^ 3 + 2 * D0 ^ 6 := by
      rw [← hX, ← hY]; linear_combination (D0 : ℚ) ^ 6 * hE
    exact_mod_cast this
  have hinj : Set.InjOn g {n : ℕ | 1 ≤ n ∧ D n = D0} := by
    rintro n ⟨hn, hD⟩ n' ⟨hn', hD'⟩ hgg
    obtain ⟨X, Y, hXY, hQ, hX, hY, hg⟩ := key n hn hD
    obtain ⟨X', Y', hXY', hQ', hX', hY', hg'⟩ := key n' hn' hD'
    rw [hg, hg', Prod.mk.injEq] at hgg
    have hD0' : (D0 : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
    have e1 : X = X' := by
      have : (D0 : ℚ) ^ 2 * X = (D0 : ℚ) ^ 2 * X' := by rw [hX, hX', hgg.1]
      exact mul_left_cancel₀ (pow_ne_zero 2 hD0') this
    have e2 : Y = Y' := by
      have : (D0 : ℚ) ^ 3 * Y = (D0 : ℚ) ^ 3 * Y' := by rw [hY, hY', hgg.2]
      exact mul_left_cancel₀ (pow_ne_zero 3 hD0') this
    subst e1; subst e2
    have h1 : n • P = n' • P := hQ.trans hQ'.symm
    have h2 : ((n : ℤ)) • P = ((n' : ℤ)) • P := by rw [natCast_zsmul, natCast_zsmul, h1]
    have := (hMW (n • P)).unique (by rw [natCast_zsmul]) (by rw [h1, natCast_zsmul] :
      n • P = ((n' : ℤ)) • P)
    exact_mod_cast this
  have hk0 : (2 * (D0 : ℤ) ^ 6) ≠ 0 := by
    have : (0 : ℤ) < (D0 : ℤ) ^ 6 := pow_pos (by exact_mod_cast hD0) 6
    omega
  exact Set.Finite.of_finite_image ((hS _ hk0).subset (Set.image_subset_iff.2 hsub)) hinj

/-- An infinite set with finite fibres has infinite image. -/
lemma infinite_image_of_finite_fibres {S : Set ℕ} (hS : S.Infinite) (f : ℕ → ℕ)
    (hf : ∀ N, {p | p ∈ S ∧ f p = N}.Finite) : (f '' S).Infinite := by
  intro himg
  apply hS
  have : S ⊆ ⋃ N ∈ f '' S, {p | p ∈ S ∧ f p = N} := by
    intro p hp
    simp only [Set.mem_iUnion]
    exact ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
  exact (himg.biUnion fun N _ => hf N).subset this

/-- **Theorem 1** (`thm:main`): for every `k ≥ 0` infinitely many positive integers have exactly
`k` representations `x² + y³`, conditional on the cited inputs. -/
theorem main (hMW : MordellWeil) (hSD : StrongDiv) (hG : Growth) (hMT : MiddleThird)
    (hV : Vinogradov) (hS : Siegel) (k : ℕ) : {N : ℕ | 0 < N ∧ r N = k}.Infinite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact main_zero
  have hP := arc hMW hSD hG hMT hV hk
  set f : ℕ → ℕ := fun p => 2 * D (3 ^ (k - 1) * p) ^ 6
  refine (infinite_image_of_finite_fibres hP f ?_).mono ?_
  · intro N
    -- `f p = N` fixes `D(3^(k-1) p)`, which has finitely many preimages
    by_cases hN : ∃ p, p ∈ {p : ℕ | p.Prime ∧ 3 < p ∧ r (2 * D (3 ^ (k - 1) * p) ^ 6) = k} ∧ f p = N
    · obtain ⟨p0, -, hp0⟩ := hN
      have hfib := D_fibre_finite hMW hS (D (3 ^ (k - 1) * p0))
      have hinj : Set.InjOn (fun p => 3 ^ (k - 1) * p) {p | p ∈ {p : ℕ | p.Prime ∧ 3 < p ∧
          r (2 * D (3 ^ (k - 1) * p) ^ 6) = k} ∧ f p = N} := by
        intro p _ q _ h
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      refine Set.Finite.of_finite_image (hfib.subset ?_) hinj
      rintro _ ⟨p, ⟨⟨hp, -⟩, hfp⟩, rfl⟩
      refine ⟨Nat.mul_pos (by positivity) hp.pos, ?_⟩
      have : 2 * D (3 ^ (k - 1) * p) ^ 6 = 2 * D (3 ^ (k - 1) * p0) ^ 6 := by
        simp only [f] at hfp hp0; rw [hfp, hp0]
      have := Nat.pow_left_injective (by norm_num : (6 : ℕ) ≠ 0) (Nat.eq_of_mul_eq_mul_left
        (by norm_num) this)
      exact this
    · push Not at hN
      refine Set.finite_empty.subset ?_
      rintro p ⟨hp, hfp⟩
      exact hN p hp hfp
  · rintro _ ⟨p, ⟨hp, -, hr⟩, rfl⟩
    refine ⟨?_, hr⟩
    have := D_pos hMW (n := 3 ^ (k - 1) * p) (Nat.mul_pos (by positivity) hp.pos)
    simp only [f]; positivity

end SquarePlusCube
