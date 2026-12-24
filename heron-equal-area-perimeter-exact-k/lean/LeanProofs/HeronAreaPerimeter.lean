import Mathlib

/-!
# Exactly `k` Heron triangles with the same perimeter and area

Formalisation of V. Jandhyala, *Exactly k Heron triangles with the same perimeter and area*
(preprint v1, 23 December 2026; folder `heron-equal-area-perimeter-exact-k`).

`H P A` counts triangles `a ≤ b ≤ c` with integer sides, perimeter `P` and area `A` (Heron's
formula). The cubic `C : 36xyz = (x+y+z)³` is mapped to `E : Y² = X³ - 9X + 9` by `toE`, and the
denominators `D n` are read off Mathlib's group law on `E' : y² = x³ - 189x - 999`, `G' = (-8, 1)`.

Proved outright: Corollary (a) (`cor_a`); the model map and its compatibility with the `S₃` action
(`model`, `toE_cycle`, `toE_swap`, `toE_perm`, `toE_G`, `toE_T`); positivity and its inverse
(`toE_pos`, `ofPos`, `toE_inj`); Lemma 4 (`scale`); the algebraic part of Lemma 5
(`velu_identity`, `isog_den`); the bound `-9 ≤ x(mG') < 3` of Lemma 7 (`x_bound`); `D 1 = 1`,
`D 2 = 2`; and every step from the cited inputs to the theorems.

Cited inputs, each a `Prop` taken as a hypothesis (not provable in Mathlib today):
* `MordellWeil` — Lemma 2, `E(ℚ) = ℤG ⊕ ⟨T⟩` (certified by the paper's PARI computation);
* `PositiveOdd` — Lemma 3, `mG + jT` positive iff `m` odd (paper's lemma; real components);
* `Velu` — Vélu's 3-isogeny `E → E'` with kernel `⟨T⟩` and `ψ G = G'`;
* `StrongDiv` — Lemma 6, `gcd(D_m, D_n) = D_gcd(m,n)` (formal groups, AEC VII.2.2);
* `Growth` — Lemma 7, `D_d < D_m` for odd `d ∣ m`, `d < m` (Silverman's height bounds, certified).

Main results: `count_formula` (Theorem 2, first formula), `formula` (Theorem 2, `τ(n)`),
`cor_b`, `cor_c`, `main` (Theorem 1).

Deviation from the paper: the count formula is proved without Lemma 4 and the gcd part of
Lemma 5. With the triangle's point `(x, y, z)` scaled to sum `6λ`, the Vélu identity gives
`e₂ = λ² (3 - x(mG'))`, so `D_m ∣ λ` makes `s, e₂, xyz` integers and `x, y, z` integral roots of a
monic cubic (`den_eq_one_of_cubic`); conversely integral `x, y, z` give `D_m² ∣ λ²`. Lemmas 4 and 5
are still proved (`scale`, `isog_den`, `least_perimeter`).
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace HeronAreaPerimeter

def E : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 9⟩

instance : E.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num⟩

lemma E_eq {x y : ℚ} : E.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 9 * x + 9 := by
  rw [Affine.equation_iff]; simp only [E]; constructor <;> intro h <;> linarith

lemma E_ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 9 * x + 9) : E.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular).1 (E_eq.2 h)

def OnC (x y z : ℚ) : Prop := 36 * x * y * z = (x + y + z) ^ 3

lemma model {x y z : ℚ} (h : OnC x y z) (hz : z ≠ 0) :
    (3 * (x - y) / z) ^ 2 = (3 - (x + y + z) / z) ^ 3 - 9 * (3 - (x + y + z) / z) + 9 := by
  unfold OnC at h
  field_simp
  linear_combination (-1 : ℚ) * h

open scoped Classical in
noncomputable def toE (x y z : ℚ) : E.toAffine.Point :=
  if h : OnC x y z ∧ z ≠ 0 then .some _ _ (E_ns (model h.1 h.2)) else 0

lemma toE_of {x y z : ℚ} (h : OnC x y z) (hz : z ≠ 0) :
    toE x y z = .some _ _ (E_ns (model h hz)) := by
  rw [toE, dite_eq_left_of_eq_true (eq_true ⟨h, hz⟩)]

noncomputable def T : E.toAffine.Point := .some 3 (-3) (E_ns (by norm_num))

lemma onC_cycle {x y z : ℚ} (h : OnC x y z) : OnC y z x := by
  unfold OnC at *; linear_combination h

lemma onC_swap {x y z : ℚ} (h : OnC x y z) : OnC y x z := by
  unfold OnC at *; linear_combination h

lemma toE_swap {x y z : ℚ} (h : OnC x y z) (hz : z ≠ 0) : toE y x z = -toE x y z := by
  rw [toE_of h hz, toE_of (onC_swap h) hz, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  refine ⟨by ring_nf, ?_⟩
  simp [Affine.negY, E]; ring

lemma toE_cycle {x y z : ℚ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    toE y z x = toE x y z + T := by
  rw [toE_of h hz.ne', toE_of (onC_cycle h) hx.ne', T]
  have hs : 0 < x + y + z := by linarith
  have hX : 3 - (x + y + z) / z ≠ 3 := by
    intro h3; have : (x + y + z) / z = 0 := by linarith
    exact (div_pos hs hz).ne' this
  rw [Affine.Point.add_of_X_ne hX]
  simp only [Affine.Point.some.injEq]
  unfold OnC at h
  rw [Affine.slope_of_X_ne hX]
  have hs0 : x + y + z ≠ 0 := hs.ne'
  have hl : (3 * (x - y) / z - -3) / (3 - (x + y + z) / z - 3) =
      -3 * (x - y + z) / (x + y + z) := by
    rw [show 3 - (x + y + z) / z - 3 = -((x + y + z) / z) by ring, div_neg]
    field_simp; ring
  rw [hl]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, E]
  have hx0 := hx.ne'; have hz0 := hz.ne'
  constructor
  · field_simp
    linear_combination (x + z) * h
  · field_simp
    linear_combination (3 * (x + z) * (x - y + z)) * h


lemma two_T : T + T = -T := by
  rw [T, Affine.Point.add_self_of_Y_ne (by simp [Affine.negY, E]; norm_num), Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_Y_ne rfl (by simp [Affine.negY, E]; norm_num)]
  simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, E]; norm_num

lemma three_T : (3 : ℕ) • T = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, two_T, neg_add_cancel]

/-! ### The isogenous curve `E'` and the denominators `D n` -/

def E' : WeierstrassCurve ℚ := ⟨0, 0, 0, -189, -999⟩

instance : E'.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp [E', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num⟩

lemma E'_eq {x y : ℚ} : E'.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 189 * x - 999 := by
  rw [Affine.equation_iff]; simp only [E']; constructor <;> intro h <;> linarith

lemma E'_ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 189 * x - 999) : E'.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular).1 (E'_eq.2 h)

noncomputable def G' : E'.toAffine.Point := .some (-8) 1 (E'_ns (by norm_num))

/-- The denominator of the `x`-coordinate, `0` at the identity. -/
def xden : E'.toAffine.Point → ℕ
  | .zero => 0
  | .some x _ _ => x.den

/-- `D n`, with `x(n G') = A_n / D_n ^ 2` in lowest terms (`D 0 = 0`). -/
noncomputable def D (n : ℕ) : ℕ := Nat.sqrt (xden (n • G'))

lemma D_one : D 1 = 1 := by
  simp [D, G', xden]

lemma G'_double : G' + G' = .some (73 / 4) (-323 / 8) (E'_ns (by norm_num)) := by
  have hy : (1 : ℚ) ≠ E'.toAffine.negY (-8) 1 := by simp [Affine.negY, E']; norm_num
  unfold G'
  rw [Affine.Point.add_self_of_Y_ne hy]
  have hl : E'.toAffine.slope (-8) (-8) 1 1 = 3 / 2 := by
    rw [Affine.slope_of_Y_ne rfl hy]; simp [Affine.negY, E']; norm_num
  simp only [Affine.Point.some.injEq, hl]
  simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, E']; norm_num

lemma D_two : D 2 = 2 := by
  rw [D, two_nsmul, G'_double]
  have : (73 / 4 : ℚ) = Rat.divInt 73 4 := by rw [Rat.divInt_eq_div]; norm_num
  show Nat.sqrt ((73 / 4 : ℚ).den) = 2
  rw [this, Rat.den_divInt]
  exact Nat.sqrt_eq' 2

/-- On `y² = x³ + A x + B` with integer `A`, `B`, the denominator of `x` is a square. -/
lemma den_sq_of_weierstrass {A B : ℤ} {x y : ℚ} (h : y ^ 2 = x ^ 3 + A * x + B) :
    ∃ d : ℕ, x.den = d ^ 2 := by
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
  refine ⟨k, ?_⟩
  rw [hk] at heqN
  have hpos : 0 < x.den ^ 2 := by positivity
  have : x.den ^ 2 * k ^ 2 = x.den ^ 2 * x.den := by rw [← mul_pow, heqN]; ring
  exact (Nat.eq_of_mul_eq_mul_left hpos this).symm

/-- A rational root of a monic integer cubic is an integer. -/
lemma den_eq_one_of_cubic {q : ℚ} {s e r : ℤ} (h : q ^ 3 - s * q ^ 2 + e * q - r = 0) :
    q.den = 1 := by
  set n := q.num; set d : ℤ := (q.den : ℤ)
  have hd : 0 < d := by simp [d, q.den_pos]
  have hq : q = n / d := (Rat.num_div_den q).symm
  have hnd : IsCoprime n d := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast q.reduced
  have key : n ^ 3 = d * (s * n ^ 2 - e * n * d + r * d ^ 2) := by
    rw [hq] at h
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp at h
    exact_mod_cast (by linear_combination h : (n : ℚ) ^ 3 = d * (s * n ^ 2 - e * n * d + r * d ^ 2))
  have : d ∣ n ^ 3 := ⟨_, key⟩
  have hu : IsUnit d := hnd.symm.pow_right.isUnit_of_dvd' (dvd_refl d) this
  have : d = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · omega
  simp only [d] at this; exact_mod_cast this


lemma xden_neg (Q : E'.toAffine.Point) : xden (-Q) = xden Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; rfl

lemma xden_sq (Q : E'.toAffine.Point) : xden Q = Nat.sqrt (xden Q) ^ 2 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have he := E'_eq.1 h.1
    obtain ⟨d, hd⟩ := den_sq_of_weierstrass (A := -189) (B := -999) (x := x) (y := y)
      (by push_cast; linarith)
    show x.den = Nat.sqrt x.den ^ 2
    rw [hd, Nat.sqrt_eq']

/-! ### Positive points -/

noncomputable def G : E.toAffine.Point := .some (-3) 3 (E_ns (by norm_num))

/-- A point of `E` is *positive* when it is the image of a positive point of `C`:
on `z = 1`, `x = (2 - X + Y/3)/2 > 0` and `y = (2 - X - Y/3)/2 > 0`, that is `|Y| < 3(2 - X)`. -/
def IsPos : E.toAffine.Point → Prop
  | .zero => False
  | .some X Y _ => |Y| < 3 * (2 - X)

lemma toE_pos {x y z : ℚ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IsPos (toE x y z) := by
  rw [toE_of h hz.ne']
  show |3 * (x - y) / z| < 3 * (2 - (3 - (x + y + z) / z))
  have : 3 * (2 - (3 - (x + y + z) / z)) = 3 * (x + y) / z := by field_simp; ring
  rw [this, abs_div, abs_of_pos hz, div_lt_div_iff_of_pos_right hz, abs_lt]
  constructor <;> linarith

/-- Every positive point comes from a positive point of `C` with any prescribed sum `S > 0`. -/
lemma ofPos {Q : E.toAffine.Point} (hQ : IsPos Q) {S : ℚ} (hS : 0 < S) :
    ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ OnC x y z ∧ x + y + z = S ∧ toE x y z = Q := by
  cases Q with
  | zero => exact hQ.elim
  | some X Y h =>
    have hE := E_eq.1 h.1
    have hQ' : |Y| < 3 * (2 - X) := hQ
    have h1 := abs_lt.1 (lt_of_le_of_lt (le_refl _) hQ')
    have h3 : 0 < 3 - X := by linarith [abs_nonneg Y]
    set c := S / (3 - X) with hc
    have hc0 : 0 < c := div_pos hS h3
    refine ⟨c * (2 - X + Y / 3) / 2, c * (2 - X - Y / 3) / 2, c, ?_, ?_, hc0, ?_, ?_, ?_⟩
    · have : 0 < 2 - X + Y / 3 := by linarith
      positivity
    · have : 0 < 2 - X - Y / 3 := by linarith
      positivity
    · unfold OnC
      have : c * (2 - X + Y / 3) / 2 + c * (2 - X - Y / 3) / 2 + c = c * (3 - X) := by ring
      rw [this]
      linear_combination (-(c ^ 3)) * hE
    · rw [hc]; field_simp; ring
    · have hOn : OnC (c * (2 - X + Y / 3) / 2) (c * (2 - X - Y / 3) / 2) c := by
        unfold OnC
        have : c * (2 - X + Y / 3) / 2 + c * (2 - X - Y / 3) / 2 + c = c * (3 - X) := by ring
        rw [this]
        linear_combination (-(c ^ 3)) * hE
      rw [toE_of hOn hc0.ne']
      simp only [Affine.Point.some.injEq]
      constructor
      · field_simp; ring
      · field_simp; ring

/-- `toE` is injective on positive points of `C` with a fixed sum. -/
lemma toE_inj {x y z x' y' z' : ℚ} (h : OnC x y z) (h' : OnC x' y' z') (hz : 0 < z) (hz' : 0 < z')
    (hs : 0 < x + y + z) (hss : x + y + z = x' + y' + z') (he : toE x y z = toE x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rw [toE_of h hz.ne', toE_of h' hz'.ne'] at he
  simp only [Affine.Point.some.injEq] at he
  obtain ⟨h1, h2⟩ := he
  rw [← hss] at h1
  have hzz : z = z' := by
    have : (x + y + z) / z = (x + y + z) / z' := by linarith
    have := (div_eq_div_iff hz.ne' hz'.ne').1 this
    have := mul_left_cancel₀ hs.ne' this
    exact this.symm
  subst hzz
  have : x - y = x' - y' := by
    have := mul_right_cancel₀ hz.ne' (by rw [div_eq_div_iff hz.ne' hz.ne'] at h2; linarith [h2] :
      3 * (x - y) * z = 3 * (x' - y') * z)
    linarith
  refine ⟨by linarith, by linarith, rfl⟩

/-- The `x`-coordinate identity of Lemma `isog`: Vélu's map at `X = 3 - s/z` is `3 - 36 e₂/s²`. -/
lemma velu_identity {x y z : ℚ} (h : OnC x y z) (hz : z ≠ 0) (hs : x + y + z ≠ 0) :
    (3 - (x + y + z) / z) + 36 * ((3 - (x + y + z) / z) - 2) / ((3 - (x + y + z) / z) - 3) ^ 2 =
      3 - 36 * (x * y + y * z + z * x) / (x + y + z) ^ 2 := by
  unfold OnC at h
  rw [show (3 - (x + y + z) / z) - 3 = -((x + y + z) / z) by ring]
  field_simp
  linear_combination h

/-! ### The `S₃` action: the six permutations of `(x, y, z)` -/

lemma smul_T_mod (n : ℕ) : n • T = (n % 3) • T := by
  conv_lhs => rw [← Nat.mod_add_div n 3, add_nsmul, mul_nsmul, three_T, nsmul_zero, add_zero]

lemma toE_perm {x y z : ℚ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (i : ℕ) :
    ∃ x' y' z' : ℚ, ((x' = x ∧ y' = y ∧ z' = z) ∨ (x' = y ∧ y' = z ∧ z' = x) ∨
      (x' = z ∧ y' = x ∧ z' = y) ∨ (x' = y ∧ y' = x ∧ z' = z) ∨ (x' = x ∧ y' = z ∧ z' = y) ∨
      (x' = z ∧ y' = y ∧ z' = x)) ∧ toE x' y' z' = ε • toE x y z + i • T := by
  have c1 := toE_cycle h hx hy hz
  have c2 := toE_cycle (onC_cycle h) hy hz hx
  have s0 := toE_swap h hz.ne'
  have hyx : OnC y x z := onC_swap h
  have c3 := toE_cycle hyx hy hx hz
  have c4 := toE_cycle (onC_cycle hyx) hx hz hy
  rw [smul_T_mod i]
  have hi : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases hε with rfl | rfl <;> interval_cases (i % 3)
  · exact ⟨x, y, z, Or.inl ⟨rfl, rfl, rfl⟩, by simp⟩
  · exact ⟨y, z, x, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by simp [c1]⟩
  · refine ⟨z, x, y, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
    rw [c2, c1, one_zsmul, add_assoc, ← two_nsmul]
  · exact ⟨y, x, z, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), by simp [s0]⟩
  · refine ⟨x, z, y, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), ?_⟩
    rw [c3, s0]; simp
  · refine ⟨z, y, x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), ?_⟩
    rw [c4, c3, s0, add_assoc, ← two_nsmul]; simp

/-! ### Triangles -/

/-- Integer triangles `a ≤ b ≤ c` with perimeter `P` and area `A`, by Heron's formula
`16 A² = P (b + c - a)(a + c - b)(a + b - c)`. -/
def triangles (P : ℕ) (A : ℚ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (P + 1)) ×ˢ (Finset.range (P + 1)) ×ˢ (Finset.range (P + 1))).filter fun t =>
    0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1 + t.2.1 ∧ t.1 + t.2.1 + t.2.2 = P ∧
    16 * A ^ 2 = (P : ℚ) * ((t.2.1 : ℚ) + t.2.2 - t.1) * ((t.1 : ℚ) + t.2.2 - t.2.1) *
      ((t.1 : ℚ) + t.2.1 - t.2.2)

/-- `H(P, A)`: the number of triangles with integer sides, perimeter `P` and area `A`. -/
def H (P : ℕ) (A : ℚ) : ℕ := (triangles P A).card

lemma mem_triangles {P : ℕ} {A : ℚ} {a b c : ℕ} : (a, b, c) ∈ triangles P A ↔
    0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧ a + b + c = P ∧
      16 * A ^ 2 = (P : ℚ) * ((b : ℚ) + c - a) * ((a : ℚ) + c - b) * ((a : ℚ) + b - c) := by
  simp only [triangles, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> omega

/-- Corollary (a): no triangle with integer sides and odd perimeter has rational area. -/
theorem cor_a {P : ℕ} (hP : Odd P) (A : ℚ) : H P A = 0 := by
  rw [H, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, b, c⟩ ht
  obtain ⟨-, -, -, -, hs, hA⟩ := mem_triangles.1 ht
  set N : ℤ := (P : ℤ) * (b + c - a) * (a + c - b) * (a + b - c) with hN
  have hsq : (4 * A) ^ 2 = (N : ℚ) := by rw [hN]; push_cast; linear_combination hA
  have hden : (4 * A).den = 1 := by
    have h1 : ((4 * A) ^ 2).den = 1 := by rw [hsq]; exact Rat.den_intCast N
    rw [Rat.den_pow] at h1
    simpa [Nat.pow_eq_one] using h1
  have hint : (((4 * A).num : ℚ)) ^ 2 = N := by
    rw [← hsq, (Rat.den_eq_one_iff _).1 hden]
  have hint' : (4 * A).num ^ 2 = N := by exact_mod_cast hint
  have key : ∀ a b c : ZMod 4, (a + b + c = 1 ∨ a + b + c = 3) →
      (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) = 3 := by decide
  have hsq4 : ∀ q : ZMod 4, q ^ 2 ≠ 3 := by decide
  have hPc : (P : ZMod 4) = 1 ∨ (P : ZMod 4) = 3 := by
    have : P % 4 = 1 ∨ P % 4 = 3 := by rcases hP with ⟨k, rfl⟩; omega
    rcases this with h | h
    · left; rw [← ZMod.natCast_mod, h]; rfl
    · right; rw [← ZMod.natCast_mod, h]; rfl
  have hPs : (P : ZMod 4) = (a : ZMod 4) + b + c := by
    rw [← hs]; push_cast; ring
  apply hsq4 (((4 * A).num : ℤ) : ZMod 4)
  have := congrArg (fun n : ℤ => (n : ZMod 4)) hint'
  simp only [Int.cast_pow] at this
  rw [this, hN]
  push_cast
  rw [hPs] at hPc ⊢
  exact key _ _ _ hPc

lemma six_toE {x y z : ℚ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    toE y z x = toE x y z + T ∧ toE z x y = toE x y z + 2 • T ∧ toE y x z = -toE x y z ∧
      toE x z y = -toE x y z + T ∧ toE z y x = -toE x y z + 2 • T := by
  have c1 := toE_cycle h hx hy hz
  have c2 := toE_cycle (onC_cycle h) hy hz hx
  have s0 := toE_swap h hz.ne'
  have hyx : OnC y x z := onC_swap h
  have c3 := toE_cycle hyx hy hx hz
  have c4 := toE_cycle (onC_cycle hyx) hx hz hy
  refine ⟨c1, by rw [c2, c1, add_assoc, ← two_nsmul], s0, by rw [c3, s0], ?_⟩
  rw [c4, c3, s0, add_assoc, ← two_nsmul]

/-- Every triple of positive naturals on `C` has a permutation in decreasing order, and its point
is `ε Q + i T`. -/
lemma sort_nat {x y z : ℕ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ x' y' z' : ℕ, x' + y' + z' = x + y + z ∧ x' * y' * z' = x * y * z ∧ 0 < z' ∧ z' ≤ y' ∧
      y' ≤ x' ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ i : ℕ, i < 3 ∧
        toE x' y' z' = ε • toE x y z + i • T := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  obtain ⟨c1, c2, s0, c3, c4⟩ := six_toE h hx' hy' hz'
  rcases le_total y x with hyx | hxy <;> rcases le_total z y with hzy | hyz <;>
    rcases le_total z x with hzx | hxz
  · exact ⟨x, y, z, by ring, by ring, hz, hzy, hyx, 1, Or.inl rfl, 0, by norm_num, by simp⟩
  · exact ⟨x, y, z, by ring, by ring, hz, hzy, hyx, 1, Or.inl rfl, 0, by norm_num, by simp⟩
  · exact ⟨x, z, y, by ring, by ring, hy, hyz, hzx, -1, Or.inr rfl, 1, by norm_num, by simp [c3]⟩
  · exact ⟨z, x, y, by ring, by ring, hy, hyx, hxz, 1, Or.inl rfl, 2, by norm_num, by simp [c2]⟩
  · exact ⟨y, x, z, by ring, by ring, hz, hzx, hxy, -1, Or.inr rfl, 0, by norm_num, by simp [s0]⟩
  · exact ⟨y, z, x, by ring, by ring, hx, hxz, hzy, 1, Or.inl rfl, 1, by norm_num, by simp [c1]⟩
  · exact ⟨z, y, x, by ring, by ring, hx, hxy, hyz, -1, Or.inr rfl, 2, by norm_num, by simp [c4]⟩
  · exact ⟨z, y, x, by ring, by ring, hx, hxy, hyz, -1, Or.inr rfl, 2, by norm_num, by simp [c4]⟩

/-! ### The cited inputs -/

/-- **Lemma 2 of the paper** (`lem:group`): `E(ℚ) = ℤ G ⊕ ⟨T⟩ ≅ ℤ ⊕ ℤ/3`, i.e. every rational point
is `m G + j T` for a unique `m ∈ ℤ` and `j ∈ {0, 1, 2}`. A computational fact: certified in the
paper's `verify/certificate.gp` (torsion `ℤ/3`, 2-descent rank bound `1`, `G ∉ 2E(ℚ)`, and the
search below Silverman's height bound (Silverman, Math. Comp. 55 (1990), Thm 1.1) with Zagier's
lemma (Cremona, *Algorithms*, Lemma 3.5.2)). -/
def MordellWeil : Prop :=
  ∀ Q : E.toAffine.Point, ∃! mj : ℤ × Fin 3, Q = mj.1 • G + (mj.2 : ℕ) • T

/-- **Lemma 3 of the paper** (`lem:odd`): `m G + j T` is positive (lies on the bounded real
component, where the coordinates of `C` have one sign) iff `m` is odd. This is the paper's lemma,
not a published theorem: its proof uses that `E(ℝ)` has two components with the identity component
of index 2 (Silverman, *AEC*, Cor. V.2.3.1), which is not in Mathlib. -/
def PositiveOdd : Prop := ∀ (m : ℤ) (j : ℕ), IsPos (m • G + j • T) ↔ Odd m

/-- **Vélu's theorem** (Vélu, C. R. Acad. Sci. Paris 273 (1971), 238–241) for the kernel `⟨T⟩`:
there is an isogeny `ψ : E → E'`, a group homomorphism with kernel containing `T`, whose
`x`-coordinate map off the kernel is `X + 36 (X - 2)/(X - 3)²`; composed with `-1` if necessary,
`ψ G = G'` (the PARI certificate checks the model `E'` and `ψ(G) = ±G'`). -/
def Velu : Prop :=
  ∃ ψ : E.toAffine.Point →+ E'.toAffine.Point, ψ G = G' ∧ ψ T = 0 ∧
    ∀ (X Y : ℚ) (h : E.toAffine.Nonsingular X Y), X ≠ 3 →
      ∃ (Y' : ℚ) (h' : E'.toAffine.Nonsingular (X + 36 * (X - 2) / (X - 3) ^ 2) Y'),
        ψ (.some X Y h) = .some _ Y' h'

/-- **Lemma 6 of the paper** (`lem:strong`, strong divisibility): `gcd(D_m, D_n) = D_{gcd(m,n)}`.
The paper's proof is the formal-group filtration of `E'(ℚ_q)` (Silverman, *AEC*, Prop. VII.2.2)
for the minimal model `E'`; not in Mathlib. -/
def StrongDiv : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd (D m) (D n) = D (Nat.gcd m n)

/-- **Lemma 7 of the paper** (`lem:growth`): for odd `d ∣ m` with `d < m`, `D_d < D_m`.
Certified by computation: Silverman's height-difference bounds (Math. Comp. 55 (1990), Thm 1.1)
with the certified interval for `ĥ(G')` give it when `m² - d² > 14.3`, and `D_1 = 1 < 105 = D_3`
covers the rest (verify/certificate.gp). -/
def Growth : Prop := ∀ d m : ℕ, Odd d → Odd m → d ∣ m → d < m → D d < D m

/-! ### The count formula `H(12λ, 6λ²) = #{m odd : D_m ∣ λ}` -/

lemma xden_natAbs (m : ℤ) : xden (m.natAbs • G') = xden (m • G') := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_rhs => rw [hm]
    rw [natCast_zsmul]
  · conv_rhs => rw [hm]
    rw [neg_zsmul, natCast_zsmul, xden_neg]

lemma xden_of_decomp (hV : Velu) {x y z : ℚ} (h : OnC x y z) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) {m : ℤ} {j : ℕ} (hQ : toE x y z = m • G + j • T) :
    xden (m.natAbs • G') = (3 - 36 * (x * y + y * z + z * x) / (x + y + z) ^ 2).den := by
  obtain ⟨ψ, hG, hT, hψ⟩ := hV
  have hm : ψ (toE x y z) = m • G' := by
    rw [hQ, map_add, map_zsmul, map_nsmul, hG, hT, nsmul_zero, add_zero]
  rw [toE_of h hz.ne'] at hm
  have hs : 0 < x + y + z := by linarith
  have hX : 3 - (x + y + z) / z ≠ 3 := by
    intro h3; have : (x + y + z) / z = 0 := by linarith
    exact (div_pos hs hz).ne' this
  obtain ⟨Y', h', hY⟩ := hψ _ _ (E_ns (model h hz.ne')) hX
  rw [hY] at hm
  rw [xden_natAbs, ← hm]
  show (_ : ℚ).den = _
  rw [velu_identity h hz.ne' hs.ne']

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

lemma sq_dvd_sq_iff {a b : ℕ} : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := Nat.pow_dvd_pow_iff two_ne_zero

lemma D_sq (n : ℕ) : D n ^ 2 = xden (n • G') := (xden_sq _).symm

/-- Choice of the decomposition `Q = m G + j T`. -/
noncomputable def decomp (hMW : MordellWeil) (Q : E.toAffine.Point) : ℤ × Fin 3 :=
  Classical.choose (hMW Q).exists

lemma decomp_spec (hMW : MordellWeil) (Q : E.toAffine.Point) :
    Q = (decomp hMW Q).1 • G + ((decomp hMW Q).2 : ℕ) • T :=
  Classical.choose_spec (hMW Q).exists

lemma decomp_eq (hMW : MordellWeil) {Q : E.toAffine.Point} {mj : ℤ × Fin 3}
    (h : Q = mj.1 • G + (mj.2 : ℕ) • T) : decomp hMW Q = mj :=
  (hMW Q).unique (decomp_spec hMW Q) h

/-- The point of `C` attached to a triangle `(a, b, c)` with semiperimeter `6λ`. -/
noncomputable def pt (l : ℕ) (t : ℕ × ℕ × ℕ) : E.toAffine.Point :=
  toE (6 * l - t.1) (6 * l - t.2.1) (6 * l - t.2.2)

lemma tri_facts {l a b c : ℕ} (hl : 1 ≤ l) (ht : (a, b, c) ∈ triangles (12 * l) (6 * l ^ 2)) :
    (0 : ℚ) < 6 * l - a ∧ (0 : ℚ) < 6 * l - b ∧ (0 : ℚ) < 6 * l - c ∧
      OnC (6 * l - a) (6 * l - b) (6 * l - c) ∧
      ((6 * l - a : ℚ) + (6 * l - b) + (6 * l - c) = 6 * l) ∧
      (6 * l - c : ℚ) ≤ 6 * l - b ∧ (6 * l - b : ℚ) ≤ 6 * l - a ∧
      (6 * l - a : ℚ) * (6 * l - b) * (6 * l - c) = 6 * l ^ 3 := by
  obtain ⟨ha, hab, hbc, hc, hs, hA⟩ := mem_triangles.1 ht
  have hs' : (a : ℚ) + b + c = 12 * l := by exact_mod_cast hs
  have hc' : (c : ℚ) < a + b := by exact_mod_cast hc
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℚ) ≤ c := by exact_mod_cast hbc
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl
  have hprod : (6 * l - a : ℚ) * (6 * l - b) * (6 * l - c) = 6 * l ^ 3 := by
    have e1 : (b : ℚ) + c - a = 2 * (6 * l - a) := by linarith
    have e2 : (a : ℚ) + c - b = 2 * (6 * l - b) := by linarith
    have e3 : (a : ℚ) + b - c = 2 * (6 * l - c) := by linarith
    push_cast at hA
    rw [e1, e2, e3] at hA
    have : (96 * l : ℚ) * ((6 * l - a) * (6 * l - b) * (6 * l - c) - 6 * l ^ 3) = 0 := by
      linear_combination (-1 : ℚ) * hA
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith, hprod⟩
  unfold OnC
  rw [show (6 * l - a : ℚ) + (6 * l - b) + (6 * l - c) = 6 * l by linarith]
  linear_combination 36 * hprod

theorem count_formula (hMW : MordellWeil) (hP : PositiveOdd) (hV : Velu) {l : ℕ} (hl : 1 ≤ l) :
    H (12 * l) (6 * l ^ 2) = {m : ℕ | Odd m ∧ D m ∣ l}.ncard := by
  classical
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl
  rw [H, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => (decomp hMW (pt l t)).1.natAbs) ?_ ?_ ?_
  · -- each triangle gives an odd `m` with `D_m ∣ λ`
    rintro ⟨a, b, c⟩ ht
    obtain ⟨hx, hy, hz, hC, hsum, -, -, -⟩ := tri_facts hl ht
    have hQ := decomp_spec hMW (pt l (a, b, c))
    set m := (decomp hMW (pt l (a, b, c))).1
    refine ⟨?_, ?_⟩
    · have := (hP m _).1 (by rw [← hQ]; exact toE_pos hC hx hy hz)
      exact Int.natAbs_odd.2 this
    · have hd := xden_of_decomp hV hC hx hy hz hQ
      rw [← D_sq, hsum] at hd
      rw [← sq_dvd_sq_iff, hd]
      apply den_dvd_of_mul_eq (k := 3 * l ^ 2 - ((6 * l - a : ℤ) * (6 * l - b) +
        (6 * l - b) * (6 * l - c) + (6 * l - c) * (6 * l - a))) (by positivity)
      push_cast
      field_simp
      ring
  · -- injectivity
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ht ht' he
    obtain ⟨hx, hy, hz, hC, hsum, hzy, hyx, -⟩ := tri_facts hl ht
    obtain ⟨hx', hy', hz', hC', hsum', hzy', hyx', -⟩ := tri_facts hl ht'
    have hQ := decomp_spec hMW (pt l (a, b, c))
    have hQ' := decomp_spec hMW (pt l (a', b', c'))
    set m := (decomp hMW (pt l (a, b, c))).1
    set m' := (decomp hMW (pt l (a', b', c'))).1
    set j : ℕ := ((decomp hMW (pt l (a, b, c))).2 : ℕ)
    set j' : ℕ := ((decomp hMW (pt l (a', b', c'))).2 : ℕ)
    have hrel : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ i : ℕ,
        pt l (a', b', c') = ε • pt l (a, b, c) + i • T := by
      rcases Int.natAbs_eq_natAbs_iff.1 he with h | h
      · refine ⟨1, Or.inl rfl, j' + 2 * j, ?_⟩
        rw [hQ', hQ, one_zsmul, ← h, add_assoc, ← add_nsmul, smul_T_mod (j + _), smul_T_mod j']
        congr 2; omega
      · refine ⟨-1, Or.inr rfl, j + j', ?_⟩
        rw [hQ', hQ, h, neg_one_zsmul, neg_add, add_nsmul, neg_zsmul, neg_neg]
        abel
    obtain ⟨ε, hε, i, hi⟩ := hrel
    obtain ⟨x', y', z', hperm, hE⟩ := toE_perm hC hx hy hz ε hε i
    have hE' : toE (6 * l - a') (6 * l - b') (6 * l - c') = toE x' y' z' := by
      rw [hE]; exact hi
    have hsx : x' + y' + z' = 6 * l := by
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
    have hCx : OnC x' y' z' := by
      unfold OnC at hC ⊢
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linear_combination hC
    have hzx : 0 < z' := by
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
    obtain ⟨e1, e2, e3⟩ := toE_inj hC' hCx hz' hzx (by linarith) (by linarith) hE'
    have : (a' : ℚ) = a ∧ (b' : ℚ) = b ∧ (c' : ℚ) = c := by
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨h1, h2, h3⟩ := this
    have h1 : a' = a := by exact_mod_cast h1
    have h2 : b' = b := by exact_mod_cast h2
    have h3 : c' = c := by exact_mod_cast h3
    rw [h1, h2, h3]
  · -- surjectivity
    rintro m ⟨hm, hD⟩
    have hpos : IsPos ((m : ℤ) • G) := by
      have := (hP m 0).2 (by exact_mod_cast hm)
      rwa [zero_nsmul, add_zero] at this
    obtain ⟨x, y, z, hx, hy, hz, hC, hsum, hQ⟩ := ofPos hpos (S := 6 * l) (by positivity)
    have hd := xden_of_decomp hV hC hx hy hz (j := 0) (by rw [hQ, zero_nsmul, add_zero])
    rw [Int.natAbs_natCast, ← D_sq, hsum] at hd
    obtain ⟨k, hk⟩ := mul_eq_of_den_dvd (n := l ^ 2) (by rw [← hd]; exact pow_dvd_pow_of_dvd hD 2)
    have he2 : x * y + y * z + z * x = (3 * l ^ 2 - k : ℤ) := by
      push_cast at hk ⊢
      field_simp at hk
      linear_combination (-1 / 36 : ℚ) * hk
    have hxyz : x * y * z = (6 * l ^ 3 : ℤ) := by
      unfold OnC at hC; rw [hsum] at hC; push_cast; linear_combination hC / 36
    have hint : ∀ w : ℚ, (w = x ∨ w = y ∨ w = z) → w.den = 1 := by
      rintro w hw
      apply den_eq_one_of_cubic (s := 6 * l) (e := 3 * l ^ 2 - k) (r := 6 * l ^ 3)
      rw [← he2, ← hxyz]; push_cast; rw [← hsum]
      rcases hw with rfl | rfl | rfl <;> ring
    -- the triple as naturals
    have nat_of : ∀ w : ℚ, 0 < w → w.den = 1 → ∃ n : ℕ, 0 < n ∧ (n : ℚ) = w := by
      intro w hw hd1
      refine ⟨w.num.toNat, ?_, ?_⟩
      · have : 0 < w.num := Rat.num_pos.2 hw
        omega
      · have h0 : 0 ≤ w.num := (Rat.num_pos.2 hw).le
        rw [← (Rat.den_eq_one_iff w).1 hd1]
        exact_mod_cast Int.toNat_of_nonneg h0
    obtain ⟨xn, hxn, rfl⟩ := nat_of x hx (hint x (Or.inl rfl))
    obtain ⟨yn, hyn, rfl⟩ := nat_of y hy (hint y (Or.inr (Or.inl rfl)))
    obtain ⟨zn, hzn, rfl⟩ := nat_of z hz (hint z (Or.inr (Or.inr rfl)))
    obtain ⟨x', y', z', hs', hp', hz', hzy, hyx, ε, hε, i, hi, hE⟩ := sort_nat hC hxn hyn hzn
    have hs'' : (x' : ℚ) + y' + z' = 6 * l := by rw [← hsum]; exact_mod_cast hs'
    have hp'' : (x' : ℚ) * y' * z' = 6 * l ^ 3 := by
      have : (x' : ℚ) * y' * z' = xn * yn * zn := by exact_mod_cast hp'
      rw [this, hxyz]; push_cast; ring
    refine ⟨(y' + z', x' + z', x' + y'), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_triangles]
      have hsN : x' + y' + z' = 6 * l := by exact_mod_cast hs''
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      push_cast
      linear_combination (-96 * (l : ℚ)) * hp''
    · have hpt : pt l (y' + z', x' + z', x' + y') = toE x' y' z' := by
        simp only [pt]; push_cast
        congr 1 <;> linarith
      have : decomp hMW (pt l (y' + z', x' + z', x' + y')) = (ε * m, ⟨i, hi⟩) := by
        apply decomp_eq
        rw [hpt, hE, hQ, smul_smul]
      simp only [this]
      rcases hε with rfl | rfl <;> simp

/-! ### The remaining elementary statements of Sections 2–4 -/

/-- Lemma 1: `O`, `T = (1 : 0 : -1)` and `G = (3 : 2 : 1)` map to `∞`, `(3, -3)`, `(-3, 3)`. -/
lemma toE_G : toE 3 2 1 = G := by
  rw [toE_of (by unfold OnC; norm_num) one_ne_zero, G]
  simp only [Affine.Point.some.injEq]; norm_num

lemma toE_T : toE 1 0 (-1) = T := by
  rw [toE_of (by unfold OnC; norm_num) (by norm_num), T]; simp only [Affine.Point.some.injEq]
  norm_num

lemma onC_flex {x y : ℚ} (h : OnC x y 0) : x + y = 0 := by
  unfold OnC at h; simp at h; exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h.symm

/-- Lemma 4 (`lem:scale`): for a primitive integer point `(x, y, z)` of `C` (positivity is not
needed),
`6 ∣ s`, and the perimeters `P` at which its triangle has integer sides `P (s - xᵢ)/(2s)` are
exactly the multiples of `2s = 12t`. -/
theorem scale {x y z : ℤ} (hC : 36 * x * y * z = (x + y + z) ^ 3)
    (hprim : Int.gcd (Int.gcd x y) z = 1) :
    6 ∣ x + y + z ∧ ∀ P : ℤ, (2 * (x + y + z) ∣ P * (x + y + z - x) ∧
      2 * (x + y + z) ∣ P * (x + y + z - y) ∧ 2 * (x + y + z) ∣ P * (x + y + z - z)) ↔
        2 * (x + y + z) ∣ P := by
  set s := x + y + z with hs
  have h2 : (2 : ℤ) ∣ s :=
    Int.prime_two.dvd_of_dvd_pow (n := 3) ⟨18 * x * y * z, by rw [← hC]; ring⟩
  have h3 : (3 : ℤ) ∣ s :=
    Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨12 * x * y * z, by rw [← hC]; ring⟩
  have h6 : (6 : ℤ) ∣ s := by
    have := IsCoprime.mul_dvd (show IsCoprime (2 : ℤ) 3 by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl) h2 h3
    simpa using this
  refine ⟨h6, fun P => ⟨?_, ?_⟩⟩
  · rintro ⟨d1, d2, d3⟩
    -- the three numbers `s - xᵢ` have no common prime factor
    have hg : Int.gcd (Int.gcd (s - x) (s - y)) (s - z) = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hq' : (q : ℤ) ∣ Int.gcd (Int.gcd (s - x) (s - y)) (s - z) := by exact_mod_cast hqd
      have a3 : (q : ℤ) ∣ s - z := hq'.trans (Int.gcd_dvd_right _ _)
      have a12 : (q : ℤ) ∣ Int.gcd (s - x) (s - y) := hq'.trans (Int.gcd_dvd_left _ _)
      have a1 : (q : ℤ) ∣ s - x := a12.trans (Int.gcd_dvd_left _ _)
      have a2 : (q : ℤ) ∣ s - y := a12.trans (Int.gcd_dvd_right _ _)
      have h2s : (q : ℤ) ∣ 2 * s := by
        have := dvd_add (dvd_add a1 a2) a3
        rw [show s - x + (s - y) + (s - z) = 2 * s by rw [hs]; ring] at this; exact this
      have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
      rcases hqp.dvd_or_dvd h2s with hq2 | hqs
      · -- `q = 2`: some coordinate is odd, while `s` is even
        have hq2' : q = 2 := by
          have := Int.le_of_dvd (by norm_num) hq2
          have := hq.two_le; omega
        subst hq2'
        have hodd : ¬ (2 : ℤ) ∣ x ∨ ¬ (2 : ℤ) ∣ y ∨ ¬ (2 : ℤ) ∣ z := by
          by_contra hall; push Not at hall
          have : (2 : ℤ) ∣ Int.gcd (Int.gcd x y) z :=
            Int.dvd_coe_gcd (Int.dvd_coe_gcd hall.1 hall.2.1) hall.2.2
          rw [hprim] at this; norm_num at this
        rcases hodd with h | h | h
        · exact h (by have := dvd_sub h2 a1; simpa using this)
        · exact h (by have := dvd_sub h2 a2; simpa using this)
        · exact h (by have := dvd_sub h2 a3; simpa using this)
      · have b1 : (q : ℤ) ∣ x := by have := dvd_sub hqs a1; simpa using this
        have b2 : (q : ℤ) ∣ y := by have := dvd_sub hqs a2; simpa using this
        have b3 : (q : ℤ) ∣ z := by have := dvd_sub hqs a3; simpa using this
        have : (q : ℤ) ∣ Int.gcd (Int.gcd x y) z := Int.dvd_coe_gcd (Int.dvd_coe_gcd b1 b2) b3
        rw [hprim] at this
        have := Int.eq_one_of_dvd_one (by positivity) this
        have := hq.two_le; omega
    have key : ∀ u v : ℤ, 2 * s ∣ P * u → 2 * s ∣ P * v → 2 * s ∣ P * (Int.gcd u v : ℤ) := by
      intro u v hu hv
      have := Int.dvd_coe_gcd hu hv
      rw [Int.gcd_mul_left] at this
      push_cast at this
      rcases abs_choice P with hP | hP
      · rwa [hP] at this
      · rwa [hP, neg_mul, dvd_neg] at this
    have := key _ _ (key _ _ d1 d2) d3
    rwa [hg, Nat.cast_one, mul_one] at this
  · intro hP
    exact ⟨dvd_mul_of_dvd_left hP _, dvd_mul_of_dvd_left hP _, dvd_mul_of_dvd_left hP _⟩

/-- Lemma 5 (`lem:isog`), arithmetic part: for a primitive positive integer point with
`s = 6t`, `gcd(e₂, t) = 1`, so `3 - e₂/t²` has denominator exactly `t²`. -/
theorem isog_den {x y z t : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hC : 36 * x * y * z = (x + y + z) ^ 3) (hprim : Int.gcd (Int.gcd x y) z = 1)
    (hst : x + y + z = 6 * t) :
    Int.gcd (x * y + y * z + z * x) t = 1 ∧
      ((3 : ℚ) - (x * y + y * z + z * x : ℤ) / (t : ℚ) ^ 2).den = (t ^ 2).natAbs := by
  set e := x * y + y * z + z * x with he
  have hxyz : x * y * z = 6 * t ^ 3 := by
    rw [hst] at hC; nlinarith [hC]
  have hg : Int.gcd e t = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq' : (q : ℤ) ∣ Int.gcd e t := by exact_mod_cast hqd
    have qe : (q : ℤ) ∣ e := hq'.trans (Int.gcd_dvd_left _ _)
    have qt : (q : ℤ) ∣ t := hq'.trans (Int.gcd_dvd_right _ _)
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have qs : (q : ℤ) ∣ x + y + z := hst ▸ dvd_mul_of_dvd_right qt 6
    have qp : (q : ℤ) ∣ x * y * z := hxyz ▸ dvd_mul_of_dvd_right (dvd_pow qt (by norm_num)) 6
    have root : ∀ w : ℤ, (w = x ∨ w = y ∨ w = z) → (q : ℤ) ∣ w := by
      intro w hw
      apply hqp.dvd_of_dvd_pow (n := 3)
      have : w ^ 3 = (x + y + z) * w ^ 2 - e * w + x * y * z := by
        rw [he]; rcases hw with rfl | rfl | rfl <;> ring
      rw [this]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left qs _) (dvd_mul_of_dvd_left qe _)) qp
    have : (q : ℤ) ∣ Int.gcd (Int.gcd x y) z :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd (root x (Or.inl rfl)) (root y (Or.inr (Or.inl rfl))))
        (root z (Or.inr (Or.inr rfl)))
    rw [hprim] at this
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hq.two_le; omega
  refine ⟨hg, ?_⟩
  have hcop : IsCoprime (3 * t ^ 2 - e) (t ^ 2) := by
    have : IsCoprime e t := by rw [Int.isCoprime_iff_gcd_eq_one]; exact hg
    have h2 : IsCoprime (-e) (t ^ 2) := this.neg_left.pow_right
    have : 3 * t ^ 2 - e = -e + t ^ 2 * 3 := by ring
    rw [this]; exact h2.add_mul_left_left 3
  have hq : (3 : ℚ) - (e : ℚ) / (t : ℚ) ^ 2 = ((3 * t ^ 2 - e : ℤ) : ℚ) / ((t ^ 2 : ℤ) : ℚ) := by
    have : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp
  rw [hq]
  have := Rat.den_div_eq_of_coprime (a := 3 * t ^ 2 - e) (b := t ^ 2) (by positivity)
    (Int.isCoprime_iff_gcd_eq_one.1 hcop)
  have h2 : ((t ^ 2).natAbs : ℤ) = t ^ 2 := Int.natAbs_of_nonneg (by positivity)
  exact_mod_cast this.trans h2.symm

/-- The `x`-coordinate of `m G'` from a decomposition `toE (x, y, z) = m G + j T`. -/
lemma x_of_decomp (hV : Velu) {x y z : ℚ} (h : OnC x y z) (hz : 0 < z) (hs : 0 < x + y + z)
    {m : ℤ} {j : ℕ} (hQ : toE x y z = m • G + j • T) :
    ∃ (Y' : ℚ) (h' : E'.toAffine.Nonsingular
      (3 - 36 * (x * y + y * z + z * x) / (x + y + z) ^ 2) Y'), m • G' = .some _ Y' h' := by
  obtain ⟨ψ, hG, hT, hψ⟩ := hV
  have hm : ψ (toE x y z) = m • G' := by
    rw [hQ, map_add, map_zsmul, map_nsmul, hG, hT, nsmul_zero, add_zero]
  rw [toE_of h hz.ne'] at hm
  have hX : 3 - (x + y + z) / z ≠ 3 := by
    intro h3; have : (x + y + z) / z = 0 := by linarith
    exact (div_pos hs hz).ne' this
  obtain ⟨Y', h', hY⟩ := hψ _ _ (E_ns (model h hz.ne')) hX
  rw [velu_identity h hz.ne' hs.ne'] at h'
  refine ⟨Y', h', ?_⟩
  rw [← hm, hY]
  congr 1
  exact velu_identity h hz.ne' hs.ne'

/-- The bound used in Lemma 7 (`lem:growth`): for odd `m`, `-9 ≤ x(m G') < 3`. -/
theorem x_bound (hP : PositiveOdd) (hV : Velu) {m : ℤ} (hm : Odd m) :
    ∃ (X Y : ℚ) (h : E'.toAffine.Nonsingular X Y), m • G' = .some X Y h ∧ -9 ≤ X ∧ X < 3 := by
  have hpos : IsPos (m • G) := by
    have := (hP m 0).2 hm; rwa [zero_nsmul, add_zero] at this
  obtain ⟨x, y, z, hx, hy, hz, hC, hsum, hQ⟩ := ofPos hpos (S := 1) one_pos
  obtain ⟨Y', h', hY⟩ := x_of_decomp hV hC hz (by linarith) (j := 0)
    (by rw [hQ, zero_nsmul, add_zero])
  refine ⟨_, Y', h', hY, ?_, ?_⟩
  · rw [hsum]
    have : x * y + y * z + z * x ≤ 1 / 3 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    nlinarith
  · rw [hsum]
    have : 0 < x * y + y * z + z * x := by positivity
    nlinarith

/-- End of Section 3 and Table 1: if a primitive positive integer point with `s = 6t` lies over
`m G + j T`, then `t = D_{|m|}`; so `Δ_m` first has integer sides at perimeter `12 D_m`. -/
theorem least_perimeter (hV : Velu) {x y z t : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < t) (hC : 36 * x * y * z = (x + y + z) ^ 3) (hprim : Int.gcd (Int.gcd x y) z = 1)
    (hst : x + y + z = 6 * t) {m : ℤ} {j : ℕ} (hQ : toE x y z = m • G + j • T) :
    D m.natAbs = t.natAbs := by
  have hC' : OnC x y z := by unfold OnC; exact_mod_cast hC
  have hd := xden_of_decomp hV hC' (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast hz) hQ
  have hs : ((x : ℚ) + y + z) = 6 * t := by exact_mod_cast hst
  have e : (3 : ℚ) - 36 * ((x : ℚ) * y + y * z + z * x) / ((x : ℚ) + y + z) ^ 2 =
      3 - ((x * y + y * z + z * x : ℤ) : ℚ) / (t : ℚ) ^ 2 := by
    have : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hs]; push_cast; field_simp; ring
  rw [e, (isog_den hx hy hz ht hC hprim hst).2, ← D_sq, Int.natAbs_pow] at hd
  exact Nat.pow_left_injective two_ne_zero hd

/-! ### From the count formula to the theorems -/

/-- The proof of Theorem 2: for odd `n`, an odd `m` has `D_m ∣ D_n` iff `m ∣ n`. -/
lemma odd_dvd_iff (hSD : StrongDiv) (hG : Growth) {n m : ℕ} (hn : Odd n) :
    (Odd m ∧ D m ∣ D n) ↔ m ∣ n := by
  constructor
  · rintro ⟨hm, hdiv⟩
    have hg1 : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm.pos
    have h1 : D m ∣ D (Nat.gcd m n) := by
      rw [← hSD m n hm.pos hn.pos]; exact Nat.dvd_gcd dvd_rfl hdiv
    have h2 : D (Nat.gcd m n) ∣ D m := by
      have := hSD (Nat.gcd m n) m hg1 hm.pos
      rw [Nat.gcd_eq_left (Nat.gcd_dvd_left m n)] at this
      rw [← this]; exact Nat.gcd_dvd_right _ _
    have heq : D (Nat.gcd m n) = D m := Nat.dvd_antisymm h2 h1
    by_contra hmn
    have hlt : Nat.gcd m n < m := lt_of_le_of_ne (Nat.le_of_dvd hm.pos (Nat.gcd_dvd_left m n))
      (fun h => hmn (h ▸ Nat.gcd_dvd_right m n))
    have hgodd : Odd (Nat.gcd m n) := Odd.of_dvd_nat hm (Nat.gcd_dvd_left m n)
    have := hG _ m hgodd hm (Nat.gcd_dvd_left m n) hlt
    omega
  · intro h
    have hm : Odd m := Odd.of_dvd_nat hn h
    refine ⟨hm, ?_⟩
    have := hSD m n hm.pos hn.pos
    rw [Nat.gcd_eq_left h] at this
    rw [← this]; exact Nat.gcd_dvd_right _ _

lemma D_pos (hG : Growth) {n : ℕ} (hn : Odd n) : 1 ≤ D n := by
  rcases Nat.lt_or_ge 1 n with h | h
  swap
  · rw [show n = 1 by have := hn.pos; omega, D_one]
  · have := hG 1 n odd_one hn (one_dvd n) h
    rw [D_one] at this; omega

/-- **Theorem 2** (`thm:formula`, second formula): for odd `n`, `H(12 D_n, 6 D_n²) = τ(n)`. -/
theorem formula (hMW : MordellWeil) (hP : PositiveOdd) (hV : Velu) (hSD : StrongDiv)
    (hG : Growth) {n : ℕ} (hn : Odd n) :
    H (12 * D n) (6 * (D n : ℚ) ^ 2) = n.divisors.card := by
  rw [count_formula hMW hP hV (D_pos hG hn), ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Nat.mem_divisors, Finset.mem_coe]
  rw [odd_dvd_iff hSD hG hn]
  exact ⟨fun h => ⟨h, hn.pos.ne'⟩, fun h => h.1⟩

/-- `D` is injective on odd indices. -/
lemma D_injOn_odd (hSD : StrongDiv) (hG : Growth) {n n' : ℕ} (hn : Odd n) (hn' : Odd n')
    (h : D n = D n') : n = n' := by
  have h1 : n ∣ n' := (odd_dvd_iff hSD hG hn').1 ⟨hn, h ▸ dvd_rfl⟩
  have h2 : n' ∣ n := (odd_dvd_iff hSD hG hn).1 ⟨hn', h ▸ dvd_rfl⟩
  exact Nat.dvd_antisymm h1 h2

/-- **Corollary (b)**: `H(12·2^j, 6·4^j) = 1`. -/
theorem cor_b (hMW : MordellWeil) (hP : PositiveOdd) (hV : Velu) (hSD : StrongDiv)
    (hG : Growth) (j : ℕ) : H (12 * 2 ^ j) (6 * 4 ^ j) = 1 := by
  have e : (6 * 4 ^ j : ℚ) = 6 * ((2 ^ j : ℕ) : ℚ) ^ 2 := by
    push_cast; rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
  rw [e, count_formula hMW hP hV (Nat.one_le_two_pow), Set.ncard_eq_one]
  refine ⟨1, ?_⟩
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hd⟩
    have hcop : Nat.Coprime (D m) 2 := by
      have := hSD m 2 hm.pos (by norm_num)
      rw [D_two, show Nat.gcd m 2 = 1 from Nat.coprime_two_right.2 hm, D_one] at this
      exact this
    have h1 : D m = 1 := Nat.Coprime.eq_one_of_dvd (hcop.pow_right j) hd
    by_contra hne
    have := hG 1 m odd_one hm (one_dvd m) (lt_of_le_of_ne hm.pos (Ne.symm hne))
    rw [D_one, h1] at this; exact lt_irrefl _ this
  · rintro rfl; exact ⟨odd_one, by rw [D_one]; exact one_dvd _⟩

/-- **Corollary (c)**: for `k ≥ 2` and an odd prime `p`, `H(12 D_n, 6 D_n²) = k` with
`n = p^(k-1)`, and different primes give different perimeters. -/
theorem cor_c (hMW : MordellWeil) (hP : PositiveOdd) (hV : Velu) (hSD : StrongDiv)
    (hG : Growth) {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    H (12 * D (p ^ (k - 1))) (6 * (D (p ^ (k - 1)) : ℚ) ^ 2) = k - 1 + 1 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [formula hMW hP hV hSD hG (hodd.pow), Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range]

lemma perimeter_inj (hSD : StrongDiv) (hG : Growth) {k p q : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h : D (p ^ (k - 1)) = D (q ^ (k - 1))) : p = q := by
  have := D_injOn_odd hSD hG ((hp.odd_of_ne_two hp2).pow) ((hq.odd_of_ne_two hq2).pow) h
  exact Nat.pow_left_injective (by omega) this

/-- **Theorem 1** (`thm:main`): for every `k ≥ 0` there are infinitely many pairs `(P, A)` with
`H(P, A) = k`, conditional on the cited inputs. -/
theorem main (hMW : MordellWeil) (hP : PositiveOdd) (hV : Velu) (hSD : StrongDiv)
    (hG : Growth) (k : ℕ) : {PA : ℕ × ℚ | H PA.1 PA.2 = k}.Infinite := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((2 * i + 1, 0) : ℕ × ℚ))
        ?_ ?_
      · intro i i' h; simp only [Prod.mk.injEq] at h; omega
      · intro i; exact cor_a ⟨i, rfl⟩ 0
    · refine Set.infinite_of_injective_forall_mem
        (f := fun j : ℕ => ((12 * 2 ^ j, 6 * 4 ^ j) : ℕ × ℚ)) ?_ ?_
      · intro i i' h
        simp only [Prod.mk.injEq] at h
        exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left (by norm_num) h.1)
      · intro j; exact cor_b hMW hP hV hSD hG j
  · have hS : {p : ℕ | p.Prime ∧ p ≠ 2}.Infinite := by
      have := Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
      convert this using 1
      ext p; simp
    have himg := hS.image (f := fun p => ((12 * D (p ^ (k - 1)),
      6 * (D (p ^ (k - 1)) : ℚ) ^ 2) : ℕ × ℚ)) (by
        rintro p ⟨hp, hp2⟩ q ⟨hq, hq2⟩ h
        simp only [Prod.mk.injEq] at h
        exact perimeter_inj hSD hG hk hp hq hp2 hq2 (by omega))
    refine himg.mono ?_
    rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
    show H _ _ = k
    rw [cor_c hMW hP hV hSD hG hp hp2]; omega

end HeronAreaPerimeter