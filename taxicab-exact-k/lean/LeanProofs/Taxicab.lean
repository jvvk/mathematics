import Mathlib

/-!
# Integers that are sums (and differences) of two positive cubes in exactly `k` ways

Formalisation of V. Jandhyala, *Integers that are sums of two positive cubes in exactly k ways*
(preprint v2, 24 December 2026; folder `taxicab-exact-k`), including Section 6 (differences).

The cubic `C : u³ + v³ = 9` is handled through its Weierstrass model `E : y² + y = x³ - 1`
(Cremona 243a1) with Mathlib's group law: `[X : Y : Z] = [3W : U - 2V : U + V]`, so a point
`(x, y)` of `E` has coordinates `u = (y + 2)/x`, `v = (1 - y)/x` on `C` (`uc`, `vc`), `P = (1, 0)`
is the image of `(2, 1)`, negation is the swap (`uc_neg`), and `W n` is the least common
denominator of `nP` on `C` (`Wpt_dvd_iff`).

Proved outright: the coordinate change and its inverse (`uv_onC`, `toE_eq`, `toE_uc_vc`), negation
as the swap; Lemma 2 (`count`) and Lemma 6 (`dcount`) from the Mordell–Weil input; `2P`, `3P`,
`W_2 = 7`, `W_3 = 438` (`two_P`, `three_P`, `W_two`, `W_three`); every index is positive or mixed
(`pos_or_mixed`); the case `k = 0` (cubes modulo 9); and the steps from the cited inputs to
Theorem 5 (`explicit`), Theorem 8 (`diff_explicit`) and Theorem 1 (`main`, `main_diff`).

Cited inputs, each a `Prop` taken as a hypothesis:
* `MordellWeil` — Lemma 1, `E(ℚ) = ℤP` (243a1; LMFDB; certified by PARI);
* `EIS` — Everest–Ingram–Stevens, Theorem 1.2 (primitive divisors of `W_n`, `n > 1`);
* `InfPositive`, `InfMixed` — Lemmas 4 and 7 (paper's lemmas; compactness of `C(ℝ)`).

Not formalised: Remark `rem:scaling` (`r(Np³) = r(N)`), which the theorems do not use.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace Taxicab

/-- The Weierstrass model `E : y² + y = x³ - 1` (Cremona 243a1) of `C : u³ + v³ = 9`. -/
def E : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, -1⟩

instance : E.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num⟩

lemma E_eq {x y : ℚ} : E.toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - 1 := by
  rw [Affine.equation_iff]; simp only [E]; constructor <;> intro h <;> linarith

lemma E_ns {x y : ℚ} (h : y ^ 2 + y = x ^ 3 - 1) : E.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular).1 (E_eq.2 h)

/-- `P = (1, 0)` on `E`, the image of `(2, 1)` on `C`. -/
noncomputable def P : E.toAffine.Point := .some 1 0 (E_ns (by norm_num))

/-- The coordinates `u = (y + 2)/x`, `v = (1 - y)/x` on `C` of a point of `E` (`0` at `O`). -/
def uc : E.toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => (y + 2) / x

def vc : E.toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => (1 - y) / x

/-- The denominator `W` of `[U : V : W]` in lowest terms: `lcm(den u, den v)`. -/
def Wpt (Q : E.toAffine.Point) : ℕ := match Q with
  | .zero => 0
  | .some _ _ _ => Nat.lcm (uc Q).den (vc Q).den

noncomputable def W (n : ℕ) : ℕ := Wpt (n • P)

lemma x_ne_zero {x y : ℚ} (h : E.toAffine.Nonsingular x y) : x ≠ 0 := by
  intro hx
  have := E_eq.1 h.1
  rw [hx] at this
  nlinarith [sq_nonneg (2 * y + 1)]

/-- The coordinate change carries `E` onto `C`. -/
lemma uv_onC {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    ((y + 2) / x) ^ 3 + ((1 - y) / x) ^ 3 = 9 := by
  have hx := x_ne_zero h
  have he := E_eq.1 h.1
  field_simp
  linear_combination 9 * he

lemma onC_ne {u v : ℚ} (h : u ^ 3 + v ^ 3 = 9) : u + v ≠ 0 := by
  intro h0
  have : v = -u := by linarith
  rw [this] at h; ring_nf at h; norm_num at h

lemma toE_eq {u v : ℚ} (h : u ^ 3 + v ^ 3 = 9) :
    ((u - 2 * v) / (u + v)) ^ 2 + (u - 2 * v) / (u + v) = (3 / (u + v)) ^ 3 - 1 := by
  have h0 := onC_ne h
  field_simp
  linear_combination (3 : ℚ) * h

open scoped Classical in
/-- The point of `E` with coordinates `(u, v)` on `C`. -/
noncomputable def toE (u v : ℚ) : E.toAffine.Point :=
  if h : u ^ 3 + v ^ 3 = 9 then .some _ _ (E_ns (toE_eq h)) else 0

lemma toE_of {u v : ℚ} (h : u ^ 3 + v ^ 3 = 9) : toE u v = .some _ _ (E_ns (toE_eq h)) := by
  rw [toE, dite_eq_left_of_eq_true (eq_true h)]

lemma uc_toE {u v : ℚ} (h : u ^ 3 + v ^ 3 = 9) : uc (toE u v) = u := by
  rw [toE_of h]; have h0 := onC_ne h; simp only [uc]; field_simp; ring

lemma vc_toE {u v : ℚ} (h : u ^ 3 + v ^ 3 = 9) : vc (toE u v) = v := by
  rw [toE_of h]; have h0 := onC_ne h; simp only [vc]; field_simp; ring

/-- Every affine point of `E` is `toE` of its coordinates on `C`. -/
lemma toE_uc_vc {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    toE (uc (.some x y h)) (vc (.some x y h)) = .some x y h := by
  have hC := uv_onC h
  simp only [uc, vc] at hC ⊢
  rw [toE_of hC]
  have hx := x_ne_zero h
  simp only [Affine.Point.some.injEq]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- Negation on `E` is the swap of the two cubes on `C`. -/
lemma uc_neg (Q : E.toAffine.Point) : uc (-Q) = vc Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; simp only [uc, vc, Affine.negY, E]; ring_nf

lemma vc_neg (Q : E.toAffine.Point) : vc (-Q) = uc Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; simp only [uc, vc, Affine.negY, E]; ring_nf

lemma Wpt_neg (Q : E.toAffine.Point) : Wpt (-Q) = Wpt Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have : Wpt (-(Affine.Point.some x y h)) = Nat.lcm (uc (-(Affine.Point.some x y h))).den
      (vc (-(Affine.Point.some x y h))).den := by rw [Affine.Point.neg_some]; rfl
    rw [this, uc_neg, vc_neg, Nat.lcm_comm]; rfl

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

/-- `W` is the least common denominator: `W ∣ d` iff `d u` and `d v` are integers. -/
lemma Wpt_dvd_iff {x y : ℚ} (h : E.toAffine.Nonsingular x y) {d : ℕ} (hd : d ≠ 0) :
    Wpt (.some x y h) ∣ d ↔ (∃ a : ℤ, uc (.some x y h) * d = a) ∧
      (∃ b : ℤ, vc (.some x y h) * d = b) := by
  show Nat.lcm _ _ ∣ d ↔ _
  rw [Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨mul_eq_of_den_dvd h1, mul_eq_of_den_dvd h2⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨den_dvd_of_mul_eq hd ha, den_dvd_of_mul_eq hd hb⟩

lemma toE_self {Q : E.toAffine.Point} (hQ : Q ≠ 0) : toE (uc Q) (vc Q) = Q := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact toE_uc_vc h

lemma onC_of {Q : E.toAffine.Point} (hQ : Q ≠ 0) : uc Q ^ 3 + vc Q ^ 3 = 9 := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact uv_onC h

lemma Wpt_dvd_iff' {Q : E.toAffine.Point} (hQ : Q ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    Wpt Q ∣ d ↔ (∃ a : ℤ, uc Q * d = a) ∧ (∃ b : ℤ, vc Q * d = b) := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact Wpt_dvd_iff h hd

/-! ### Lemma 1: the group of rational points -/

/-- **Lemma 1 of the paper** (`lem:group`): `C(ℚ) ≅ E(ℚ)` is infinite cyclic, generated by `P`:
every rational point is `n P` for a unique `n ∈ ℤ`. A computational fact: `E` is Cremona's curve
243a1 with Mordell–Weil group `ℤ`, generated by `(1, 0)` (LMFDB 243.a1); the paper's
`verify/certificate.gp` checks conductor `243`, trivial torsion, rank exactly `1` and saturation
of `(1, 0)`. The coordinate change itself is proved here (`uv_onC`, `toE_eq`, `toE_uc_vc`,
`uc_neg`). -/
def MordellWeil : Prop := ∀ Q : E.toAffine.Point, ∃! n : ℤ, Q = n • P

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

lemma natAbs_smul (m : ℤ) : m.natAbs • P = m • P ∨ m.natAbs • P = -(m • P) := by
  rcases Int.natAbs_eq m with hm | hm
  · left; conv_rhs => rw [hm]
    rw [natCast_zsmul]
  · right; conv_rhs => rw [hm]
    rw [neg_zsmul, natCast_zsmul, neg_neg]

lemma W_pos (hMW : MordellWeil) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ W n := by
  unfold W
  rcases h : n • P with _ | ⟨x, y, hxy⟩
  · exact absurd h (nsmul_ne_zero hMW hn)
  · exact Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _)

/-! ### Lemma 2: representations are positive multiples -/

/-- Unordered representations `N = x³ + y³`, `1 ≤ x ≤ y`. -/
def sumReps (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter fun p =>
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = N

/-- `r(N)`: the number of ways to write `N` as a sum of two positive cubes. -/
def r (N : ℕ) : ℕ := (sumReps N).card

/-- `n` is *positive*: both coordinates of `nP` on `C` are positive. -/
def IsPos (n : ℕ) : Prop := 1 ≤ n ∧ 0 < uc (n • P) ∧ 0 < vc (n • P)

lemma le_cube (a : ℕ) : a ≤ a ^ 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  · calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 3 := Nat.pow_le_pow_right h (by norm_num)

lemma mem_sumReps {N a b : ℕ} : (a, b) ∈ sumReps N ↔ 1 ≤ a ∧ a ≤ b ∧ a ^ 3 + b ^ 3 = N := by
  simp only [sumReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨ha, hab, h⟩
    have := le_cube a; have := le_cube b
    exact ⟨⟨by omega, by omega⟩, ha, hab, h⟩

lemma nat_of {w : ℚ} (hw : 0 < w) {k : ℤ} (hk : w = k) : ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = w := by
  refine ⟨k.toNat, ?_, ?_⟩
  · have : (0 : ℚ) < k := hk ▸ hw
    have : 0 < k := by exact_mod_cast this
    omega
  · have : (0 : ℚ) < k := hk ▸ hw
    have : 0 ≤ k := by exact_mod_cast this.le
    rw [hk]; exact_mod_cast Int.toNat_of_nonneg this

/-- **Lemma 2** (`lem:count`): `r(9d³) = #{j : W_{n_j} ∣ d}`, i.e. the number of positive `n`
with `W_n ∣ d`. -/
theorem count (hMW : MordellWeil) {d : ℕ} (hd : 1 ≤ d) :
    r (9 * d ^ 3) = {n : ℕ | IsPos n ∧ W n ∣ d}.ncard := by
  classical
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hd
  have onC : ∀ a b : ℕ, a ^ 3 + b ^ 3 = 9 * d ^ 3 → ((a : ℚ) / d) ^ 3 + ((b : ℚ) / d) ^ 3 = 9 := by
    intro a b h
    have : (a : ℚ) ^ 3 + (b : ℚ) ^ 3 = 9 * (d : ℚ) ^ 3 := by exact_mod_cast h
    field_simp; linear_combination this
  rw [r, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun ab _ => (decomp hMW (toE (ab.1 / d) (ab.2 / d))).natAbs) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hab', h⟩ := mem_sumReps.1 hab
    have hC := onC a b h
    have hQ := decomp_spec hMW (toE (a / d) (b / d))
    set m := decomp hMW (toE (a / d) (b / d))
    have hQ0 : toE ((a : ℚ) / d) ((b : ℚ) / d) ≠ 0 := by
      rw [toE_of hC]; exact Affine.Point.some_ne_zero _
    have hm0 : m ≠ 0 := by intro h0; rw [h0, zero_zsmul] at hQ; exact hQ0 hQ
    have hb : 1 ≤ b := le_trans ha hab'
    have hua : (0 : ℚ) < a / d := div_pos (by exact_mod_cast ha) hdpos
    have hvb : (0 : ℚ) < b / d := div_pos (by exact_mod_cast hb) hdpos
    have hu := uc_toE hC; have hv := vc_toE hC
    have hW : Wpt (toE ((a : ℚ) / d) ((b : ℚ) / d)) ∣ d := by
      rw [Wpt_dvd_iff' hQ0 (by omega), hu, hv]
      exact ⟨⟨a, by field_simp; norm_cast⟩, ⟨b, by field_simp; norm_cast⟩⟩
    rcases natAbs_smul m with h1 | h1
    · rw [← hQ] at h1
      refine ⟨⟨Int.natAbs_pos.2 hm0, ?_, ?_⟩, ?_⟩
      · rw [h1, hu]; exact hua
      · rw [h1, hv]; exact hvb
      · show Wpt _ ∣ d; rw [h1]; exact hW
    · rw [← hQ] at h1
      refine ⟨⟨Int.natAbs_pos.2 hm0, ?_, ?_⟩, ?_⟩
      · rw [h1, uc_neg, hv]; exact hvb
      · rw [h1, vc_neg, hu]; exact hua
      · show Wpt _ ∣ d; rw [h1, Wpt_neg]; exact hW
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab hab' he
    obtain ⟨ha, hle, h⟩ := mem_sumReps.1 hab
    obtain ⟨ha', hle', h'⟩ := mem_sumReps.1 hab'
    have hC := onC a b h; have hC' := onC a' b' h'
    have hQ := decomp_spec hMW (toE (a / d) (b / d))
    have hQ' := decomp_spec hMW (toE (a' / d) (b' / d))
    set m := decomp hMW (toE (a / d) (b / d))
    set m' := decomp hMW (toE (a' / d) (b' / d))
    have key : ∀ x y : ℕ, (x : ℚ) / d = y / d → x = y := by
      intro x y hxy; field_simp at hxy; exact_mod_cast hxy
    rcases Int.natAbs_eq_natAbs_iff.1 he with hm | hm
    · have hEq : toE ((a : ℚ) / d) (b / d) = toE ((a' : ℚ) / d) (b' / d) := by
        rw [hQ, hQ', hm]
      have e1 := congrArg uc hEq; have e2 := congrArg vc hEq
      rw [uc_toE hC, uc_toE hC'] at e1; rw [vc_toE hC, vc_toE hC'] at e2
      rw [key _ _ e1, key _ _ e2]
    · have hEq : toE ((a : ℚ) / d) (b / d) = -toE ((a' : ℚ) / d) (b' / d) := by
        rw [hQ, hQ', hm, neg_zsmul]
      have e1 := congrArg uc hEq; have e2 := congrArg vc hEq
      rw [uc_toE hC, uc_neg, vc_toE hC'] at e1; rw [vc_toE hC, vc_neg, uc_toE hC'] at e2
      have := key _ _ e1; have := key _ _ e2
      simp only [Prod.mk.injEq]; omega
  · rintro n ⟨⟨hn, hu, hv⟩, hW⟩
    have hQ0 := nsmul_ne_zero hMW hn
    have hC := onC_of hQ0
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := (Wpt_dvd_iff' hQ0 (by omega)).1 hW
    obtain ⟨a, ha, haA⟩ := nat_of (mul_pos hu hdpos) hA
    obtain ⟨b, hb, hbB⟩ := nat_of (mul_pos hv hdpos) hB
    have hua : uc (n • P) = a / d := by rw [haA]; field_simp
    have hvb : vc (n • P) = b / d := by rw [hbB]; field_simp
    have hsum : a ^ 3 + b ^ 3 = 9 * d ^ 3 := by
      have : (a : ℚ) ^ 3 + (b : ℚ) ^ 3 = 9 * (d : ℚ) ^ 3 := by
        rw [haA, hbB]; linear_combination (d : ℚ) ^ 3 * hC
      exact_mod_cast this
    rcases le_total a b with hle | hle
    · refine ⟨(a, b), by rw [Finset.mem_coe, mem_sumReps]; exact ⟨ha, hle, hsum⟩, ?_⟩
      have : toE ((a : ℚ) / d) ((b : ℚ) / d) = ((n : ℤ)) • P := by
        rw [← hua, ← hvb, toE_self hQ0, natCast_zsmul]
      simp only [this, decomp_eq hMW rfl, Int.natAbs_natCast]
    · refine ⟨(b, a), by rw [Finset.mem_coe, mem_sumReps]; exact ⟨hb, hle, by omega⟩, ?_⟩
      have hneg : -(n • P) ≠ 0 := neg_ne_zero.2 hQ0
      have : toE ((b : ℚ) / d) ((a : ℚ) / d) = (-(n : ℤ)) • P := by
        rw [show (b : ℚ) / d = uc (-(n • P)) by rw [uc_neg, hvb],
          show (a : ℚ) / d = vc (-(n • P)) by rw [vc_neg, hua], toE_self hneg, neg_zsmul,
          natCast_zsmul]
      simp only [this, decomp_eq hMW rfl, Int.natAbs_neg, Int.natAbs_natCast]

/-! ### Differences of two cubes (Section 6) -/

/-- Representations `N = x³ - y³` with `x > y ≥ 1`. -/
def diffReps (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter fun p =>
    1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + N

/-- `r⁻(N)`: the number of ways to write `N = x³ - y³` with `x > y > 0`. -/
def rm (N : ℕ) : ℕ := (diffReps N).card

/-- `n` is *mixed*: the coordinates of `nP` on `C` have opposite signs. -/
def IsMixed (n : ℕ) : Prop := 1 ≤ n ∧ uc (n • P) * vc (n • P) < 0

lemma mem_diffReps {N a b : ℕ} : (a, b) ∈ diffReps N ↔ 1 ≤ b ∧ b < a ∧ a ^ 3 = b ^ 3 + N := by
  simp only [diffReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hb, hab, h⟩
    have key : a ≤ N := by
      obtain ⟨c, rfl⟩ : ∃ c, a = b + 1 + c := ⟨a - b - 1, by omega⟩
      have e : (b + 1 + c) ^ 3 =
          b ^ 3 + (3 * b ^ 2 * (1 + c) + 3 * b * (1 + c) ^ 2 + (1 + c) ^ 3) := by
        ring
      have hN : N = 3 * b ^ 2 * (1 + c) + 3 * b * (1 + c) ^ 2 + (1 + c) ^ 3 := by omega
      have h1 : b ≤ 3 * b * (1 + c) ^ 2 := by
        have : 1 ≤ (1 + c) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have h2 := le_cube (1 + c)
      omega
    exact ⟨⟨by omega, by omega⟩, hb, hab, h⟩

/-- **Lemma 6** (`lem:dcount`): `r⁻(9d³) = #{n mixed : W_n ∣ d}`. -/
theorem dcount (hMW : MordellWeil) {d : ℕ} (hd : 1 ≤ d) :
    rm (9 * d ^ 3) = {n : ℕ | IsMixed n ∧ W n ∣ d}.ncard := by
  classical
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hd
  have onC : ∀ a b : ℕ, a ^ 3 = b ^ 3 + 9 * d ^ 3 →
      ((a : ℚ) / d) ^ 3 + (-(b : ℚ) / d) ^ 3 = 9 := by
    intro a b h
    have : (a : ℚ) ^ 3 = (b : ℚ) ^ 3 + 9 * (d : ℚ) ^ 3 := by exact_mod_cast h
    field_simp; linear_combination this
  rw [rm, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun ab _ => (decomp hMW (toE (ab.1 / d) (-ab.2 / d))).natAbs) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨hb, hba, h⟩ := mem_diffReps.1 hab
    have hC := onC a b h
    have hQ := decomp_spec hMW (toE (a / d) (-b / d))
    set m := decomp hMW (toE (a / d) (-b / d))
    have hQ0 : toE ((a : ℚ) / d) (-(b : ℚ) / d) ≠ 0 := by
      rw [toE_of hC]; exact Affine.Point.some_ne_zero _
    have hm0 : m ≠ 0 := by intro h0; rw [h0, zero_zsmul] at hQ; exact hQ0 hQ
    have hua : (0 : ℚ) < a / d := div_pos (by exact_mod_cast (by omega : 1 ≤ a)) hdpos
    have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast hb
    have hvb : -(b : ℚ) / d < 0 := div_neg_of_neg_of_pos (by linarith) hdpos
    have hu := uc_toE hC; have hv := vc_toE hC
    have hW : Wpt (toE ((a : ℚ) / d) (-(b : ℚ) / d)) ∣ d := by
      rw [Wpt_dvd_iff' hQ0 (by omega), hu, hv]
      exact ⟨⟨a, by field_simp; norm_cast⟩, ⟨-b, by field_simp; push_cast; ring⟩⟩
    have hprod : (a : ℚ) / d * (-(b : ℚ) / d) < 0 := mul_neg_of_pos_of_neg hua hvb
    rcases natAbs_smul m with h1 | h1
    · rw [← hQ] at h1
      refine ⟨⟨Int.natAbs_pos.2 hm0, ?_⟩, ?_⟩
      · rw [h1, hu, hv]; exact hprod
      · show Wpt _ ∣ d; rw [h1]; exact hW
    · rw [← hQ] at h1
      refine ⟨⟨Int.natAbs_pos.2 hm0, ?_⟩, ?_⟩
      · rw [h1, uc_neg, vc_neg, hu, hv, mul_comm]; exact hprod
      · show Wpt _ ∣ d; rw [h1, Wpt_neg]; exact hW
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab hab' he
    obtain ⟨hb, hba, h⟩ := mem_diffReps.1 hab
    obtain ⟨hb', hba', h'⟩ := mem_diffReps.1 hab'
    have hC := onC a b h; have hC' := onC a' b' h'
    have hQ := decomp_spec hMW (toE (a / d) (-b / d))
    have hQ' := decomp_spec hMW (toE (a' / d) (-b' / d))
    set m := decomp hMW (toE (a / d) (-b / d))
    set m' := decomp hMW (toE (a' / d) (-b' / d))
    rcases Int.natAbs_eq_natAbs_iff.1 he with hm | hm
    · have hEq : toE ((a : ℚ) / d) (-b / d) = toE ((a' : ℚ) / d) (-b' / d) := by
        rw [hQ, hQ', hm]
      have e1 := congrArg uc hEq; have e2 := congrArg vc hEq
      rw [uc_toE hC, uc_toE hC'] at e1; rw [vc_toE hC, vc_toE hC'] at e2
      field_simp at e1 e2
      have : a = a' := by exact_mod_cast e1
      have : b = b' := by exact_mod_cast (by linarith : (b : ℚ) = b')
      simp only [Prod.mk.injEq]; exact ⟨by assumption, by assumption⟩
    · have hEq : toE ((a : ℚ) / d) (-b / d) = -toE ((a' : ℚ) / d) (-b' / d) := by
        rw [hQ, hQ', hm, neg_zsmul]
      have e1 := congrArg uc hEq
      rw [uc_toE hC, uc_neg, vc_toE hC'] at e1
      field_simp at e1
      have : (1 : ℚ) ≤ b' := by exact_mod_cast hb'
      have : (0 : ℚ) ≤ a := by positivity
      linarith
  · rintro n ⟨⟨hn, hmix⟩, hW⟩
    have hQ0 := nsmul_ne_zero hMW hn
    have hC := onC_of hQ0
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := (Wpt_dvd_iff' hQ0 (by omega)).1 hW
    rcases lt_or_gt_of_ne (show uc (n • P) ≠ 0 by intro h0; rw [h0, zero_mul] at hmix; linarith)
      with hu | hu
    · -- `u < 0 < v`: the pair `(v d, -u d)` comes from `-(nP)`
      have hv : 0 < vc (n • P) := by
        by_contra hv; push Not at hv; nlinarith
      obtain ⟨a, ha, haB⟩ := nat_of (mul_pos hv hdpos) hB
      obtain ⟨b, hb, hbA⟩ := nat_of (w := -(uc (n • P) * d)) (by nlinarith)
        (k := -A) (by rw [hA]; push_cast; ring)
      have hva : vc (n • P) = a / d := by rw [haB]; field_simp
      have hub : uc (n • P) = -b / d := by rw [hbA]; field_simp
      have hrep : a ^ 3 = b ^ 3 + 9 * d ^ 3 := by
        have : (a : ℚ) ^ 3 = (b : ℚ) ^ 3 + 9 * (d : ℚ) ^ 3 := by
          rw [haB, hbA]; linear_combination (d : ℚ) ^ 3 * hC
        exact_mod_cast this
      have hba : b < a := by
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_left hle 3
        have : 0 < 9 * d ^ 3 := by positivity
        omega
      refine ⟨(a, b), by rw [Finset.mem_coe, mem_diffReps]; exact ⟨hb, hba, hrep⟩, ?_⟩
      have hneg : -(n • P) ≠ 0 := neg_ne_zero.2 hQ0
      have : toE ((a : ℚ) / d) (-(b : ℚ) / d) = (-(n : ℤ)) • P := by
        rw [show (a : ℚ) / d = uc (-(n • P)) by rw [uc_neg, hva],
          show -(b : ℚ) / d = vc (-(n • P)) by rw [vc_neg, hub], toE_self hneg, neg_zsmul,
          natCast_zsmul]
      simp only [this, decomp_eq hMW rfl, Int.natAbs_neg, Int.natAbs_natCast]
    · -- `v < 0 < u`: the pair `(u d, -v d)` comes from `nP`
      have hv : vc (n • P) < 0 := by
        by_contra hv; push Not at hv; nlinarith
      obtain ⟨a, ha, haA⟩ := nat_of (mul_pos hu hdpos) hA
      obtain ⟨b, hb, hbB⟩ := nat_of (w := -(vc (n • P) * d)) (by nlinarith)
        (k := -B) (by rw [hB]; push_cast; ring)
      have hua : uc (n • P) = a / d := by rw [haA]; field_simp
      have hvb : vc (n • P) = -b / d := by rw [hbB]; field_simp
      have hrep : a ^ 3 = b ^ 3 + 9 * d ^ 3 := by
        have : (a : ℚ) ^ 3 = (b : ℚ) ^ 3 + 9 * (d : ℚ) ^ 3 := by
          rw [haA, hbB]; linear_combination (d : ℚ) ^ 3 * hC
        exact_mod_cast this
      have hba : b < a := by
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_left hle 3
        have : 0 < 9 * d ^ 3 := by positivity
        omega
      refine ⟨(a, b), by rw [Finset.mem_coe, mem_diffReps]; exact ⟨hb, hba, hrep⟩, ?_⟩
      have : toE ((a : ℚ) / d) (-(b : ℚ) / d) = ((n : ℤ)) • P := by
        rw [← hua, ← hvb, toE_self hQ0, natCast_zsmul]
      simp only [this, decomp_eq hMW rfl, Int.natAbs_natCast]

/-! ### The first multiples: `2P` and `3P` -/

lemma two_P : (2 : ℕ) • P = .some 7 (-19) (E_ns (by norm_num)) := by
  have hy : (0 : ℚ) ≠ E.toAffine.negY 1 0 := by simp [Affine.negY, E]
  rw [two_nsmul]; unfold P
  rw [Affine.Point.add_self_of_Y_ne hy]
  have hl : E.toAffine.slope 1 1 0 0 = 3 := by
    rw [Affine.slope_of_Y_ne rfl hy]; simp [Affine.negY, E]
  simp only [Affine.Point.some.injEq, hl]
  norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, E]

lemma three_P : (3 : ℕ) • P = .some (73 / 36) (487 / 216) (E_ns (by norm_num)) := by
  rw [show (3 : ℕ) • P = (2 : ℕ) • P + P from succ_nsmul P 2, two_P]; unfold P
  have hx : (7 : ℚ) ≠ 1 := by norm_num
  rw [Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_X_ne hx]
  simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, E]; norm_num

lemma den_of {q : ℚ} {a : ℤ} {b : ℕ} (hb : 0 < b) (h : q = a / b)
    (hc : Nat.Coprime a.natAbs b) : q.den = b := by
  have := Rat.den_div_eq_of_coprime (a := a) (b := b) (by exact_mod_cast hb)
    (by simpa using hc)
  rw [h]; exact_mod_cast this

/-- `2P = (-17/7, 20/7)` on `C`: index `2` is mixed and `W_2 = 7`. -/
lemma uv_two : uc ((2 : ℕ) • P) = -17 / 7 ∧ vc ((2 : ℕ) • P) = 20 / 7 := by
  rw [two_P]; simp only [uc, vc]; norm_num

/-- `3P = (919/438, -271/438)` on `C`: index `3` is mixed and `W_3 = 438 = 2·3·73`. -/
lemma uv_three : uc ((3 : ℕ) • P) = 919 / 438 ∧ vc ((3 : ℕ) • P) = -271 / 438 := by
  rw [three_P]; simp only [uc, vc]; norm_num

lemma W_two : W 2 = 7 := by
  unfold W
  rw [two_P]
  show Nat.lcm (uc _).den (vc _).den = 7
  rw [← two_P, uv_two.1, uv_two.2,
    den_of (a := -17) (b := 7) (by norm_num) (by push_cast; ring) (by norm_num),
    den_of (a := 20) (b := 7) (by norm_num) (by push_cast; ring) (by norm_num)]
  norm_num

lemma W_three : W 3 = 438 := by
  unfold W
  rw [three_P]
  show Nat.lcm (uc _).den (vc _).den = 438
  rw [← three_P, uv_three.1, uv_three.2,
    den_of (a := 919) (b := 438) (by norm_num) (by push_cast; ring) (by norm_num),
    den_of (a := -271) (b := 438) (by norm_num) (by push_cast; ring) (by norm_num)]
  norm_num

lemma pos_one : IsPos 1 := by
  refine ⟨le_refl 1, ?_, ?_⟩ <;> simp [P, uc, vc]

lemma mixed_two : IsMixed 2 := ⟨by norm_num, by rw [uv_two.1, uv_two.2]; norm_num⟩

lemma mixed_three : IsMixed 3 := ⟨by norm_num, by rw [uv_three.1, uv_three.2]; norm_num⟩

lemma not_pos_of_mixed {n : ℕ} (h : IsMixed n) : ¬ IsPos n := by
  rintro ⟨-, hu, hv⟩; have := mul_pos hu hv; linarith [h.2]

/-- `9` is not the cube of a rational number. -/
lemma no_cube_nine {v : ℚ} (h : v ^ 3 = 9) : False := by
  have hd : v.den = 1 := by
    set n := v.num; set d : ℤ := (v.den : ℤ)
    have hd : 0 < d := by simp [d, v.den_pos]
    have hq : v = n / d := (Rat.num_div_den v).symm
    have hnd : IsCoprime n d := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast v.reduced
    have key : n ^ 3 = d * (9 * d ^ 2) := by
      rw [hq] at h
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp at h
      exact_mod_cast (by linear_combination h : (n : ℚ) ^ 3 = d * (9 * d ^ 2))
    have hu : IsUnit d := hnd.symm.pow_right.isUnit_of_dvd' (dvd_refl d) ⟨_, key⟩
    have : d = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h
      · exact h
      · omega
    simp only [d] at this; exact_mod_cast this
  have hv : ((v.num : ℚ)) = v := (Rat.den_eq_one_iff v).1 hd
  rw [← hv] at h
  have h' : v.num ^ 3 = 9 := by exact_mod_cast h
  generalize v.num = k at h'
  have h1 : 0 < k := by
    by_contra hh; push Not at hh; nlinarith [sq_nonneg k]
  have h2 : k < 3 := by
    by_contra hh; push Not at hh
    have := pow_le_pow_left₀ (by norm_num) hh 3; linarith
  interval_cases k <;> norm_num at h'

/-- Every index `n ≥ 1` is positive or mixed (`U_n³ + V_n³ = 9W_n³ > 0`, `9` not a cube). -/
theorem pos_or_mixed (hMW : MordellWeil) {n : ℕ} (hn : 1 ≤ n) : IsPos n ∨ IsMixed n := by
  have hC := onC_of (nsmul_ne_zero hMW hn)
  set u := uc (n • P); set v := vc (n • P)
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hC; exact no_cube_nine (v := v) (by linarith)
  have hv0 : v ≠ 0 := by intro h0; rw [h0] at hC; exact no_cube_nine (v := u) (by linarith)
  rcases lt_or_gt_of_ne hu0 with hu | hu <;> rcases lt_or_gt_of_ne hv0 with hv | hv
  · exfalso
    nlinarith [mul_pos (neg_pos.2 hu) (neg_pos.2 hu), mul_pos (neg_pos.2 hv) (neg_pos.2 hv)]
  · right; exact ⟨hn, mul_neg_of_neg_of_pos hu hv⟩
  · right; exact ⟨hn, mul_neg_of_pos_of_neg hu hv⟩
  · left; exact ⟨hn, hu, hv⟩

/-! ### Cited inputs: primitive divisors and infinitely many positive / mixed indices -/

/-- **Everest–Ingram–Stevens** (LMS J. Comput. Math. 12 (2009), 54–81, Theorem 1.2), for the
cube-free `m = 9` and the point `P = (2, 1)` of infinite order on `u³ + v³ = 9` (their
normalisation: identity `(-1 : 1 : 0)`, inverse the swap, `W_n` the third coordinate of `nP` in
lowest terms, which is `W n` here by `Wpt_dvd_iff`): for every `n > 1`, `W_n` has a primitive
divisor, hence a prime factor dividing no `W_m`, `1 ≤ m < n`. -/
def EIS : Prop :=
  ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ p ∣ W n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ W m

/-- **Lemma 4 of the paper** (`lem:positive`): there are infinitely many positive indices. The
paper's lemma, not a published theorem: its proof uses that `C(ℝ)` is a compact group (a circle)
in which the multiples of `P` accumulate, which is not in Mathlib. -/
def InfPositive : Prop := (Set.ofPred IsPos).Infinite

/-- **Lemma 7 of the paper** (`lem:mixed`): there are infinitely many mixed indices (same proof as
Lemma 4, near `2P`; not in Mathlib). -/
def InfMixed : Prop := (Set.ofPred IsMixed).Infinite

lemma coprime_lcm_range {p : ℕ} (f : ℕ → ℕ) (k : ℕ) (h : ∀ j < k, Nat.Coprime p (f j)) :
    Nat.Coprime p ((Finset.range k).lcm f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.lcm_insert]
    have h1 := h k (by omega)
    have h2 := ih (fun j hj => h j (by omega))
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right h1 h2)

lemma three_dvd_W3 : 3 ∣ W 3 := by rw [W_three]; norm_num

/-- The common core of Theorems 5 and 8: with `L = lcm(W_{n_0}, …, W_{n_{k-1}})` over the first `k`
indices of an infinite set `S`, exactly those `k` indices of `S` have `W_n ∣ 3^a L`, provided the
indices `n ≤ 3` beyond them are excluded by hand (`hsmall`). -/
lemma core (hEIS : EIS) {S : ℕ → Prop} (hinf : (Set.ofPred S).Infinite)
    (hS1 : ∀ n, S n → 1 ≤ n) {k a : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ n, S n → n ≤ 3 → Nat.nth S (k - 1) < n →
      ¬ W n ∣ 3 ^ a * (Finset.range k).lcm (fun j => W (Nat.nth S j))) :
    {n : ℕ | S n ∧ W n ∣ 3 ^ a * (Finset.range k).lcm (fun j => W (Nat.nth S j))}.ncard = k := by
  classical
  set L := (Finset.range k).lcm (fun j => W (Nat.nth S j))
  have hmono := Nat.nth_strictMono hinf
  have hset : {n : ℕ | S n ∧ W n ∣ 3 ^ a * L} = Nat.nth S '' Set.Iio k := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hn, hW⟩
      refine ⟨Nat.count S n, ?_, Nat.nth_count hn⟩
      by_contra hc
      push Not at hc
      have hlt : ∀ j < k, Nat.nth S j < n := by
        intro j hj
        rw [← Nat.nth_count hn]; exact hmono (by omega)
      rcases Nat.lt_or_ge 3 n with h3 | h3
      · obtain ⟨p, hp, hpW, hprim⟩ := hEIS n (by omega)
        have hp3 : p ≠ 3 := by
          rintro rfl; exact hprim 3 (by norm_num) h3 three_dvd_W3
        have hcopL : Nat.Coprime p L := coprime_lcm_range _ k fun j hj =>
          (Nat.Prime.coprime_iff_not_dvd hp).2
            (hprim _ (hS1 _ (Nat.nth_mem_of_infinite hinf j)) (hlt j hj))
        have hcop3 : Nat.Coprime p (3 ^ a) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_three).2 hp3)
        have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right hcop3 hcopL) (hpW.trans hW)
        exact hp.one_lt.ne' this
      · exact hsmall n hn h3 (hlt (k - 1) (by omega)) hW
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Nat.nth_mem_of_infinite hinf j, Dvd.dvd.mul_left ?_ _⟩
      exact Finset.dvd_lcm (Finset.mem_range.2 hj)
  rw [hset, Set.ncard_image_of_injective _ (Nat.nth_injective hinf),
    Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]

/-- `D_k = lcm(W_{n_1}, …, W_{n_k})` over the first `k` positive indices. -/
noncomputable def Dk (k : ℕ) : ℕ := (Finset.range k).lcm (fun j => W (Nat.nth IsPos j))

/-- `D'_k` over the first `k` mixed indices. -/
noncomputable def Dk' (k : ℕ) : ℕ := (Finset.range k).lcm (fun j => W (Nat.nth IsMixed j))

lemma lcm_pos {f : ℕ → ℕ} {k : ℕ} (h : ∀ j < k, 1 ≤ f j) : 1 ≤ (Finset.range k).lcm f := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨j, hj, hfj⟩ := h0
  have := h j (Finset.mem_range.1 hj); omega

lemma Dk_pos (hMW : MordellWeil) (hinf : InfPositive) (k : ℕ) : 1 ≤ Dk k :=
  lcm_pos fun j _ => W_pos hMW (Nat.nth_mem_of_infinite hinf j).1

lemma Dk'_pos (hMW : MordellWeil) (hinf : InfMixed) (k : ℕ) : 1 ≤ Dk' k :=
  lcm_pos fun j _ => W_pos hMW (Nat.nth_mem_of_infinite hinf j).1

/-- **Theorem 5** (`thm:explicit`): for `k ≥ 1` and `a ≥ 0`, `9 (3^a D_k)³` is a sum of two positive
cubes in exactly `k` ways. -/
theorem explicit (hMW : MordellWeil) (hEIS : EIS) (hinf : InfPositive) {k : ℕ} (hk : 1 ≤ k)
    (a : ℕ) : r (9 * (3 ^ a * Dk k) ^ 3) = k := by
  rw [count hMW (Nat.mul_pos (by positivity) (Dk_pos hMW hinf k))]
  apply core hEIS hinf (fun n hn => hn.1) hk
  intro n hn h3 hlt _
  have h1 := (Nat.nth_mem_of_infinite hinf (k - 1)).1
  interval_cases n <;>
    first
    | omega
    | exact not_pos_of_mixed mixed_two hn
    | exact not_pos_of_mixed mixed_three hn

lemma nth_mixed_zero : Nat.nth IsMixed 0 = 2 := by
  classical
  have h0 : ¬ IsMixed 0 := fun h => absurd h.1 (by norm_num)
  have h1 : ¬ IsMixed 1 := fun h => not_pos_of_mixed h pos_one
  have h : Nat.count IsMixed 2 = 0 := by
    rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]; simp [h0, h1]
  have := Nat.nth_count mixed_two
  rwa [h] at this

/-- **Theorem 8** (`thm:diff`): for `k ≥ 1` and `a ≥ 0`, `9 (3^a D'_k)³` is `x³ - y³` with
`x > y > 0` in exactly `k` ways. -/
theorem diff_explicit (hMW : MordellWeil) (hEIS : EIS) (hinf : InfMixed) {k : ℕ} (hk : 1 ≤ k)
    (a : ℕ) : rm (9 * (3 ^ a * Dk' k) ^ 3) = k := by
  rw [dcount hMW (Nat.mul_pos (by positivity) (Dk'_pos hMW hinf k))]
  apply core hEIS hinf (fun n hn => hn.1) hk
  intro n hn h3 hlt hW
  have hmono := Nat.nth_strictMono hinf
  have h2 : 2 ≤ Nat.nth IsMixed (k - 1) := by
    rw [← nth_mixed_zero]; exact hmono.monotone (Nat.zero_le _)
  have hn3 : n = 3 := by omega
  subst hn3
  have hk1 : k = 1 := by
    by_contra hne
    have : Nat.nth IsMixed 1 ≤ Nat.nth IsMixed (k - 1) := hmono.monotone (by omega)
    have : Nat.nth IsMixed 0 < Nat.nth IsMixed 1 := hmono (by norm_num)
    rw [nth_mixed_zero] at this
    omega
  subst hk1
  rw [W_three] at hW
  simp only [Finset.range_one, Finset.lcm_singleton, nth_mixed_zero, W_two] at hW
  have h73 : 73 ∣ 3 ^ a * 7 := (show 73 ∣ 438 by norm_num).trans (by simpa using hW)
  have hcop : Nat.Coprime 73 (3 ^ a * 7) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (by norm_num)
  have := Nat.Coprime.eq_one_of_dvd hcop h73
  norm_num at this

/-! ### Theorem 1 and its analogue for differences -/

theorem main (hMW : MordellWeil) (hEIS : EIS) (hinf : InfPositive) (k : ℕ) :
    {N : ℕ | 0 < N ∧ r N = k}.Infinite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 9 * i + 3) ?_ ?_
    · intro i j h; simp only at h; omega
    · intro i
      refine ⟨by omega, ?_⟩
      rw [r, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      obtain ⟨-, -, h⟩ := mem_sumReps.1 hxy
      have key : ∀ a b : ZMod 9, a ^ 3 + b ^ 3 ≠ 3 := by decide
      apply key x y
      have := congrArg (fun n : ℕ => (n : ZMod 9)) h
      push_cast at this
      rw [this, show (9 : ZMod 9) = 0 from rfl]; ring
  · refine Set.infinite_of_injective_forall_mem
      (f := fun a : ℕ => 9 * (3 ^ a * Dk k) ^ 3) ?_ ?_
    · intro a b h
      have hD := Dk_pos hMW hinf k
      simp only at h
      have h1 : (3 ^ a * Dk k) ^ 3 = (3 ^ b * Dk k) ^ 3 := by omega
      have h2 := Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h1
      have h3 := Nat.eq_of_mul_eq_mul_right (by omega) h2
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3
    · intro a
      refine ⟨?_, explicit hMW hEIS hinf hk a⟩
      have := Dk_pos hMW hinf k; positivity

theorem main_diff (hMW : MordellWeil) (hEIS : EIS) (hinf : InfMixed) (k : ℕ) :
    {N : ℕ | 0 < N ∧ rm N = k}.Infinite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 9 * i + 3) ?_ ?_
    · intro i j h; simp only at h; omega
    · intro i
      refine ⟨by omega, ?_⟩
      rw [rm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      obtain ⟨-, -, h⟩ := mem_diffReps.1 hxy
      have key : ∀ a b : ZMod 9, a ^ 3 ≠ b ^ 3 + 3 := by decide
      apply key x y
      have := congrArg (fun n : ℕ => (n : ZMod 9)) h
      push_cast at this
      rw [this, show (9 : ZMod 9) = 0 from rfl]; ring
  · refine Set.infinite_of_injective_forall_mem
      (f := fun a : ℕ => 9 * (3 ^ a * Dk' k) ^ 3) ?_ ?_
    · intro a b h
      have hD := Dk'_pos hMW hinf k
      simp only at h
      have h1 : (3 ^ a * Dk' k) ^ 3 = (3 ^ b * Dk' k) ^ 3 := by omega
      have h2 := Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h1
      have h3 := Nat.eq_of_mul_eq_mul_right (by omega) h2
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3
    · intro a
      refine ⟨?_, diff_explicit hMW hEIS hinf hk a⟩
      have := Dk'_pos hMW hinf k; positivity

end Taxicab
