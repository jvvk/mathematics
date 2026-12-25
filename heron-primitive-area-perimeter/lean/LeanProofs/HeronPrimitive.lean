import Mathlib

/-!
# Primitive Heron triangles with a common perimeter and area: the finite facts

Formalisation of the algebraic and finite statements of V. Jandhyala, *Primitive Heron triangles
with a common perimeter and area* (preprint v1, 25 December 2026; folder
`heron-primitive-area-perimeter`).

Proved here:
* `prop1_*`: the identities behind Proposition 1 (sums and products of the three rows, the
  closed form of the last two entries of `R₃`, and `∏ Lᵢ = tvb`);
* `remark1_identity`, `remark1_point`: the degree-eight identity of Remark 1 and the point
  `(4/3, 25/9)` on its quartic;
* `lemma2_sum`, `lemma2_prod`, `lemma2_SN`, `lemma2_const`: Lemma 2;
* `seed_*`: the seed of Section 4 (coprimality, the interval, the square condition, the five side
  gcds equal to `1155`, the axis gcds, the perimeter `P₀`, and that `1155²` divides the area);
* `cert_*`: the factorisations `Lᵢ = cᵢ pᵢ` of Section 5, the primes, and `M > 3 N₀`, `M > s₀`;
* `model`, `disc_Ec`: the curve model (1) of Section 6 and its discriminant.

Not formalised: the exact row counts of Section 5 (a divisor enumeration, certified by two
independent programs), the infinite order of the seed (PARI), and the proofs of Theorems 1-3 beyond
these facts, which use Green-Tao-Ziegler, Mordell-Weil and canonical heights.
-/

namespace HeronPrimitive

/-! ## Section 3 -/

section Prop1
variable (m n : ℤ)

/-- `t = m² - n²`. -/
def t : ℤ := m ^ 2 - n ^ 2
/-- `v = n(2m+n)`. -/
def v : ℤ := n * (2 * m + n)
/-- `b = t + v`. -/
def b : ℤ := t m n + v m n
/-- `w = m² + mn + n²`. -/
def w : ℤ := m ^ 2 + m * n + n ^ 2

theorem prop1_b : b m n = m * (m + 2 * n) := by unfold b t v; ring

theorem prop1_w : t m n ^ 2 + t m n * v m n + v m n ^ 2 = w m n ^ 2 := by unfold t v w; ring

/-- Row sums of `R₁` and `R₂` (doubled): `2v² + 2tb = 2t² + 2vb = 2w²`. -/
theorem prop1_sum12 :
    v m n ^ 2 + t m n * b m n = w m n ^ 2 ∧ t m n ^ 2 + v m n * b m n = w m n ^ 2 := by
  unfold b t v w; constructor <;> ring

/-- Row sum of `R₃` (doubled). -/
theorem prop1_sum3 :
    2 * t m n * v m n + m ^ 2 * (m - n) * (2 * m + n) + n * (m + n) * (m + 2 * n) ^ 2
      = 2 * w m n ^ 2 := by unfold t v w; ring

/-- Product of the last two entries of `R₃` (doubled): `tvb²`. -/
theorem prop1_prod3 :
    m ^ 2 * (m - n) * (2 * m + n) * (n * (m + n) * (m + 2 * n) ^ 2)
      = t m n * v m n * b m n ^ 2 := by unfold b t v; ring

/-- The last two entries of `R₃` (doubled) are `t² + v² ± (t - v) w`. -/
theorem prop1_R3_entries :
    m ^ 2 * (m - n) * (2 * m + n) = t m n ^ 2 + v m n ^ 2 + (t m n - v m n) * w m n ∧
    n * (m + n) * (m + 2 * n) ^ 2 = t m n ^ 2 + v m n ^ 2 - (t m n - v m n) * w m n := by
  unfold t v w; constructor <;> ring

/-- `∏ Lᵢ = tvb` for `L = (m-n, m+n, n, 2m+n, m, m+2n)` (Section 5). -/
theorem prop1_L : (m - n) * (m + n) * n * (2 * m + n) * m * (m + 2 * n) = t m n * v m n * b m n := by
  unfold b t v; ring

/-- The example `(m, n) = (2, 1)`. -/
theorem prop1_example : t 2 1 = 3 ∧ v 2 1 = 5 ∧ b 2 1 = 8 ∧ w 2 1 = 7 := by
  unfold b t v w; norm_num

/-- Remark 1: `4((w² - 4tv)² - tvb²/4)` factors. -/
theorem remark1_identity :
    4 * (w m n ^ 2 - 4 * t m n * v m n) ^ 2 - t m n * v m n * b m n ^ 2
      = (m ^ 2 - 2 * m * n - 2 * n ^ 2) ^ 2 * (m ^ 2 - 8 * m * n - 5 * n ^ 2)
        * (4 * m ^ 2 - 2 * m * n - 5 * n ^ 2) := by unfold b t v w; ring

end Prop1

theorem remark1_point :
    ((4 / 3 : ℚ) ^ 2 - 8 * (4 / 3) - 5) * (4 * (4 / 3) ^ 2 - 2 * (4 / 3) - 5) = (25 / 9) ^ 2 := by
  norm_num

/-- Remark 1 at `(m, n) = (4, 3)`: the fourth row `(924, 60, 385)` at `s = 1369`. -/
theorem remark1_example :
    w 4 3 ^ 2 = 1369 ∧ 4 * t 4 3 * v 4 3 = 924 ∧ 924 + 60 + 385 = (1369 : ℤ) ∧
    924 * 60 * 385 = (t 4 3 * v 4 3 * b 4 3 / 2) ^ 2 := by
  unfold b t v w; norm_num

/-! ## Section 4 -/

section Lemma2
variable (m n : ℤ)

def a₁ : ℤ := m + 19 * n
def b₁ : ℤ := 5 * m + 18 * n
def c₁ : ℤ := 50 * n - 3 * m
def d₁ : ℤ := 19 * m - 60 * n
/-- `S = 703703 mn`. -/
def S : ℤ := 703703 * m * n
/-- `N = 117100714500 mnabcd`. -/
def N : ℤ := 117100714500 * m * n * a₁ m n * b₁ m n * c₁ m n * d₁ m n

/-- The five rows of Lemma 2. -/
def row : Fin 5 → ℤ × ℤ × ℤ
  | 0 => (13167 * m * a₁ m n, 38500 * n * b₁ m n, 231 * c₁ m n * d₁ m n)
  | 1 => (1386 * m * b₁ m n, 36575 * n * d₁ m n, 2310 * a₁ m n * c₁ m n)
  | 2 => (3850 * m * c₁ m n, 13167 * n * d₁ m n, 2310 * a₁ m n * b₁ m n)
  | 3 => (456533 * m * n, 450 * a₁ m n * d₁ m n, 570 * b₁ m n * c₁ m n)
  | 4 => (69300 * m * n, 1155 * a₁ m n * d₁ m n, 1463 * b₁ m n * c₁ m n)

theorem lemma2_sum (i : Fin 5) :
    (row m n i).1 + (row m n i).2.1 + (row m n i).2.2 = S m n := by
  fin_cases i <;> simp only [row, S, a₁, b₁, c₁, d₁] <;> ring

theorem lemma2_prod (i : Fin 5) :
    (row m n i).1 * (row m n i).2.1 * (row m n i).2.2 = N m n := by
  fin_cases i <;> simp only [row, N, a₁, b₁, c₁, d₁] <;> ring

theorem lemma2_SN :
    S m n * N m n = (3379530 * m * n) ^ 2 * (7215 * a₁ m n * b₁ m n * c₁ m n * d₁ m n) := by
  unfold S N; ring

/-- Positivity of every entry on `60/19 < m/n < 50/3`, `n > 0`. -/
theorem lemma2_pos (hn : 0 < n) (h1 : 60 * n < 19 * m) (h2 : 3 * m < 50 * n) (i : Fin 5) :
    0 < (row m n i).1 ∧ 0 < (row m n i).2.1 ∧ 0 < (row m n i).2.2 := by
  have hm : 0 < m := by omega
  have ha : 0 < a₁ m n := by unfold a₁; omega
  have hb : 0 < b₁ m n := by unfold b₁; omega
  have hc : 0 < c₁ m n := by unfold c₁; omega
  have hd : 0 < d₁ m n := by unfold d₁; omega
  fin_cases i <;> simp only [row] <;> refine ⟨?_, ?_, ?_⟩ <;> positivity

end Lemma2

theorem lemma2_const : (703703 : ℤ) * 117100714500 = 3379530 ^ 2 * 7215 := by norm_num

/-- The seed. -/
def m₀ : ℤ := 55129906250269197309115
def n₀ : ℤ := 3552340753025002787691
def w₀ : ℤ := 1750729549625150227918999841558425242540553711950

theorem seed_coprime : Int.gcd m₀ n₀ = 1 := by unfold m₀ n₀; norm_num

theorem seed_interval : 60 * n₀ < 19 * m₀ ∧ 3 * m₀ < 50 * n₀ := by unfold m₀ n₀; norm_num

theorem seed_square :
    w₀ ^ 2 = 7215 * a₁ m₀ n₀ * b₁ m₀ n₀ * c₁ m₀ n₀ * d₁ m₀ n₀ := by
  unfold w₀ m₀ n₀ a₁ b₁ c₁ d₁; norm_num

/-- The gcd of the three sides `S - x, S - y, S - z` of row `i`. -/
def sideGcd (m n : ℤ) (i : Fin 5) : ℕ :=
  Int.gcd (Int.gcd (S m n - (row m n i).1) (S m n - (row m n i).2.1)) (S m n - (row m n i).2.2)

theorem seed_gcd (i : Fin 5) : sideGcd m₀ n₀ i = 1155 := by
  fin_cases i <;> simp only [sideGcd, row, S, a₁, b₁, c₁, d₁, m₀, n₀] <;> norm_num

theorem axis_gcd_10 :
    (sideGcd 1 0 0, sideGcd 1 0 1, sideGcd 1 0 2, sideGcd 1 0 3, sideGcd 1 0 4)
      = (13167, 6930, 11550, 8550, 21945) := by
  simp only [sideGcd, row, S, a₁, b₁, c₁, d₁]; norm_num

theorem axis_gcd_01 :
    (sideGcd 0 1 0, sideGcd 0 1 1, sideGcd 0 1 2, sideGcd 0 1 3, sideGcd 0 1 4)
      = (693000, 2194500, 790020, 513000, 1316700) := by
  simp only [sideGcd, row, S, a₁, b₁, c₁, d₁]; norm_num

theorem seed_perimeter : 2 * S m₀ n₀ = 1155 * 238637827161665011563091542896568300869901542218 := by
  unfold S m₀ n₀; norm_num

theorem seed_area_div : (1155 : ℤ) ^ 2 ∣ 3379530 * m₀ * n₀ * w₀ := by
  unfold m₀ n₀ w₀; norm_num

/-- Lemma 3: `m₀/n₀ ≡ -19` and `w₀ ≡ 0` modulo 31 and 71. -/
theorem seed_reduction :
    (m₀ + 19 * n₀) % 31 = 0 ∧ (m₀ + 19 * n₀) % 71 = 0 ∧ w₀ % 31 = 0 ∧ w₀ % 71 = 0 ∧
    n₀ % 31 ≠ 0 ∧ n₀ % 71 ≠ 0 := by
  unfold m₀ n₀ w₀; norm_num

/-! ## Section 5 -/

theorem cert_34_21 :
    (34 - 21, 34 + 21, 21, 2 * 34 + 21, 34, 34 + 2 * 21)
      = ((1 * 13 : ℤ), 5 * 11, 3 * 7, 1 * 89, 2 * 17, 4 * 19) ∧
    w 34 21 ^ 2 = 5340721 ∧
    (t 34 21 * v 34 21 * b 34 21 / 2) ^ 2 = 2980957015468832400 := by
  simp only [b, t, v, w]; norm_num

theorem cert_33_19 :
    (33 - 19, 33 + 19, 19, 2 * 33 + 19, 33, 33 + 2 * 19)
      = ((2 * 7 : ℤ), 4 * 13, 1 * 19, 5 * 17, 3 * 11, 1 * 71) ∧
    w 33 19 ^ 2 = 4313929 ∧
    (t 33 19 * v 33 19 * b 33 19 / 2) ^ 2 = 1897109495641760400 ∧
    2 * w 33 19 ^ 2 = 8627858 ∧
    2 ^ 3 * (t 33 19 * v 33 19 * b 33 19 / 2) ^ 2 = 15176875965134083200 := by
  simp only [b, t, v, w]; norm_num

theorem cert_primes :
    Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 71 ∧
    Nat.Prime 89 := by norm_num

theorem cert_M :
    (2980957015468832400 * 3 : ℕ) < 30 * 2 ^ 70 ∧ (1897109495641760400 * 3 : ℕ) < 30 * 2 ^ 70 ∧
    (15176875965134083200 * 3 : ℕ) < 30 * 2 ^ 70 ∧ (8627858 : ℕ) < 30 * 2 ^ 70 := by norm_num

/-! ## Section 6 -/

/-- The model (1): the triangle point `(X, Y)` lies on `E_c`, `c = xyz/s³`. -/
theorem model (x y z : ℚ) (hs : x + y + z ≠ 0) :
    let s := x + y + z
    let c := x * y * z / s ^ 3
    let X := -4 * (x * y + y * z + z * x) / s ^ 2
    let Y := 4 * (x - y) * (y - z) * (z - x) / s ^ 3
    Y ^ 2 = X ^ 3 + X ^ 2 - 72 * c * X - 64 * c - 432 * c ^ 2 := by
  intro s c X Y
  simp only [s, c, X, Y]
  field_simp
  ring

/-- The discriminant of `X³ + X² - 72cX - 64c - 432c²` is `256c(1 - 27c)³`. -/
theorem disc_Ec (c : ℚ) :
    let a₂ : ℚ := -72 * c
    let a₃ : ℚ := -64 * c - 432 * c ^ 2
    18 * a₂ * a₃ - 4 * a₃ + a₂ ^ 2 - 4 * a₂ ^ 3 - 27 * a₃ ^ 2 = 256 * c * (1 - 27 * c) ^ 3 := by
  intro a₂ a₃; simp only [a₂, a₃]; ring

end HeronPrimitive
