import Mathlib

/-!
# Right triangles with equal area plus perimeter: the polynomial collision family

Work folder `right-triangle-area-plus-perimeter`, LEDGER item 8. For a right triangle with legs a, b and
hypotenuse c, the inradius r = (a + b - c)/2 and semiperimeter s = (a + b + c)/2 satisfy area = rs, so
area + perimeter = s(r + 2). The shape (m, n) at scale g has s = g m (m + n) and r = g n (m - n).
For any (C, d) put N = Cd and p = (N + C)(N - 3) + 2: the triangle (s, r) = (pC, pd) and the shape (N - 2, 1) at
scale N + C have the same value (N + C)(N - 1)(N - 2)p.
-/

namespace RightTriangleAP

/-- Twice the area equals (a + b - c)(a + b + c)/2, i.e. area = r s. -/
theorem area_eq_rs {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    4 * (a * b) = 2 * ((a + b - c) * (a + b + c)) := by
  linear_combination (-2) * h

/-- Shape (m, n), scale g: legs g(m² - n²), 2gmn, hypotenuse g(m² + n²); then 2s = 2gm(m+n), 2r = 2gn(m-n). -/
theorem shape (g m n : ℤ) :
    let a := g * (m ^ 2 - n ^ 2); let b := g * (2 * m * n); let c := g * (m ^ 2 + n ^ 2)
    a ^ 2 + b ^ 2 = c ^ 2 ∧ a + b + c = 2 * (g * m * (m + n)) ∧ a + b - c = 2 * (g * n * (m - n)) := by
  intro a b c
  refine ⟨by ring, by ring, by ring⟩

/-- The collision: value s(r + 2) of (pC, pd) equals that of the shape (N - 2, 1) at scale N + C. -/
theorem collision (C d : ℤ) :
    let N := C * d; let p := (N + C) * (N - 3) + 2
    (p * C) * (p * d + 2) =
        ((N + C) * (N - 2) * ((N - 2) + 1)) * ((N + C) * 1 * ((N - 2) - 1) + 2) ∧
      (p * C) * (p * d + 2) = (N + C) * (N - 1) * (N - 2) * p := by
  intro N p
  constructor <;> ring

end RightTriangleAP

/-!
# Right triangles with a given area plus perimeter: the family of Theorem 2

Paper `right-triangle-area-plus-perimeter`, Section 3. For k = j + 1 (j a natural number) put N = 6k², g = N + 6k,
m = N - 2 and p = g(N - 3) + 2. The triangle p·(3k, 4k, 5k) and the triangle g·(m² - 1, 2m, m² + 1) (shape (m, 1)
at scale g) are integer right triangles with the same area plus perimeter
A_k = (6k² + 6k)(6k² - 1)(6k² - 2)((6k² + 6k)(6k² - 3) + 2), and different hypotenuses. Moreover A_k is strictly
increasing and A_k < 7776 (k + 1)^10, which gives the count (X/7776)^(1/10) - 2 of Theorem 2.

Area plus perimeter is stated doubled, as ab + 2(a + b + c) = 2V, to stay in the integers. Each positivity step
rewrites a difference as an explicit polynomial in j with positive coefficients (`ring`) and closes with
`positivity`.
-/

namespace RightTriangleAPFamily

/-- The value A_k of Theorem 2. -/
def A (k : ℤ) : ℤ :=
  (6 * k ^ 2 + 6 * k) * (6 * k ^ 2 - 1) * (6 * k ^ 2 - 2) * ((6 * k ^ 2 + 6 * k) * (6 * k ^ 2 - 3) + 2)

/-- An integer right triangle with legs a, b, hypotenuse c, and area plus perimeter V. -/
def RT (a b c V : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b + 2 * (a + b + c) = 2 * V

def kk (j : ℕ) : ℤ := (j : ℤ) + 1
def NN (j : ℕ) : ℤ := 6 * kk j ^ 2
def gg (j : ℕ) : ℤ := NN j + 6 * kk j
def mm (j : ℕ) : ℤ := NN j - 2
def pp (j : ℕ) : ℤ := gg j * (NN j - 3) + 2

lemma p_eq (j : ℕ) :
    pp j = 36 * (j : ℤ) ^ 4 + 180 * (j : ℤ) ^ 3 + 306 * (j : ℤ) ^ 2 + 198 * (j : ℤ) + 38 := by
  unfold pp gg NN kk; ring

lemma g_eq (j : ℕ) : gg j = 6 * (j : ℤ) ^ 2 + 18 * (j : ℤ) + 12 := by
  unfold gg NN kk; ring

lemma m_eq (j : ℕ) : mm j = 6 * (j : ℤ) ^ 2 + 12 * (j : ℤ) + 4 := by
  unfold mm NN kk; ring

lemma msq_eq (j : ℕ) :
    mm j ^ 2 - 1 = 36 * (j : ℤ) ^ 4 + 144 * (j : ℤ) ^ 3 + 192 * (j : ℤ) ^ 2 + 96 * (j : ℤ) + 15 := by
  unfold mm NN kk; ring

/-- Theorem 2, one member: two different integer right triangles with value A_k. -/
theorem two_triangles (j : ℕ) :
    RT (3 * kk j * pp j) (4 * kk j * pp j) (5 * kk j * pp j) (A (kk j)) ∧
    RT (gg j * (mm j ^ 2 - 1)) (gg j * (2 * mm j)) (gg j * (mm j ^ 2 + 1)) (A (kk j)) ∧
    5 * kk j * pp j < gg j * (mm j ^ 2 + 1) := by
  have hk : 0 < kk j := by unfold kk; positivity
  have hp : 0 < pp j := by rw [p_eq]; positivity
  have hg : 0 < gg j := by rw [g_eq]; positivity
  have hm : 0 < mm j := by rw [m_eq]; positivity
  have hm2 : 0 < mm j ^ 2 - 1 := by rw [msq_eq]; positivity
  have hhyp : gg j * (mm j ^ 2 + 1) - 5 * kk j * pp j =
      216 * (j : ℤ) ^ 6 + 1332 * (j : ℤ) ^ 5 + 3096 * (j : ℤ) ^ 4 + 3330 * (j : ℤ) ^ 3 +
        1614 * (j : ℤ) ^ 2 + 278 * (j : ℤ) + 14 := by
    unfold pp gg mm NN kk; ring
  have hpos : (0 : ℤ) < 216 * (j : ℤ) ^ 6 + 1332 * (j : ℤ) ^ 5 + 3096 * (j : ℤ) ^ 4 +
      3330 * (j : ℤ) ^ 3 + 1614 * (j : ℤ) ^ 2 + 278 * (j : ℤ) + 14 := by positivity
  refine ⟨⟨by positivity, by positivity, by positivity, by ring, ?_⟩,
    ⟨by positivity, by positivity, by positivity, by ring, ?_⟩, by linarith⟩
  · unfold A pp gg NN; ring
  · unfold A gg mm NN; ring

/-- A_k is strictly increasing in k = j + 1. -/
theorem A_strictMono : StrictMono (fun j : ℕ => A (kk j)) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h : A (kk (j + 1)) - A (kk j) =
      77760 * (j : ℤ) ^ 9 + 1189728 * (j : ℤ) ^ 8 + 8211456 * (j : ℤ) ^ 7 + 33530112 * (j : ℤ) ^ 6 +
        89129808 * (j : ℤ) ^ 5 + 159614712 * (j : ℤ) ^ 4 + 192110400 * (j : ℤ) ^ 3 +
        149487120 * (j : ℤ) ^ 2 + 68081736 * (j : ℤ) + 13798608 := by
    unfold A kk; push_cast; ring
  have : (0 : ℤ) < 77760 * (j : ℤ) ^ 9 + 1189728 * (j : ℤ) ^ 8 + 8211456 * (j : ℤ) ^ 7 +
      33530112 * (j : ℤ) ^ 6 + 89129808 * (j : ℤ) ^ 5 + 159614712 * (j : ℤ) ^ 4 +
      192110400 * (j : ℤ) ^ 3 + 149487120 * (j : ℤ) ^ 2 + 68081736 * (j : ℤ) + 13798608 := by
    positivity
  show A (kk j) < A (kk (j + 1))
  linarith

/-- The size bound A_k < 7776 (k + 1)^10. -/
theorem A_lt (j : ℕ) : A (kk j) < 7776 * (kk j + 1) ^ 10 := by
  have h : 7776 * (kk j + 1) ^ 10 - A (kk j) =
      62208 * (j : ℤ) ^ 9 + 909792 * (j : ℤ) ^ 8 + 5987520 * (j : ℤ) ^ 7 + 23301864 * (j : ℤ) ^ 6 +
        59137776 * (j : ℤ) ^ 5 + 101507904 * (j : ℤ) ^ 4 + 117784584 * (j : ℤ) ^ 3 +
        89009472 * (j : ℤ) ^ 2 + 39702672 * (j : ℤ) + 7953504 := by
    unfold A kk; ring
  have : (0 : ℤ) < 62208 * (j : ℤ) ^ 9 + 909792 * (j : ℤ) ^ 8 + 5987520 * (j : ℤ) ^ 7 +
      23301864 * (j : ℤ) ^ 6 + 59137776 * (j : ℤ) ^ 5 + 101507904 * (j : ℤ) ^ 4 +
      117784584 * (j : ℤ) ^ 3 + 89009472 * (j : ℤ) ^ 2 + 39702672 * (j : ℤ) + 7953504 := by
    positivity
  linarith

/-- Theorem 2 in the form used for the count: if 7776 (k + 1)^10 ≤ X then A_k ≤ X and A_k has two
different triangles. -/
theorem count_step (j : ℕ) (X : ℤ) (hX : 7776 * (kk j + 1) ^ 10 ≤ X) :
    A (kk j) ≤ X ∧
    RT (3 * kk j * pp j) (4 * kk j * pp j) (5 * kk j * pp j) (A (kk j)) ∧
    RT (gg j * (mm j ^ 2 - 1)) (gg j * (2 * mm j)) (gg j * (mm j ^ 2 + 1)) (A (kk j)) ∧
    5 * kk j * pp j < gg j * (mm j ^ 2 + 1) :=
  ⟨(A_lt j).le.trans hX, two_triangles j⟩

end RightTriangleAPFamily
