import Mathlib

/-!
# Cubic chains: the arithmetic of the dilation step

Lean companion to "Cubic chains and necklaces". The substitution induction lifts single or paired
residue classes modulo 8 to smaller instances. This file proves the facts the induction uses
about numbers:

* `lift_B`, `lift_GF_pair`, `lift_GF_seven`: edges of the smaller graphs map to edges of the
  parent, because `8 t^3 = (2 t)^3`;
* `child_bound`: every child upper bound `c u r = (u + 7 - r) / 8` is `u / 8` or `u / 8 + 1`;
* `child_balanced_B`, `child_balanced_G`, `child_balanced_H`: the two sides of every bipartite
  child differ in size by at most one;
* `residue_cover`: every index in `[8L, u)` is `8 z + r` with `L ≤ z < c u r` for a unique residue
  `r`;
* `deg_one_256_384`, `deg_one_343_384`, `deg_one_344_384`, `deg_one_256_472`: the low-degree
  vertices behind the sharp thresholds; `degreeOne_256`, `degreeOne_343`, `degreeOne_344` state them
  for every `n` in the ranges of Lemma 3 (membership, the neighbour, and no other neighbour);
* `residue_mem`: conversely every representation lies in `[8L, u)`.
-/

namespace CubicChains

/-- A positive cube. -/
def IsCube (s : ℕ) : Prop := ∃ t : ℕ, 0 < t ∧ t ^ 3 = s

/-- The child upper bound for residue `r`. -/
def c (u r : ℕ) : ℕ := (u + 7 - r) / 8

theorem cube_mul_eight {s : ℕ} (h : IsCube s) : IsCube (8 * s) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨2 * t, by omega, by ring⟩

/-- `B`-type children (tests `x + y + 1`), residues `r` and `7 - r`: the parent test is again
  `x + y + 1`. -/
theorem lift_B {x y r : ℕ} (hr : r ≤ 7) (h : IsCube (x + y + 1)) :
    IsCube ((8 * x + r) + (8 * y + (7 - r)) + 1) := by
  have : (8 * x + r) + (8 * y + (7 - r)) + 1 = 8 * (x + y + 1) := by omega
  rw [this]; exact cube_mul_eight h

/-- `G`/`F` parents (test `x + y + 2`) with a `B` child on residues `r` and `6 - r`. -/
theorem lift_GF_pair {x y r : ℕ} (hr : r ≤ 6) (h : IsCube (x + y + 1)) :
    IsCube ((8 * x + r) + (8 * y + (6 - r)) + 2) := by
  have : (8 * x + r) + (8 * y + (6 - r)) + 2 = 8 * (x + y + 1) := by omega
  rw [this]; exact cube_mul_eight h

/-- `G`/`F` parents with an `H` child on residue 3 (child test `x + y + 1`). -/
theorem lift_GF_three {x y : ℕ} (h : IsCube (x + y + 1)) :
    IsCube ((8 * x + 3) + (8 * y + 3) + 2) := by
  have : (8 * x + 3) + (8 * y + 3) + 2 = 8 * (x + y + 1) := by omega
  rw [this]; exact cube_mul_eight h

/-- `G`/`F` parents with a `G` child on residue 7 (child test `x + y + 2`). -/
theorem lift_GF_seven {x y : ℕ} (h : IsCube (x + y + 2)) :
    IsCube ((8 * x + 7) + (8 * y + 7) + 2) := by
  have : (8 * x + 7) + (8 * y + 7) + 2 = 8 * (x + y + 2) := by omega
  rw [this]; exact cube_mul_eight h

/-- `H` parents (test `x + y + 1`) with `B` children on residues `r` and `7 - r`. -/
theorem lift_H {x y r : ℕ} (hr : r ≤ 7) (h : IsCube (x + y + 1)) :
    IsCube ((8 * x + r) + (8 * y + (7 - r)) + 1) := lift_B hr h

/-- Every child bound is `u / 8` or `u / 8 + 1`. -/
theorem child_bound (u r : ℕ) (hr : r ≤ 7) : c u r = u / 8 ∨ c u r = u / 8 + 1 := by
  unfold c; omega

/-- Children are strictly smaller than the parent once `u ≥ 8`, and at least `L` when `u ≥ 8 L`. -/
theorem child_lt (u r : ℕ) (hr : r ≤ 7) (hu : 8 ≤ u) : c u r < u := by unfold c; omega

theorem child_ge (u r L : ℕ) (hr : r ≤ 7) (hu : 8 * L ≤ u) : L ≤ c u r := by unfold c; omega

/-- `B` parent with `m ∈ {n, n+1}`: the child `B (c m r) (c n (7 - r))` is balanced up to one. -/
theorem child_balanced_B (m n r : ℕ) (hr : r ≤ 7) (hmn : m = n ∨ m = n + 1) :
    c n (7 - r) ≤ c m r + 1 ∧ c m r ≤ c n (7 - r) + 1 := by
  unfold c; omega

/-- `G`/`F` parent: the child `B (c n r) (c n (6 - r))`, `r ≤ 2`, is balanced up to one. -/
theorem child_balanced_G (n r : ℕ) (hr : r ≤ 2) :
    c n (6 - r) ≤ c n r + 1 ∧ c n r ≤ c n (6 - r) + 1 := by
  unfold c; omega

/-- `H` parent: the child `B (c n r) (c n (7 - r))`, `r ≤ 3`, is balanced up to one. -/
theorem child_balanced_H (n r : ℕ) (hr : r ≤ 3) :
    c n (7 - r) ≤ c n r + 1 ∧ c n r ≤ c n (7 - r) + 1 := by
  unfold c; omega

/-- The residue classes cover `[8 L, u)` exactly once. -/
theorem residue_cover (L u x : ℕ) (hx : 8 * L ≤ x) (hxu : x < u) :
    ∃! p : ℕ × ℕ, p.2 ≤ 7 ∧ L ≤ p.1 ∧ p.1 < c u p.2 ∧ x = 8 * p.1 + p.2 := by
  refine ⟨(x / 8, x % 8), ⟨by omega, by omega, by unfold c; omega, by omega⟩, ?_⟩
  rintro ⟨z, r⟩ ⟨hr, -, -, rfl⟩
  simp only [Prod.mk.injEq]; omega

/-- Conversely, every representation `8 z + r` with `r ≤ 7` and `L ≤ z < c u r` lies in `[8 L,
  u)`. -/
theorem residue_mem (L u z r : ℕ) (hr : r ≤ 7) (hz : L ≤ z) (hzu : z < c u r) :
    8 * L ≤ 8 * z + r ∧ 8 * z + r < u := by
  unfold c at hzu; omega

/-- Decidable form of `IsCube` for small sums. -/
theorem isCube_iff_small {s : ℕ} (hs : s < 1000) :
    IsCube s ↔ ∃ t < 10, 0 < t ∧ t ^ 3 = s := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_, ht, rfl⟩
    by_contra h; push Not at h
    have : 10 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left h 3
    omega
  · rintro ⟨t, -, ht, h⟩; exact ⟨t, ht, h⟩

/-- In `1..n`, every `y ≠ v` with `v + y` a cube equals `w`: `v` has at most the one neighbour
  `w`. -/
def SoleNeighbour (n v w : ℕ) : Prop :=
  ∀ y, 1 ≤ y → y ≤ n → y ≠ v → IsCube (v + y) → y = w

/-- If `v` has no neighbour other than `w` in `1..n`, it has none in any shorter range `1..n'`. -/
theorem SoleNeighbour.mono {n n' v w : ℕ} (h : SoleNeighbour n v w) (hn : n' ≤ n) :
    SoleNeighbour n' v w :=
  fun y h1 h2 => h y h1 (h2.trans hn)

theorem soleNeighbour_of_check (n v w : ℕ) (hn : v + n < 1000)
    (h : ∀ t < 10, 0 < t → v < t ^ 3 → t ^ 3 - v ≤ n → t ^ 3 - v ≠ v → t ^ 3 - v = w) :
    SoleNeighbour n v w := by
  intro y hy1 hyn hyv hc
  obtain ⟨t, ht10, ht, hty⟩ := (isCube_iff_small (by omega)).1 hc
  have := h t ht10 ht (by omega) (by omega) (by omega)
  omega

/-- `v` lies in `1..n` and has exactly one neighbour there, namely `w`. -/
def DegreeOne (n v w : ℕ) : Prop :=
  1 ≤ v ∧ v ≤ n ∧ 1 ≤ w ∧ w ≤ n ∧ w ≠ v ∧ IsCube (v + w) ∧ SoleNeighbour n v w

theorem deg_one_256_384 : SoleNeighbour 384 256 87 :=
  soleNeighbour_of_check _ _ _ (by norm_num) (by decide)
theorem deg_one_343_384 : SoleNeighbour 384 343 169 :=
  soleNeighbour_of_check _ _ _ (by norm_num) (by decide)
theorem deg_one_344_384 : SoleNeighbour 384 344 168 :=
  soleNeighbour_of_check _ _ _ (by norm_num) (by decide)
theorem deg_one_256_472 : SoleNeighbour 472 256 87 :=
  soleNeighbour_of_check _ _ _ (by norm_num) (by decide)

/-- Lemma 3: for `256 ≤ n ≤ 472`, vertex 256 has degree one, its neighbour being 87 (`256 + 87 = 7
  ^ 3`). -/
theorem degreeOne_256 (n : ℕ) (h1 : 256 ≤ n) (h2 : n ≤ 472) : DegreeOne n 256 87 :=
  ⟨by norm_num, h1, by norm_num, by omega, by norm_num, ⟨7, by norm_num, by norm_num⟩,
    deg_one_256_472.mono h2⟩

/-- Lemma 3: for `344 ≤ n ≤ 384`, vertex 343 has degree one, its neighbour being 169 (`343 + 169 =
  8 ^ 3`). -/
theorem degreeOne_343 (n : ℕ) (h1 : 344 ≤ n) (h2 : n ≤ 384) : DegreeOne n 343 169 :=
  ⟨by norm_num, by omega, by norm_num, by omega, by norm_num, ⟨8, by norm_num, by norm_num⟩,
    deg_one_343_384.mono h2⟩

/-- Lemma 3: for `344 ≤ n ≤ 384`, vertex 344 has degree one, its neighbour being 168 (`344 + 168 =
  8 ^ 3`). -/
theorem degreeOne_344 (n : ℕ) (h1 : 344 ≤ n) (h2 : n ≤ 384) : DegreeOne n 344 168 :=
  ⟨by norm_num, h1, by norm_num, by omega, by norm_num, ⟨8, by norm_num, by norm_num⟩,
    deg_one_344_384.mono h2⟩

end CubicChains
