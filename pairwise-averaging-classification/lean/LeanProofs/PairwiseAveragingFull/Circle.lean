import LeanProofs.PairwiseAveragingFull.Basic

/-!
# Pairwise averaging: lists on `ℤ/n` and the reflection

For odd `n`, a list of length `n` with one singleton and pairs is a function `X : ZMod n → ℚ` with
`X (-p) = X p` (report, "A reversible path of averages"). For such a list and any `d`,

  `(L d X) p = X (p - d) + X (p + d)`

is reachable up to the factor `1/2` and a relabelling: average every `p` with `2d - p` at once.

Doubling `d` each time, `L_{2^{r-1}} ⋯ L_2 L_1 X p = ∑_{j < 2^r} X (p - (2^r - 1) + 2 j)`. When `2^r = 1` in
`ZMod n` the sum runs over whole circuits plus one visit to `p`, so it equals `X p` plus a constant.

**Reflection** (report, "One swap gives both subtraction and halving"). Apply `L_1`, exchange the output pairs at
`±1` and `±3`, then apply `L_2, …, L_{2^{r-1}}`. The exchange adds `L_1 (c E)` with `c = X 0 - X 4` and
`E = 1_{2} + 1_{-2} - 2·1_{0}`, so the result is `X + c E` plus a constant: the pair at `±2` gains `X 0 - X 4` and
the singleton becomes `2 X 4 - X 0`. The report's pair-coordinate maps `T, T⁻¹` are not needed separately: the
exchange is written directly on `ℤ/n`.
-/

namespace PairwiseAveragingFull

open Finset

variable {n : ℕ} [NeZero n]

/-- `(L d X) p = X (p - d) + X (p + d)`. -/
def L (d : ZMod n) (X : ZMod n → ℚ) : ZMod n → ℚ := fun p => X (p - d) + X (p + d)

/-- A list on `ℤ/n` symmetric about `0`. -/
def Symm (X : ZMod n → ℚ) : Prop := ∀ p, X (-p) = X p

theorem symm_L {X : ZMod n → ℚ} (hX : Symm X) (d : ZMod n) : Symm (L d X) := by
  intro p
  simp only [L]
  rw [show -p - d = -(p + d) by ring, show -p + d = -(p - d) by ring, hX, hX, add_comm]

/-- `L d` is available on symmetric lists. -/
theorem solvable_of_L {X : ZMod n → ℚ} (hX : Symm X) (d : ZMod n) (h : Solvable (L d X)) : Solvable X := by
  have hr := reachable_involution X (fun p => 2 * d - p) (fun p => by ring)
  refine solvable_of_reachable hr ?_
  have hY : (fun p => (X p + X (2 * d - p)) / 2) = (fun q => (1 / 2 : ℚ) * L d X q) ∘ Equiv.subRight d := by
    funext p
    simp only [Function.comp, Equiv.subRight_apply, L]
    rw [show 2 * d - p = -(p - d - d) by ring, hX, show p - d + d = p by ring]
    ring
  rw [hY, solvable_comp_iff, solvable_smul_iff (by norm_num)]
  exact h

/-- Apply `L d, L (2d), …, L (2^{r-1} d)` in turn. -/
def Ch : ZMod n → ℕ → (ZMod n → ℚ) → (ZMod n → ℚ)
  | _, 0, X => X
  | d, r + 1, X => Ch (2 * d) r (L d X)

theorem solvable_of_Ch {X : ZMod n → ℚ} (hX : Symm X) (d : ZMod n) (r : ℕ) (h : Solvable (Ch d r X)) :
    Solvable X := by
  induction r generalizing d X with
  | zero => exact h
  | succ r ih => exact solvable_of_L hX d (ih (symm_L hX d) (2 * d) h)

theorem sum_range_double (f : ℕ → ℚ) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem Ch_apply (d : ZMod n) (r : ℕ) (X : ZMod n → ℚ) (p : ZMod n) :
    Ch d r X p = ∑ j ∈ range (2 ^ r), X (p - ((2 : ZMod n) ^ r - 1) * d + 2 * (j : ZMod n) * d) := by
  induction r generalizing d X p with
  | zero => simp [Ch]
  | succ r ih =>
    rw [Ch, ih, pow_succ, mul_comm (2 ^ r) 2, sum_range_double]
    refine sum_congr rfl fun j _ => ?_
    simp only [L]
    push_cast
    congr 1 <;> congr 1 <;> ring

theorem sum_range_zmod (g : ZMod n → ℚ) : ∑ j ∈ range n, g (j : ZMod n) = ∑ q, g q := by
  refine sum_nbij' (fun j => (j : ZMod n)) (fun q => q.val) (fun _ _ => mem_univ _)
    (fun q _ => mem_range.mpr (ZMod.val_lt q)) (fun j hj => ?_) (fun q _ => ZMod.natCast_zmod_val q)
    (fun _ _ => rfl)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]

/-- When `2 ^ r = 1` in `ZMod n` (`n` odd), the chain returns the list up to a constant. -/
theorem Ch_cycle (hn : Odd n) {r : ℕ} (hr : (2 : ZMod n) ^ r = 1) (X : ZMod n → ℚ) :
    ∃ K : ℚ, ∀ p, Ch 1 r X p = X p + K := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hunit : IsUnit (2 : ZMod n) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    simpa [ZMod.coe_unitOfCoprime] using this
  -- `2 ^ r = n m + 1`
  have hmod : 2 ^ r % n = 1 % n := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast; exact hr
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : n ∣ 2 ^ r - 1 := (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  have h2r : 2 ^ r = n * m + 1 := by omega
  -- a full circuit sums to the total
  have hcirc : ∀ p : ZMod n, ∑ j ∈ range n, X (p + 2 * (j : ZMod n)) = ∑ q, X q := by
    intro p
    rw [sum_range_zmod (fun q => X (p + 2 * q))]
    have hinj : Function.Injective (fun q : ZMod n => p + 2 * q) := by
      intro a b hab
      exact hunit.mul_left_cancel (add_left_cancel hab)
    exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp hinj) X
  have hmul : ∀ (p : ZMod n) (m : ℕ), ∑ j ∈ range (n * m), X (p + 2 * (j : ZMod n)) = m * ∑ q, X q := by
    intro p m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, sum_range_add, ih, ← hcirc p]
      push_cast
      have : ∀ j : ℕ, X (p + 2 * ((n : ZMod n) * m + j)) = X (p + 2 * j) := by
        intro j; rw [ZMod.natCast_self]; ring_nf
      simp only [this]
      ring
  refine ⟨m * ∑ q, X q, fun p => ?_⟩
  rw [Ch_apply, hr, h2r, sum_range_succ]
  simp only [sub_self, zero_mul, sub_zero, mul_one]
  rw [hmul p m]
  push_cast
  rw [ZMod.natCast_self]
  simp only [zero_mul, mul_zero, add_zero]
  ring

/-- `E = 1_{2} + 1_{-2} - 2 · 1_{0}`. -/
def E (p : ZMod n) : ℚ := (if p = 2 then 1 else 0) + (if p = -2 then 1 else 0) - 2 * (if p = 0 then 1 else 0)

theorem symm_E : Symm (E (n := n)) := by
  intro p
  have h1 : (-p = 2) ↔ (p = -2) := neg_eq_iff_eq_neg
  have h2 : (-p = -2) ↔ (p = 2) := by rw [neg_eq_iff_eq_neg, neg_neg]
  have h3 : (-p = 0) ↔ (p = 0) := neg_eq_zero
  simp only [E, h1, h2, h3]
  ring

theorem zmod_ne (a b : ℤ) (hab : a ≠ b) (hlt : |a - b| < n) : (a : ZMod n) ≠ (b : ZMod n) := by
  rw [Ne, ZMod.intCast_eq_intCast_iff_dvd_sub]
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rwa [abs_sub_comm])
  omega

/-- The exchanged pairs `±1` and `±3`. -/
def πx : Equiv.Perm (ZMod n) := Equiv.swap 1 3 * Equiv.swap (-1) (-3)

/-- The exchange adds `L 1 (c E)`. -/
theorem L_swap (h7 : 7 ≤ n) {X : ZMod n → ℚ} (hX : Symm X) (p : ZMod n) :
    L 1 X (πx p) = L 1 (fun q => X q + (X 0 - X 4) * E q) p := by
  have hlt : ∀ a b : ℤ, a ≠ b → |a - b| ≤ 6 → (a : ZMod n) ≠ (b : ZMod n) := fun a b h1 h2 =>
    zmod_ne a b h1 (by omega)
  have n13 : (1 : ZMod n) ≠ 3 := by exact_mod_cast hlt 1 3 (by norm_num) (by norm_num)
  have n1m1 : (1 : ZMod n) ≠ -1 := by exact_mod_cast hlt 1 (-1) (by norm_num) (by norm_num)
  have n1m3 : (1 : ZMod n) ≠ -3 := by exact_mod_cast hlt 1 (-3) (by norm_num) (by norm_num)
  have n3m1 : (3 : ZMod n) ≠ -1 := by exact_mod_cast hlt 3 (-1) (by norm_num) (by norm_num)
  have n3m3 : (3 : ZMod n) ≠ -3 := by exact_mod_cast hlt 3 (-3) (by norm_num) (by norm_num)
  have nm1m3 : (-1 : ZMod n) ≠ -3 := by exact_mod_cast hlt (-1) (-3) (by norm_num) (by norm_num)
  have n02 : (0 : ZMod n) ≠ 2 := by exact_mod_cast hlt 0 2 (by norm_num) (by norm_num)
  have n0m2 : (0 : ZMod n) ≠ -2 := by exact_mod_cast hlt 0 (-2) (by norm_num) (by norm_num)
  have n2m2 : (2 : ZMod n) ≠ -2 := by exact_mod_cast hlt 2 (-2) (by norm_num) (by norm_num)
  have n42 : (4 : ZMod n) ≠ 2 := by exact_mod_cast hlt 4 2 (by norm_num) (by norm_num)
  have n4m2 : (4 : ZMod n) ≠ -2 := by exact_mod_cast hlt 4 (-2) (by norm_num) (by norm_num)
  have n40 : (4 : ZMod n) ≠ 0 := by exact_mod_cast hlt 4 0 (by norm_num) (by norm_num)
  have nm42 : (-4 : ZMod n) ≠ 2 := by exact_mod_cast hlt (-4) 2 (by norm_num) (by norm_num)
  have nm4m2 : (-4 : ZMod n) ≠ -2 := by exact_mod_cast hlt (-4) (-2) (by norm_num) (by norm_num)
  have nm40 : (-4 : ZMod n) ≠ 0 := by exact_mod_cast hlt (-4) 0 (by norm_num) (by norm_num)
  have E0 : E (0 : ZMod n) = -2 := by simp [E, n02, n0m2]
  have E2 : E (2 : ZMod n) = 1 := by simp [E, n2m2, Ne.symm n02]
  have Em2 : E (-2 : ZMod n) = 1 := by simp [E, Ne.symm n2m2, Ne.symm n0m2]
  have E4 : E (4 : ZMod n) = 0 := by simp [E, n42, n4m2, n40]
  have Em4 : E (-4 : ZMod n) = 0 := by simp [E, nm42, nm4m2, nm40]
  have X4 : X (-4) = X 4 := hX 4
  have X2 : X (-2) = X 2 := hX 2
  simp only [L, πx, Equiv.Perm.mul_apply]
  by_cases h1 : p = 1
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne n1m1 n1m3, Equiv.swap_apply_left]
    norm_num
    rw [E0, E2]; ring
  by_cases h3 : p = 3
  · subst h3
    rw [Equiv.swap_apply_of_ne_of_ne n3m1 n3m3, Equiv.swap_apply_right]
    norm_num
    rw [E2, E4]; ring
  by_cases hm1 : p = -1
  · subst hm1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm n1m3) (Ne.symm n3m3)]
    norm_num
    rw [Em2, E0, X4, X2]; ring
  by_cases hm3 : p = -3
  · subst hm3
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm n1m1) (Ne.symm n3m1)]
    norm_num
    rw [Em4, Em2, X4, X2]; ring
  rw [Equiv.swap_apply_of_ne_of_ne hm1 hm3, Equiv.swap_apply_of_ne_of_ne h1 h3]
  have e1 : E (p - 1) = 0 := by
    have a1 : p - 1 ≠ 2 := fun h => h3 (by linear_combination h)
    have a2 : p - 1 ≠ -2 := fun h => hm1 (by linear_combination h)
    have a3 : p - 1 ≠ 0 := fun h => h1 (by linear_combination h)
    simp [E, a1, a2, a3]
  have e2 : E (p + 1) = 0 := by
    have a1 : p + 1 ≠ 2 := fun h => h1 (by linear_combination h)
    have a2 : p + 1 ≠ -2 := fun h => hm3 (by linear_combination h)
    have a3 : p + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
    simp [E, a1, a2, a3]
  rw [e1, e2]; ring

/-- **Reflection on `ℤ/n`** (`n` odd, `n ≥ 7`): the pair at `±2` gains `X 0 - X 4`, the singleton becomes
`2 X 4 - X 0`. -/
theorem solvable_of_reflect (hn : Odd n) (h7 : 7 ≤ n) {X : ZMod n → ℚ} (hX : Symm X)
    (h : Solvable (fun q => X q + (X 0 - X 4) * E q)) : Solvable X := by
  set Z : ZMod n → ℚ := fun q => X q + (X 0 - X 4) * E q with hZ
  have hZs : Symm Z := by
    intro p; simp only [hZ, hX p, symm_E p]
  -- an exponent with `2 ^ r = 1`
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hr : (2 : ZMod n) ^ (Nat.totient n) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at this; exact this
  have hr0 : Nat.totient n ≠ 0 := by
    rw [Ne, Nat.totient_eq_zero]; exact NeZero.ne n
  obtain ⟨r, hr'⟩ : ∃ r, Nat.totient n = r + 1 := Nat.exists_eq_succ_of_ne_zero hr0
  obtain ⟨K, hK⟩ := Ch_cycle hn hr Z
  have h1 : Solvable (Ch 1 (Nat.totient n) Z) := by
    have : Ch 1 (Nat.totient n) Z = fun p => Z p + K := funext hK
    rw [this, solvable_add_const_iff]; exact h
  rw [hr'] at h1
  have h2 : Solvable (L 1 Z) := solvable_of_Ch (symm_L hZs 1) 2 r (by simpa [Ch] using h1)
  have h3 : L 1 Z = L 1 X ∘ πx := by
    funext p; exact (L_swap h7 hX p).symm
  rw [h3, solvable_comp_iff] at h2
  exact solvable_of_L hX 1 h2

end PairwiseAveragingFull
