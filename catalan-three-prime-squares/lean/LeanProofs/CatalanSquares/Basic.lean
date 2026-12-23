/-
Catalan's three-prime-squares problem (Dickson, History II, p. 266): the elementary layer.

Paper: "Almost-prime points on Catalan's spheres x² + y² + z² = 3m²" (draft, 2026-12-23).
Work folder: ~/writing/sources/dickson-catalan-three-prime-squares.

Formalised here (the analytic core, the Ramanujan bound, Poisson summation and the sieve, is not):
* `catalan_fails_one`, `catalan_fails_three`: the literal statement fails at m = 1 and m = 3.
* `quat_coords_identity`: the quaternion parametrisation a ↦ a(i+j+k)ā, as an identity of
  polynomials, x² + y² + z² = 3 N(a)².
* `coords_mod_thirty`: a ≡ 1 (mod 30) ⇒ x ≡ y ≡ z ≡ 1 (mod 30).
* `odd_of_sum_three_sq`: 3m² = x² + y² + z² with m odd forces x, y, z odd.
* `three_dvd_of_three_dvd`: if 3 ∤ m then 3 ∤ xyz.
* `two_sq_ne_three_sq`: y² + z² = 3n² only for y = z = n = 0 (3-adic descent); hence
  `coords_ne_zero`: x(h) y(h) z(h) ≠ 0 for every nonzero integer vector h (Lemma 1, route 4).
* `not_sum_two_sq_of_val_one`: a prime ℓ ≡ 3 (mod 4) dividing N exactly once makes N not a sum of
  two squares (the obstruction behind "no finite list of primes suffices").
-/
import Mathlib

namespace CatalanSquares

/-! ### The literal statement fails at m = 1 and m = 3 -/

/-- A prime other than 2 and 3 is at least 5. -/
lemma five_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have h2' := hp.two_le
  by_contra h
  interval_cases p <;> simp_all <;> norm_num at hp

/-- Three squares of primes other than 2 and 3 sum to at least 75. -/
lemma seventyfive_le {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
    75 ≤ p ^ 2 + q ^ 2 + r ^ 2 := by
  have := five_le_of_prime hp hp2 hp3
  have := five_le_of_prime hq hq2 hq3
  have := five_le_of_prime hr hr2 hr3
  nlinarith

/-- Catalan's statement fails for m = 1. -/
theorem catalan_fails_one : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p ≠ 2 ∧ p ≠ 3 ∧ q ≠ 2 ∧ q ≠ 3 ∧ r ≠ 2 ∧ r ≠ 3 ∧ p ^ 2 + q ^ 2 + r ^ 2 = 3 * 1 ^ 2 := by
  rintro ⟨p, q, r, hp, hq, hr, h1, h2, h3, h4, h5, h6, h⟩
  have := seventyfive_le hp hq hr h1 h2 h3 h4 h5 h6
  omega

/-- Catalan's statement fails for m = 3. -/
theorem catalan_fails_three : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p ≠ 2 ∧ p ≠ 3 ∧ q ≠ 2 ∧ q ≠ 3 ∧ r ≠ 2 ∧ r ≠ 3 ∧ p ^ 2 + q ^ 2 + r ^ 2 = 3 * 3 ^ 2 := by
  rintro ⟨p, q, r, hp, hq, hr, h1, h2, h3, h4, h5, h6, h⟩
  have := seventyfive_le hp hq hr h1 h2 h3 h4 h5 h6
  omega

/-! ### The quaternion parametrisation

For a = a₀ + a₁i + a₂j + a₃k and v = i + j + k, a v ā = x i + y j + z k with the forms below. -/

/-- First coordinate of a(i+j+k)ā. -/
def qx (a₀ a₁ a₂ a₃ : ℤ) : ℤ :=
  a₀ ^ 2 + a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 + 2 * (a₁ * a₂ - a₀ * a₃) + 2 * (a₁ * a₃ + a₀ * a₂)

/-- Second coordinate of a(i+j+k)ā. -/
def qy (a₀ a₁ a₂ a₃ : ℤ) : ℤ :=
  a₀ ^ 2 - a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 + 2 * (a₁ * a₂ + a₀ * a₃) + 2 * (a₂ * a₃ - a₀ * a₁)

/-- Third coordinate of a(i+j+k)ā. -/
def qz (a₀ a₁ a₂ a₃ : ℤ) : ℤ :=
  a₀ ^ 2 - a₁ ^ 2 - a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₃ - a₀ * a₂) + 2 * (a₂ * a₃ + a₀ * a₁)

/-- The forms agree with quaternion conjugation in Mathlib's `ℍ[ℤ]`. -/
theorem quat_coords_eq (a₀ a₁ a₂ a₃ : ℤ) :
    (⟨a₀, a₁, a₂, a₃⟩ : Quaternion ℤ) * ⟨0, 1, 1, 1⟩ * star (⟨a₀, a₁, a₂, a₃⟩ : Quaternion ℤ) =
      ⟨0, qx a₀ a₁ a₂ a₃, qy a₀ a₁ a₂ a₃, qz a₀ a₁ a₂ a₃⟩ := by
  ext <;> simp [qx, qy, qz] <;> ring

/-- Norms multiply: x² + y² + z² = 3 N(a)². -/
theorem quat_coords_identity (a₀ a₁ a₂ a₃ : ℤ) :
    qx a₀ a₁ a₂ a₃ ^ 2 + qy a₀ a₁ a₂ a₃ ^ 2 + qz a₀ a₁ a₂ a₃ ^ 2 =
      3 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) ^ 2 := by
  simp only [qx, qy, qz]; ring

/-- If a ≡ 1 (mod 30) coordinatewise then every coordinate of a v ā is ≡ 1 (mod 30). -/
theorem coords_mod_thirty (c₀ c₁ c₂ c₃ : ℤ) :
    qx (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃) ≡ 1 [ZMOD 30] ∧
    qy (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃) ≡ 1 [ZMOD 30] ∧
    qz (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃) ≡ 1 [ZMOD 30] := by
  have h30 : (30 : ZMod 30) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · have key := (ZMod.intCast_eq_intCast_iff (qx (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃)) 1 30)
    have key' := (ZMod.intCast_eq_intCast_iff (qy (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃)) 1 30)
    have key'' := (ZMod.intCast_eq_intCast_iff (qz (1 + 30 * c₀) (30 * c₁) (30 * c₂) (30 * c₃)) 1 30)
    simp only [Nat.cast_ofNat] at key key' key''
    first
      | refine key.mp ?_
      | refine key'.mp ?_
      | refine key''.mp ?_
    simp only [qx, qy, qz]
    push_cast
    rw [h30]
    ring

/-! ### Parity and divisibility by 3 -/

/-- If 3m² = x² + y² + z² with m odd, then x, y, z are odd (squares mod 8 are 0, 1, 4). -/
theorem odd_of_sum_three_sq {x y z m : ℤ} (hm : Odd m) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * m ^ 2) :
    Odd x ∧ Odd y ∧ Odd z := by
  have h8 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((3 * m ^ 2 : ℤ) : ZMod 8) := by rw [h]
  push_cast at h8
  obtain ⟨k, rfl⟩ := hm
  have key : ∀ a b c d : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 = 3 * (2 * d + 1) ^ 2 →
      (a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1) := by decide
  obtain ⟨hx, hy, hz⟩ := key (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) (k : ZMod 8) (by push_cast at h8 ⊢; exact h8)
  have ex := ZMod.val_intCast (n := 8) x
  have ey := ZMod.val_intCast (n := 8) y
  have ez := ZMod.val_intCast (n := 8) z
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.odd_iff] <;> omega

/-- If 3 ∤ m and 3m² = x² + y² + z², then 3 divides none of x, y, z. -/
theorem not_three_dvd {x y z m : ℤ} (hm : ¬ (3 : ℤ) ∣ m)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * m ^ 2) : ¬ (3 : ℤ) ∣ x ∧ ¬ (3 : ℤ) ∣ y ∧ ¬ (3 : ℤ) ∣ z := by
  have h9 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 9) = ((3 * m ^ 2 : ℤ) : ZMod 9) := by rw [h]
  push_cast at h9
  have hm' : ((m : ℤ) : ZMod 3) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : ∀ a b c d : ZMod 9, a ^ 2 + b ^ 2 + c ^ 2 = 3 * d ^ 2 → d.val % 3 ≠ 0 →
      (a.val % 3 ≠ 0 ∧ b.val % 3 ≠ 0 ∧ c.val % 3 ≠ 0) := by decide
  have em := ZMod.val_intCast (n := 9) m
  have hd : ((m : ZMod 9)).val % 3 ≠ 0 := by
    intro h0
    apply hm
    exact ⟨m / 3, by omega⟩
  obtain ⟨hx, hy, hz⟩ := key _ _ _ _ h9 hd
  have ex := ZMod.val_intCast (n := 9) x
  have ey := ZMod.val_intCast (n := 9) y
  have ez := ZMod.val_intCast (n := 9) z
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨t, rfl⟩ <;> omega

/-! ### Lemma 1 of route 4: anisotropy

y² + z² = 3n² has only the zero solution: 3 | y² + z² forces 3 | y and 3 | z (−1 is not a square
mod 3), then 9 | 3n² gives 3 | n, and we descend. -/

lemma three_dvd_of_sq_add_sq {y z : ℤ} (h : (3 : ℤ) ∣ y ^ 2 + z ^ 2) : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z := by
  have h3 : ((y ^ 2 + z ^ 2 : ℤ) : ZMod 3) = 0 := by
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h3
  have key : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨ha, hb⟩ := key _ _ h3
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb⟩

/-- y² + z² = 3n² only when n = 0 (then y = z = 0). -/
theorem two_sq_ne_three_sq : ∀ (n : ℕ) (y z : ℤ), y ^ 2 + z ^ 2 = 3 * (n : ℤ) ^ 2 → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y z h
    by_contra hn
    obtain ⟨⟨y', rfl⟩, ⟨z', rfl⟩⟩ := three_dvd_of_sq_add_sq (y := y) (z := z) ⟨(n : ℤ) ^ 2, by rw [h]⟩
    have h3n : (3 : ℤ) ∣ (n : ℤ) := by
      have : (3 : ℤ) * (y' ^ 2 + z' ^ 2) = (n : ℤ) ^ 2 := by linarith
      exact Int.Prime.dvd_pow' (p := 3) (by norm_num) ⟨_, this.symm⟩
    obtain ⟨n', hn'⟩ := h3n
    have hn'0 : 0 ≤ n' := by omega
    have hlt : n'.toNat < n := by omega
    have := ih n'.toNat hlt y' z' (by
      rw [Int.toNat_of_nonneg hn'0]
      have : (n : ℤ) = 3 * n' := hn'
      nlinarith [this])
    omega

/-- Lemma 1 (route 4): for a nonzero integer vector h, x(h), y(h), z(h) are all nonzero. -/
theorem coords_ne_zero (a₀ a₁ a₂ a₃ : ℤ) (h : (a₀, a₁, a₂, a₃) ≠ (0, 0, 0, 0)) :
    qx a₀ a₁ a₂ a₃ ≠ 0 ∧ qy a₀ a₁ a₂ a₃ ≠ 0 ∧ qz a₀ a₁ a₂ a₃ ≠ 0 := by
  have hN : (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2).toNat ≠ 0 := by
    intro h0
    apply h
    have : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 0 := by
      have := Int.toNat_eq_zero.mp h0; nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    have h0' : a₀ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    have h1' : a₁ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    have h2' : a₂ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    have h3' : a₃ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃]
    simp [h0', h1', h2', h3']
  have hcast : ((a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2).toNat : ℤ) = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 :=
    Int.toNat_of_nonneg (by positivity)
  have id := quat_coords_identity a₀ a₁ a₂ a₃
  rw [← hcast] at id
  refine ⟨fun hx => hN ?_, fun hy => hN ?_, fun hz => hN ?_⟩
  · exact two_sq_ne_three_sq _ (qy a₀ a₁ a₂ a₃) (qz a₀ a₁ a₂ a₃) (by rw [hx] at id; linarith)
  · exact two_sq_ne_three_sq _ (qx a₀ a₁ a₂ a₃) (qz a₀ a₁ a₂ a₃) (by rw [hy] at id; linarith)
  · exact two_sq_ne_three_sq _ (qx a₀ a₁ a₂ a₃) (qy a₀ a₁ a₂ a₃) (by rw [hz] at id; linarith)

/-! ### The obstruction behind "no finite list of primes suffices" -/

/-- A prime ℓ ≡ 3 (mod 4) dividing a² + b² divides both a and b. -/
lemma dvd_of_dvd_sq_add_sq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h4 : ℓ % 4 = 3) {a b : ℤ}
    (h : (ℓ : ℤ) ∣ a ^ 2 + b ^ 2) : (ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b := by
  have h0 : ((a : ZMod ℓ)) ^ 2 + ((b : ZMod ℓ)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) ℓ).mpr h
    push_cast at this; exact this
  have hns : ¬ IsSquare (-1 : ZMod ℓ) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  by_cases ha : (a : ZMod ℓ) = 0
  · have hb : (b : ZMod ℓ) = 0 := by
      rw [ha] at h0; simpa using h0
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb⟩
  · exfalso; apply hns
    refine ⟨(b : ZMod ℓ) / a, ?_⟩
    field_simp
    linear_combination (-1 : ZMod ℓ) * h0

/-- If a prime ℓ ≡ 3 (mod 4) divides N but ℓ² does not, then N is not a sum of two squares. -/
theorem not_sum_two_sq_of_val_one {ℓ : ℕ} [Fact ℓ.Prime] (h4 : ℓ % 4 = 3) {N : ℤ}
    (h1 : (ℓ : ℤ) ∣ N) (h2 : ¬ (ℓ : ℤ) ^ 2 ∣ N) : ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = N := by
  rintro ⟨a, b, rfl⟩
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_dvd_sq_add_sq h4 h1
  exact h2 ⟨a' ^ 2 + b' ^ 2, by ring⟩

end CatalanSquares
