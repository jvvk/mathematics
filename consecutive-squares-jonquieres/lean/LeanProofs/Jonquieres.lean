import Mathlib

/-!
# de Jonquières' problem: a number and its square both of the form `x^2 + t(x+1)^2`

Formalised parts of the note "A number and its square as sums of two consecutive squares"
(folder `consecutive-squares-jonquieres` of jvvk/mathematics).

* `jonquieres_reduction`: the elementary reduction (Section 3 of the note). Every solution with
  `y > 1` yields coprime `p, q` with `q > 0`, a positive divisor `L` of `2t` and a point on the conic
  `L u^2 = (t+1) a^2 + t q^2`. The conics and the quartic Thue equations they lead to are solved by
  the PARI/GP computation in `verify/`, which is not part of this file.
* `jonquieres_list_false`, `jonquieres_uniqueness_false`: de Jonquières' two claims of 1878 fail.
* `consecutive_identity_*`: the algebraic identities used in the descent proof of the `t = 1` case.

Notation: `n = x + 1`, `m = z + 1`, so `x^2 + t(x+1)^2 = (t+1) n^2 - 2 n + 1`.
-/

namespace Jonquieres

/-- `y` and `y^2` are both of the form `x^2 + t (x+1)^2` with integers `x, z`. -/
def IsSol (t y : ℤ) : Prop :=
  ∃ x z : ℤ, y = x ^ 2 + t * (x + 1) ^ 2 ∧ y ^ 2 = z ^ 2 + t * (z + 1) ^ 2

/-- The shifted form used in the reduction. -/
lemma shifted (t x : ℤ) : x ^ 2 + t * (x + 1) ^ 2 = (t + 1) * (x + 1) ^ 2 - 2 * (x + 1) + 1 := by
  ring

/-- **Reduction.** Let `t ≥ 1`, `y = (t+1) n^2 - 2n + 1`, `y^2 = (t+1) m^2 - 2m + 1` and `y > 1`.
Put `g = gcd(m, y-1)`, `m = g p`, `y - 1 = g q`, `L = (t+1) p^2 - q^2`. Then `p, q` are coprime,
`q > 0`, `L > 0`, `g L = 2 (p + q)`, `L ∣ 2 t`, and with `u = (t+1) n - 1`, `a = p + q`:
`L u^2 = (t+1) a^2 + t q^2`. -/
theorem jonquieres_reduction (t n m y : ℤ) (ht : 1 ≤ t)
    (hy : y = (t + 1) * n ^ 2 - 2 * n + 1) (hy2 : y ^ 2 = (t + 1) * m ^ 2 - 2 * m + 1)
    (hy1 : 1 < y) :
    ∃ g p q L : ℤ, 0 < g ∧ 0 < q ∧ m = g * p ∧ y - 1 = g * q ∧ IsCoprime p q ∧
      L = (t + 1) * p ^ 2 - q ^ 2 ∧ 0 < L ∧ g * L = 2 * (p + q) ∧ L ∣ 2 * t ∧
      L * ((t + 1) * n - 1) ^ 2 = (t + 1) * (p + q) ^ 2 + t * q ^ 2 := by
  have hne : y - 1 ≠ 0 := by omega
  have hgpos : 0 < Int.gcd m (y - 1) := Int.gcd_pos_of_ne_zero_right m hne
  set g : ℤ := (Int.gcd m (y - 1) : ℤ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast hgpos
  set p := m / g with hp
  set q := (y - 1) / g with hq
  have hmp : m = g * p := (Int.mul_ediv_cancel' (Int.gcd_dvd_left m (y - 1))).symm
  have hyq : y - 1 = g * q := (Int.mul_ediv_cancel' (Int.gcd_dvd_right m (y - 1))).symm
  have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hgpos)
  have hq0 : 0 < q := by
    by_contra h
    push Not at h
    have : g * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg0.le h
    omega
  set L := (t + 1) * p ^ 2 - q ^ 2 with hL
  -- the key relation g L = 2 (p + q)
  have hgL : g * L = 2 * (p + q) := by
    have hyv : y = 1 + g * q := by linarith
    have h0 : g * (g * L - 2 * (p + q)) = 0 := by
      rw [hyv, hmp] at hy2
      rw [hL]
      linear_combination (-1 : ℤ) * hy2
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hg0.ne'
    · linarith
  have hL0 : 0 < L := by
    by_contra h
    push Not at h
    have h1 : p + q ≤ 0 := by nlinarith
    have h2 : p ≤ -q := by linarith
    have h3 : q ^ 2 ≤ p ^ 2 := by nlinarith
    have h4 : 0 < p ^ 2 := by nlinarith
    have : 0 < L := by rw [hL]; nlinarith
    linarith
  -- L divides 2 t
  have hdvd : L ∣ 2 * t := by
    have h1 : L ∣ 2 * t * p ^ 2 := by
      have hpq : L ∣ 2 * (p + q) := ⟨g, by linarith [hgL]⟩
      have : 2 * t * p ^ 2 = 2 * L - (p - q) * (2 * (p + q)) := by rw [hL]; ring
      rw [this]
      exact dvd_sub (dvd_mul_left L 2) (dvd_mul_of_dvd_right hpq _)
    have hcopL : IsCoprime L (p ^ 2) := by
      have hqp : IsCoprime (q ^ 2) p := (hcop.symm.pow_left)
      have : IsCoprime (-q ^ 2 + p * ((t + 1) * p)) p := (hqp.neg_left).add_mul_left_left _
      have hLe : L = -q ^ 2 + p * ((t + 1) * p) := by rw [hL]; ring
      rw [hLe]
      exact this.pow_right
    exact hcopL.dvd_of_dvd_mul_right h1
  refine ⟨g, p, q, L, hg0, hq0, hmp, hyq, hcop, rfl, hL0, hgL, hdvd, ?_⟩
  -- the conic
  have hu : ((t + 1) * n - 1) ^ 2 = 1 + (t + 1) * (g * q) := by
    rw [← hyq]; rw [hy]; ring
  rw [hu]
  have : L * (1 + (t + 1) * (g * q)) = L + (t + 1) * q * (g * L) := by ring
  rw [this, hgL, hL]
  ring

/-- If `t + 1 = a^2` is a square (`a ≥ 2`) there is no solution with `y > 1`:
`(a y)^2 - (a^2 m - 1)^2 = a^2 - 1` forces `a y ≤ a^2 - 1`, while `y ≥ a^2 - 1`. -/
theorem no_solution_square_coefficient (a n m y : ℤ) (ha : 2 ≤ a)
    (hy : y = a ^ 2 * n ^ 2 - 2 * n + 1) (hy2 : y ^ 2 = a ^ 2 * m ^ 2 - 2 * m + 1) : y ≤ 1 := by
  by_contra hy1
  push Not at hy1
  have hn : n ≠ 0 := by rintro rfl; simp at hy; omega
  have hylow : a ^ 2 - 1 ≤ y := by
    have ha2 : 4 ≤ a ^ 2 := by nlinarith
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : 1 ≤ n ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]
    · have h1 : 0 ≤ n - 1 := by omega
      have h2 : 0 ≤ a ^ 2 * (n + 1) - 2 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
  set w := a ^ 2 * m - 1 with hw
  have hdiff : (a * y) ^ 2 - w ^ 2 = a ^ 2 - 1 := by rw [hw]; linear_combination a ^ 2 * hy2
  have hY : 0 < a * y := by positivity
  -- a y > |w|, hence (a y - |w|) ≥ 1 and a y + |w| ≤ a^2 - 1
  have habs : |w| < a * y := abs_lt_of_sq_lt_sq (by nlinarith) hY.le
  have hsq : (a * y) ^ 2 - |w| ^ 2 = a ^ 2 - 1 := by rw [sq_abs]; exact hdiff
  have h1 : 1 ≤ a * y - |w| := by linarith
  have h2 : a * y + |w| ≤ a ^ 2 - 1 := by
    have hf : (a * y - |w|) * (a * y + |w|) = a ^ 2 - 1 := by rw [← hsq]; ring
    nlinarith [abs_nonneg w]
  nlinarith [abs_nonneg w]

/-- The reduction applies to every solution of the original problem with `y > 1`. -/
theorem reduction_of_isSol (t y : ℤ) (ht : 1 ≤ t) (hy1 : 1 < y) (h : IsSol t y) :
    ∃ n m g p q L : ℤ, 0 < g ∧ 0 < q ∧ m = g * p ∧ y - 1 = g * q ∧ IsCoprime p q ∧
      L = (t + 1) * p ^ 2 - q ^ 2 ∧ 0 < L ∧ g * L = 2 * (p + q) ∧ L ∣ 2 * t ∧
      L * ((t + 1) * n - 1) ^ 2 = (t + 1) * (p + q) ^ 2 + t * q ^ 2 := by
  obtain ⟨x, z, hx, hz⟩ := h
  refine ⟨x + 1, z + 1, ?_⟩
  exact jonquieres_reduction t (x + 1) (z + 1) y ht (by rw [hx]; ring) (by rw [hz]; ring) hy1

/-- A positive divisor of `2t` is at most `2t`: the reduction leaves finitely many conics. -/
lemma L_le (t L : ℤ) (ht : 1 ≤ t) (_hL : 0 < L) (h : L ∣ 2 * t) : L ≤ 2 * t :=
  Int.le_of_dvd (by omega) h

/-- de Jonquières' list `{1, 2, 4, 5, 7, 9}` is incomplete: `t = 17` (`y = 21`) and `t = 77`
(`y = 309`) also admit solutions with `y > 1`. -/
theorem jonquieres_list_false :
    IsSol 17 21 ∧ IsSol 17 441 ∧ IsSol 77 309 ∧
      ¬ (∀ t y : ℤ, 1 < y → IsSol t y → t ∈ ({1, 2, 4, 5, 7, 9} : Finset ℤ)) := by
  have h17 : IsSol 17 21 := ⟨-2, 4, by norm_num, by norm_num⟩
  have h17b : IsSol 17 441 := ⟨4, 103, by norm_num, by norm_num⟩
  have h77 : IsSol 77 309 := ⟨1, 34, by norm_num, by norm_num⟩
  refine ⟨h17, h17b, h77, fun H => ?_⟩
  have := H 17 21 (by norm_num) h17
  simp at this

/-- de Jonquières' uniqueness claim fails: for `t = 7` both `y = 11` and `y = 781` work. -/
theorem jonquieres_uniqueness_false : IsSol 7 11 ∧ IsSol 7 781 :=
  ⟨⟨-2, 3, by norm_num, by norm_num⟩, ⟨9, -277, by norm_num, by norm_num⟩⟩

/-- The full table of solutions with `y > 1` found by the PARI/GP computation for `1 ≤ t ≤ 150`
(each entry `(t, y, x, z)`), checked to be solutions. -/
theorem table_entries :
    IsSol 1 5 ∧ IsSol 2 41 ∧ IsSol 4 89 ∧ IsSol 5 29 ∧ IsSol 7 11 ∧ IsSol 7 781 ∧
      IsSol 9 13 ∧ IsSol 17 21 ∧ IsSol 17 441 ∧ IsSol 77 309 :=
  ⟨⟨1, 3, by norm_num, by norm_num⟩, ⟨3, 23, by norm_num, by norm_num⟩,
    ⟨-5, 39, by norm_num, by norm_num⟩, ⟨-3, 11, by norm_num, by norm_num⟩,
    ⟨-2, 3, by norm_num, by norm_num⟩, ⟨9, -277, by norm_num, by norm_num⟩,
    ⟨-2, -5, by norm_num, by norm_num⟩, ⟨-2, 4, by norm_num, by norm_num⟩,
    ⟨4, 103, by norm_num, by norm_num⟩, ⟨1, 34, by norm_num, by norm_num⟩⟩

/-! ## Identities of the descent proof for `t = 1` -/

/-- `(1 + √2)(a + b√2)^2 = (a^2 + 4ab + 2b^2) + (a^2 + 2ab + 2b^2) √2`, as an identity in `ℤ√2`. -/
theorem consecutive_identity_unit (a b : ℤ) :
    (⟨1, 1⟩ : ℤ√2) * (⟨a, b⟩ : ℤ√2) ^ 2 = ⟨a ^ 2 + 4 * a * b + 2 * b ^ 2, a ^ 2 + 2 * a * b + 2 * b ^ 2⟩ := by
  ext <;> simp [sq] <;> ring

/-- Substituting `a = p^2 - 2q^2`, `b = 2pq` into `a^2 + 4ab + 2b^2` gives the quartic Thue form. -/
theorem consecutive_identity_thue (p q : ℤ) :
    (p ^ 2 - 2 * q ^ 2) ^ 2 + 4 * (p ^ 2 - 2 * q ^ 2) * (2 * p * q) + 2 * (2 * p * q) ^ 2 =
      p ^ 4 + 8 * p ^ 3 * q + 4 * p ^ 2 * q ^ 2 - 16 * p * q ^ 3 + 4 * q ^ 4 := by
  ring

/-- `(a + b√-2)` squared: `(p + q√-2)^2 = (p^2 - 2q^2) + 2pq √-2`, and its norm is `(p^2 + 2q^2)^2`. -/
theorem consecutive_identity_norm (p q : ℤ) :
    (p ^ 2 - 2 * q ^ 2) ^ 2 + 2 * (2 * p * q) ^ 2 = (p ^ 2 + 2 * q ^ 2) ^ 2 := by
  ring

/-- Back-substitution: the solutions of the Thue equation give `y = 1` and `y = 5`.
With `(a, b) = ±(p^2 - 2q^2, 2pq)` and `y = a^2 + 2ab + 2b^2`, the Thue solutions
`(p, q) = (±1, 0), ±(1, 1)` give `(a, b) = (1, 0)`, `(-1, 2)` up to sign, so `y ∈ {1, 5}`. -/
theorem back_substitution (p q : ℤ)
    (h : (p, q) = (1, 0) ∨ (p, q) = (-1, 0) ∨ (p, q) = (1, 1) ∨ (p, q) = (-1, -1)) :
    let a := p ^ 2 - 2 * q ^ 2
    let b := 2 * p * q
    a ^ 2 + 2 * a * b + 2 * b ^ 2 = 1 ∨ a ^ 2 + 2 * a * b + 2 * b ^ 2 = 5 := by
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num

/-- Conversely `y = 5` is a solution for `t = 1`: `5 = 1^2 + 2^2` and `25 = 3^2 + 4^2`. -/
theorem five_is_solution : (5 : ℤ) = 1 ^ 2 + 2 ^ 2 ∧ (5 : ℤ) ^ 2 = 3 ^ 2 + 4 ^ 2 := by norm_num

end Jonquieres
