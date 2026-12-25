import Mathlib

/-!
# Theorem 2, algebraic half: Zhou-Yu's refined counts are equal

`A j N` is the summand of Zhou-Yu's Theorem 3.1 (`(12; 3→3)`, largest fixed point `m`, `j = n - m`,
`N = m - 1`); `B j N` is the summand of their Theorem 5.5 (`(23; 1→1)`, smallest fixed point `m' = j + 1`,
`N = n - m'`). Both equal `closed j N = ∑ᵢ (-1)ⁱ C(j,i) (j-i)! C(N+j-i, N) = j! [zʲ] e^{-z}(1-z)^{-(N+1)}`,
the coefficient of `e^{-z}/(1-y-z)`. The two computations are the generating-function proof read at
coefficient level: for `B`, multiplying by `1/(1-z)` is a partial sum (hockey stick); for `A`, multiplying
by `(1-y)^{j+1}` is a finite difference.
-/

open Finset

namespace ArrowCompanion

/-- Derangement numbers in `ℤ`. -/
def d (k : ℕ) : ℤ := numDerangements k

lemma d_eq (k : ℕ) : d k = ∑ u ∈ range (k + 1), (-1) ^ u * ((k.choose u * (k - u).factorial : ℕ) : ℤ) := by
  rw [d, numDerangements_sum]
  refine sum_congr rfl fun u hu => ?_
  congr 2
  have hu' : u ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hu)
  have h1 := Nat.factorial_mul_ascFactorial u (k - u)
  have h2 := Nat.choose_mul_factorial_mul_factorial hu'
  rw [Nat.add_sub_cancel' hu'] at h1
  have : u.factorial * (u + 1).ascFactorial (k - u) = u.factorial * (k.choose u * (k - u).factorial) := by
    rw [h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos u) this

/-- The common value. -/
def closed (j N : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : ℤ) * (j - i).factorial * ((N + j - i).choose N : ℤ)

/-- Zhou-Yu Theorem 3.1 summand, `j = n - m`, `N = m - 1`. -/
def A (j N : ℕ) : ℤ := ∑ k ∈ range (j + 1), (j.choose k : ℤ) * ((N + k).choose j : ℤ) * d k

/-- Zhou-Yu Theorem 5.5 summand, `m' = j + 1`, `N = n - m'` (the case `m' = n` is `d (n - 1)`). -/
def B (j N : ℕ) : ℤ :=
  if N = 0 then d j
  else ∑ r ∈ range (j + 1), (j.choose r : ℤ) * ((N + r - 1).choose r : ℤ) * r.factorial * d (j - r)

/-- Hockey stick: `∑_{r ≤ m} C(N+r, r) = C(N+m+1, m)`. -/
lemma hockey (N : ℕ) : ∀ m, ∑ r ∈ range (m + 1), (N + r).choose r = (N + m + 1).choose m
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, hockey N m, show N + (m + 1) + 1 = (N + m + 1) + 1 by ring,
      Nat.choose_succ_succ', show N + (m + 1) = N + m + 1 by ring]

/-- Finite difference: `∑_{r ≤ i} (-1)^r C(i,r) C(N+j-r, j) = C(N+j-i, j-i)` for `i ≤ j`. -/
lemma fdiff (N : ℕ) : ∀ i j, i ≤ j →
    ∑ r ∈ range (i + 1), (-1) ^ r * (i.choose r : ℤ) * ((N + j - r).choose j : ℤ) =
      ((N + j - i).choose (j - i) : ℤ)
  | 0, j, _ => by simp
  | i + 1, j, hij => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    -- Pascal on C(i+1, r), then on C(N+j+1-r, j+1)
    have hP : ∀ r ∈ range (i + 2), (-1) ^ r * ((i + 1).choose r : ℤ) * ((N + (j + 1) - r).choose (j + 1) : ℤ) =
        (-1) ^ r * (i.choose r : ℤ) * ((N + (j + 1) - r).choose (j + 1) : ℤ) +
        (if r = 0 then 0 else (-1) ^ r * (i.choose (r - 1) : ℤ) * ((N + (j + 1) - r).choose (j + 1) : ℤ)) := by
      intro r _
      rcases r with _ | r
      · simp
      · simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero r)]
        ring
    rw [sum_congr rfl hP, sum_add_distrib, sum_range_succ' (fun r => if r = 0 then (0 : ℤ) else _)]
    simp only [if_true, add_zero, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [sum_range_succ (fun r => (-1) ^ r * (i.choose r : ℤ) * _), Nat.choose_succ_self, Nat.cast_zero,
      mul_zero, zero_mul, add_zero, ← sum_add_distrib]
    have hQ : ∀ r ∈ range (i + 1), (-1) ^ r * (i.choose r : ℤ) * ((N + (j + 1) - r).choose (j + 1) : ℤ) +
        (-1) ^ (r + 1) * (i.choose r : ℤ) * ((N + (j + 1) - (r + 1)).choose (j + 1) : ℤ) =
        (-1) ^ r * (i.choose r : ℤ) * ((N + j - r).choose j : ℤ) := by
      intro r hr
      have hr' : r ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hr)
      have : N + (j + 1) - r = (N + j - r) + 1 := by omega
      rw [this, Nat.choose_succ_succ', show N + (j + 1) - (r + 1) = N + j - r by omega]
      push_cast; ring
    rw [sum_congr rfl hQ, fdiff N i j (by omega)]
    congr 2 <;> omega

/-- `C(j,r) C(j-r,u) = C(j,u) C(j-u,r)` (both count ordered choices of disjoint `r`- and `u`-sets). -/
lemma choose_swap {j r u : ℕ} (h : r + u ≤ j) :
    j.choose r * (j - r).choose u = j.choose u * (j - u).choose r := by
  have h1 := Nat.choose_mul (n := j) (k := r + u) (s := r) (by omega)
  have h2 := Nat.choose_mul (n := j) (k := r + u) (s := u) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

/-- **B side** (Codex's derivation: `D(z)(1-z)^{-N} = e^{-z}(1-z)^{-(N+1)}`). -/
theorem B_eq_closed (j N : ℕ) : B j N = closed j N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [B, if_pos rfl, d_eq, closed]
    refine sum_congr rfl fun i hi => ?_
    have : 0 + j - i = j - i := by omega
    rw [this, Nat.choose_zero_right]; push_cast; ring
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [B, if_neg (by omega), closed]
  simp only [d_eq, mul_sum]
  -- swap the triangle r + u ≤ j
  rw [sum_comm' (t' := range (j + 1)) (s' := fun u => range (j - u + 1))
    (h := fun r u => by simp only [mem_range]; omega)]
  refine sum_congr rfl fun u hu => ?_
  have hu' : u ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hu)
  have hterm : ∀ r ∈ range (j - u + 1),
      (j.choose r : ℤ) * ((N + 1 + r - 1).choose r : ℤ) * r.factorial *
        ((-1) ^ u * (((j - r).choose u * (j - r - u).factorial : ℕ) : ℤ)) =
      (-1) ^ u * (j.choose u : ℤ) * (j - u).factorial * ((N + r).choose r : ℤ) := by
    intro r hr
    have hr' : r ≤ j - u := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hs := choose_swap (j := j) (r := r) (u := u) (by omega)
    have hf := Nat.choose_mul_factorial_mul_factorial (n := j - u) (k := r) hr'
    rw [show N + 1 + r - 1 = N + r by omega, show j - r - u = j - u - r by omega]
    have : (j.choose r * ((j - r).choose u) : ℤ) = (j.choose u * (j - u).choose r : ℕ) := by
      exact_mod_cast hs
    have hf' : ((j - u).choose r : ℤ) * r.factorial * (j - u - r).factorial = (j - u).factorial := by
      exact_mod_cast hf
    push_cast at this ⊢
    linear_combination ((-1) ^ u * ((N + r).choose r : ℤ) * r.factorial * (j - u - r).factorial) * this +
      ((-1) ^ u * (j.choose u : ℤ) * ((N + r).choose r : ℤ)) * hf'
  rw [sum_congr rfl hterm, ← mul_sum]
  have hh := hockey N (j - u)
  have : (N + 1 + j - u).choose (N + 1) = (N + (j - u) + 1).choose (j - u) := by
    rw [show N + 1 + j - u = N + (j - u) + 1 by omega,
      Nat.choose_symm_of_eq_add (show N + (j - u) + 1 = (N + 1) + (j - u) by omega)]
  rw [this, ← hh]; push_cast; ring

/-- **A side** (the paper's `y`-series: multiplying by `(1-y)^{j+1}` is a finite difference). -/
theorem A_eq_closed (j N : ℕ) : A j N = closed j N := by
  rw [A, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hr : ∀ r ∈ range (j + 1), (j.choose (j - r) : ℤ) * ((N + (j - r)).choose j : ℤ) * d (j - r) =
      ∑ u ∈ range (j - r + 1), (j.choose r : ℤ) * ((N + j - r).choose j : ℤ) *
        ((-1) ^ u * (((j - r).choose u * (j - r - u).factorial : ℕ) : ℤ)) := by
    intro r hr
    have hr' : r ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [d_eq, mul_sum, Nat.choose_symm hr', show N + (j - r) = N + j - r by omega]
  rw [sum_congr rfl hr]
  -- regroup by i = r + u
  have hreg : ∀ r ∈ range (j + 1), ∑ u ∈ range (j - r + 1), (j.choose r : ℤ) * ((N + j - r).choose j : ℤ) *
        ((-1) ^ u * (((j - r).choose u * (j - r - u).factorial : ℕ) : ℤ)) =
      ∑ i ∈ Ico r (j + 1), (j.choose r : ℤ) * ((N + j - r).choose j : ℤ) *
        ((-1) ^ (i - r) * (((j - r).choose (i - r) * (j - i).factorial : ℕ) : ℤ)) := by
    intro r hr
    have hr' : r ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [sum_Ico_eq_sum_range, show j + 1 - r = j - r + 1 by omega]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.add_sub_cancel_left, show j - (r + u) = j - r - u by omega]
  rw [sum_congr rfl hreg, sum_comm' (t' := range (j + 1)) (s' := fun i => range (i + 1))
    (h := fun r i => by simp only [mem_range, mem_Ico]; omega), closed]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hterm : ∀ r ∈ range (i + 1), (j.choose r : ℤ) * ((N + j - r).choose j : ℤ) *
        ((-1) ^ (i - r) * (((j - r).choose (i - r) * (j - i).factorial : ℕ) : ℤ)) =
      (-1) ^ i * (j.choose i : ℤ) * (j - i).factorial *
        ((-1) ^ r * (i.choose r : ℤ) * ((N + j - r).choose j : ℤ)) := by
    intro r hr
    have hr' : r ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hc := Nat.choose_mul (n := j) (k := i) (s := r) hr'
    have hc' : (j.choose r : ℤ) * ((j - r).choose (i - r) : ℤ) = (j.choose i : ℤ) * (i.choose r : ℤ) := by
      exact_mod_cast hc.symm
    have hsign : ((-1 : ℤ) ^ (i - r)) = (-1) ^ i * (-1) ^ r := by
      have h2 : ((-1 : ℤ) ^ r) * (-1) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc ((-1 : ℤ) ^ (i - r)) = (-1) ^ (i - r) * ((-1) ^ r * (-1) ^ r) := by rw [h2, mul_one]
        _ = (-1) ^ (i - r + r) * (-1) ^ r := by rw [pow_add]; ring
        _ = (-1) ^ i * (-1) ^ r := by rw [Nat.sub_add_cancel hr']
    rw [hsign]
    push_cast
    linear_combination ((-1) ^ i * (-1) ^ r * ((N + j - r).choose j : ℤ) * (j - i).factorial) * hc'
  rw [sum_congr rfl hterm, ← mul_sum, fdiff N i j hi',
    Nat.choose_symm_of_eq_add (show N + j - i = (j - i) + N by omega)]

/-- The refined equality: largest fixed point `m` for `(12; 3→3)` matches smallest fixed point
`n + 1 - m` for `(23; 1→1)` (`j = n - m`, `N = m - 1`). -/
theorem A_eq_B (j N : ℕ) : A j N = B j N := by rw [A_eq_closed, B_eq_closed]

/-- Zhou-Yu's Theorem 3.1 formula for `|S_n(12; 3→3)|`. -/
def T31 (n : ℕ) : ℤ := d n + ∑ m ∈ Ico 1 (n + 1), A (n - m) (m - 1)

/-- Zhou-Yu's Theorem 5.5 formula for `|S_n(23; 1→1)|` (the `d_{n-1}` term is `m' = n`). -/
def T55 (n : ℕ) : ℤ := d n + ∑ m ∈ Ico 1 (n + 1), B (m - 1) (n - m)

/-- **The two formulas agree for every `n`.** -/
theorem T31_eq_T55 (n : ℕ) : T31 n = T55 n := by
  unfold T31 T55
  congr 1
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < n := mem_range.1 hk
  rw [A_eq_B]
  congr 1 <;> omega

example : (List.range 8).map (fun n => T31 n) = [1, 1, 2, 5, 17, 75, 412, 2707] := by decide

end ArrowCompanion
