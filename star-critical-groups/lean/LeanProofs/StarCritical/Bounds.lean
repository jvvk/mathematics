/-
# Comparison with Sylvester's sequence

`d 0 ≤ d 1 ≤ ... ≤ d (n-1)` are positive integers with reciprocal sum 1. We bound the remainders
`1 - ∑_{i<j} 1/d i` from below and the product of the first `n-2` entries from above.
-/
import Mathlib

namespace StarCritical
open Finset

/-- `ext A`: `A, A²+A, ...`. -/
def ext (A : ℕ) : ℕ → ℕ
  | 0 => A
  | k + 1 => ext A k ^ 2 + ext A k

/-- `1, 2, 6, 42, 1806, ...`: OEIS A007018. -/
def a : ℕ → ℕ := ext 1

theorem ext_pos {A : ℕ} (h : 0 < A) (k : ℕ) : 0 < ext A k := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [ext]; positivity

theorem a_pos (k : ℕ) : 0 < a k := ext_pos one_pos k
theorem a_succ (k : ℕ) : a (k + 1) = a k ^ 2 + a k := rfl
theorem a_mono : Monotone a := monotone_nat_of_le_succ fun k => by rw [a_succ]; omega

/-- **Lemma A** (comparison), in one inequality. -/
theorem compare {x y : ℕ → ℝ} (k : ℕ) (hx : ∀ i ≤ k, 0 < x i) (hy : ∀ i ≤ k, 0 < y i)
    (anti : ∀ i < k, x (i + 1) ≤ x i)
    (hs : ∀ j ≤ k, ∑ i ∈ range j, x i ≤ ∑ i ∈ range j, y i) :
    ∏ i ∈ range (k + 1), y i ≤ (∏ i ∈ range (k + 1), x i) *
      Real.exp ((∑ i ∈ range (k + 1), y i - ∑ i ∈ range (k + 1), x i) / x k) := by
  have abel : ∀ m ≤ k, ∑ i ∈ range (m + 1), (y i / x i - 1) ≤
      (∑ i ∈ range (m + 1), y i - ∑ i ∈ range (m + 1), x i) / x m := by
    intro m
    induction m with
    | zero => intro h; have := hx 0 h; simp only [zero_add, sum_range_one]; rw [sub_div, div_self this.ne']
    | succ m ih =>
      intro h
      have p0 := hx m (by omega); have p1 := hx (m + 1) h
      rw [sum_range_succ, sum_range_succ y, sum_range_succ x]
      have h1 := ih (by omega)
      have h2 : (∑ i ∈ range (m + 1), y i - ∑ i ∈ range (m + 1), x i) / x m ≤
          (∑ i ∈ range (m + 1), y i - ∑ i ∈ range (m + 1), x i) / x (m + 1) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (hs _ h)) p1 (anti m (by omega))
      have h3 : (∑ i ∈ range (m + 1), y i + y (m + 1) - (∑ i ∈ range (m + 1), x i + x (m + 1))) /
          x (m + 1) = (∑ i ∈ range (m + 1), y i - ∑ i ∈ range (m + 1), x i) / x (m + 1) +
          (y (m + 1) / x (m + 1) - 1) := by field_simp; ring
      rw [h3]; linarith
  have h1 : ∏ i ∈ range (k + 1), y i ≤
      ∏ i ∈ range (k + 1), (x i * Real.exp (y i / x i - 1)) := by
    refine prod_le_prod₀ (fun i hi => (hy i (by simp at hi; omega)).le) fun i hi => ?_
    have p := hx i (by simp at hi; omega)
    have := Real.add_one_le_exp (y i / x i - 1)
    calc y i = x i * (y i / x i - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this p.le
  rw [prod_mul_distrib, ← Real.exp_sum] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abel k le_rfl)) ?_)
  exact prod_nonneg fun i hi => (hx i (by simp at hi; omega)).le

/-- The Corollary: partial sums stay below those of an extremal sequence `y`. -/
theorem partial_le {x y : ℕ → ℝ} {n j₀ : ℕ} (hx : ∀ i < n, 0 < x i) (hy : ∀ i, 0 < y i)
    (anti : ∀ i, i + 1 < n → x (i + 1) ≤ x i)
    (base : ∀ j < j₀, j ≤ n → ∑ i ∈ range j, x i ≤ ∑ i ∈ range j, y i)
    (hyp : ∀ j, j₀ ≤ j → 1 - ∑ i ∈ range j, y i = ∏ i ∈ range j, y i)
    (hR : ∀ j ≤ n, ∏ i ∈ range j, x i ≤ 1 - ∑ i ∈ range j, x i) :
    ∀ j ≤ n, ∑ i ∈ range j, x i ≤ ∑ i ∈ range j, y i := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases h0 : j < j₀
  · exact base j h0 hj
  rcases j with _ | k
  · simp
  by_contra hcon
  push Not at hcon
  have p := hx k (by omega)
  have h := compare (x := x) (y := y) k (fun i hi => hx i (by omega)) (fun i _ => hy i)
    (fun i hi => anti i (by omega)) (fun j hj' => ih j (by omega) (by omega))
  have e : Real.exp ((∑ i ∈ range (k + 1), y i - ∑ i ∈ range (k + 1), x i) / x k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) p.le)
  have q : 0 ≤ ∏ i ∈ range (k + 1), x i :=
    prod_nonneg fun i hi => (hx i (by simp at hi; omega)).le
  have := hyp (k + 1) (by omega)
  have := hR (k + 1) hj
  nlinarith

/-- An extremal sequence: `j₀` given terms, then `1/(A+1), 1/(A²+A+1), ...`. -/
noncomputable def ySeq (l : ℕ → ℝ) (j₀ A : ℕ) (i : ℕ) : ℝ :=
  if i < j₀ then l i else 1 / (ext A (i - j₀) + 1)

theorem ySeq_pos {l : ℕ → ℝ} {j₀ A : ℕ} (hl : ∀ i < j₀, 0 < l i) (i : ℕ) : 0 < ySeq l j₀ A i := by
  unfold ySeq; split_ifs with h
  · exact hl i h
  · positivity

theorem ySeq_sum_base {l : ℕ → ℝ} {j₀ A j : ℕ} (h : j ≤ j₀) :
    ∑ i ∈ range j, ySeq l j₀ A i = ∑ i ∈ range j, l i :=
  sum_congr rfl fun i hi => by simp at hi; simp [ySeq, show i < j₀ by omega]

theorem ySeq_spec {l : ℕ → ℝ} {j₀ A : ℕ} (hA : 0 < A) (h1 : 1 - ∑ i ∈ range j₀, l i = 1 / A)
    (h2 : ∏ i ∈ range j₀, l i = 1 / A) (m : ℕ) :
    1 - ∑ i ∈ range (j₀ + m), ySeq l j₀ A i = 1 / ext A m ∧
      ∏ i ∈ range (j₀ + m), ySeq l j₀ A i = 1 / ext A m := by
  induction m with
  | zero =>
    refine ⟨by rw [add_zero, ySeq_sum_base le_rfl]; exact h1, ?_⟩
    rw [add_zero, ← show _ = (1 / (ext A 0 : ℝ)) from h2]
    exact prod_congr rfl fun i hi => by simp at hi; simp [ySeq, hi]
  | succ m ih =>
    have p : (0 : ℝ) < ext A m := by exact_mod_cast ext_pos hA m
    have e : ySeq l j₀ A (j₀ + m) = 1 / (ext A m + 1) := by simp [ySeq]
    rw [← add_assoc, sum_range_succ, prod_range_succ, ih.2, e]
    have := ih.1
    constructor
    · rw [show 1 - (∑ i ∈ range (j₀ + m), ySeq l j₀ A i + 1 / ((ext A m : ℝ) + 1)) =
        1 / ext A m - 1 / (ext A m + 1) by linarith]
      simp only [ext]; push_cast; field_simp; ring
    · simp only [ext]; push_cast; field_simp

/-- `d` is a nondecreasing sequence of `n` positive integers with reciprocal sum 1. -/
structure Good (n : ℕ) (d : ℕ → ℕ) : Prop where
  pos : ∀ i < n, 0 < d i
  mono : ∀ i, i + 1 < n → d i ≤ d (i + 1)
  sum : ∑ i ∈ range n, (1 / d i : ℝ) = 1

variable {n : ℕ} {d : ℕ → ℕ}

/-- The remainder after `j` terms. -/
noncomputable def R (d : ℕ → ℕ) (j : ℕ) : ℝ := 1 - ∑ i ∈ range j, (1 / d i : ℝ)

theorem R_succ (j : ℕ) : R d (j + 1) = R d j - 1 / d j := by simp only [R, sum_range_succ]; ring

namespace Good

theorem monoLe (g : Good n d) {i j : ℕ} (h : i ≤ j) (hj : j < n) : d i ≤ d j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (g.mono j hj)

theorem posR (g : Good n d) {i : ℕ} (h : i < n) : (0 : ℝ) < d i := by exact_mod_cast g.pos i h

theorem R_eq_tail (g : Good n d) {j : ℕ} (h : j ≤ n) : R d j = ∑ i ∈ Ico j n, (1 / d i : ℝ) := by
  have := sum_range_add_sum_Ico (fun i => (1 / d i : ℝ)) h
  rw [g.sum] at this; rw [R]; linarith

theorem R_pos (g : Good n d) {j : ℕ} (h : j < n) : 0 < R d j := by
  rw [g.R_eq_tail h.le]
  exact sum_pos (fun i hi => by have := g.posR (mem_Ico.mp hi).2; positivity)
    ⟨j, by simp [h]⟩

/-- The next entry is at most (number of entries left) / remainder. -/
theorem next_le (g : Good n d) {j : ℕ} (h : j < n) : (d j : ℝ) * R d j ≤ (n - j : ℕ) := by
  have p := g.posR h
  rw [g.R_eq_tail h.le, mul_sum]
  calc ∑ i ∈ Ico j n, (d j : ℝ) * (1 / d i) ≤ ∑ i ∈ Ico j n, (1 : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_Ico.mp hi
        have q := g.posR hi'.2
        rw [mul_one_div, div_le_one q]; exact_mod_cast g.monoLe hi'.1 hi'.2
    _ = (n - j : ℕ) := by simp

/-- `P_j R_j` is a natural number. -/
theorem exists_num (g : Good n d) {j : ℕ} (h : j < n) :
    ∃ N : ℕ, 0 < N ∧ (∏ i ∈ range j, d i : ℕ) * R d j = N := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ((∏ i ∈ range j, d i : ℕ) : ℝ) * R d j = z := by
    refine ⟨((∏ i ∈ range j, d i : ℕ) : ℤ) -
      ∑ i ∈ range j, (((∏ i ∈ range j, d i) / d i : ℕ) : ℤ), ?_⟩
    rw [R, mul_sub, mul_one, mul_sum]; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := g.posR (i := i) (by simp at hi; omega)
    rw [Nat.cast_div (dvd_prod_of_mem _ hi) this.ne']; ring
  have P : (0 : ℝ) < (∏ i ∈ range j, d i : ℕ) := by
    exact_mod_cast prod_pos fun i hi => g.pos i (by simp at hi; omega)
  have hz0 : 0 < z := by exact_mod_cast hz ▸ mul_pos P (g.R_pos h)
  exact ⟨z.toNat, by omega, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0.le).symm⟩

theorem prod_inv_le (g : Good n d) {j : ℕ} (h : j < n) :
    ∏ i ∈ range j, (1 / d i : ℝ) ≤ 1 - ∑ i ∈ range j, (1 / d i : ℝ) := by
  obtain ⟨N, hN, e⟩ := g.exists_num h
  have P : (0 : ℝ) < ∏ i ∈ range j, (d i : ℝ) := prod_pos fun i hi => g.posR (by simp at hi; omega)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at e
  rw [prod_div_distrib, prod_const_one, div_le_iff₀ P]
  change 1 ≤ R d j * _
  linarith

theorem anti (g : Good n d) (i : ℕ) (h : i + 1 < n) : (1 / d (i + 1) : ℝ) ≤ 1 / d i :=
  one_div_le_one_div_of_le (g.posR (by omega)) (by exact_mod_cast g.mono i h)

/-- Remainder bound from `j₀` initial terms with remainder and product `1/A`. -/
theorem R_ge (g : Good n d) {l : ℕ → ℝ} {j₀ A : ℕ} (hA : 0 < A) (hl : ∀ i < j₀, 0 < l i)
    (h1 : 1 - ∑ i ∈ range j₀, l i = 1 / A) (h2 : ∏ i ∈ range j₀, l i = 1 / A)
    (base : ∀ j < j₀, j < n → ∑ i ∈ range j, (1 / d i : ℝ) ≤ ∑ i ∈ range j, l i)
    {m : ℕ} (hm : j₀ + m < n) : (1 : ℝ) / ext A m ≤ R d (j₀ + m) := by
  have := partial_le (x := fun i => (1 / d i : ℝ)) (y := ySeq l j₀ A) (n := j₀ + m) (j₀ := j₀)
    (fun i hi => by have := g.posR (i := i) (by omega); positivity) (ySeq_pos hl)
    (fun i hi => g.anti i (by omega))
    (fun j hj _ => by rw [ySeq_sum_base hj.le]; exact base j hj (by omega))
    (fun j hj => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [(ySeq_spec hA h1 h2 t).1, (ySeq_spec hA h1 h2 t).2])
    (fun j hj => g.prod_inv_le (by omega)) (j₀ + m) le_rfl
  have e := (ySeq_spec hA h1 h2 m).1
  rw [R]; linarith

/-- Curtiss: the remainder after `j` terms is at least `1/a j`. -/
theorem curtiss (g : Good n d) {j : ℕ} (h : j < n) : (1 : ℝ) / a j ≤ R d j := by
  simpa [a] using g.R_ge (l := fun _ => 1) (j₀ := 0) (A := 1) one_pos (by simp) (by simp) (by simp)
    (by simp) (m := j) (by omega)

/-- Step 1 of (B): if the remainder is below the last term used, `P_j ≤ (a j)² R_j`. -/
theorem prod_le_of_R_lt (g : Good n d) {k : ℕ} (h : k + 1 < n) (hR : R d (k + 1) ≤ 1 / d k) :
    ∏ i ∈ range (k + 1), (d i : ℝ) ≤ (a (k + 1) : ℝ) ^ 2 * R d (k + 1) := by
  have hl0 : ∀ i < 0, (0 : ℝ) < (fun _ => 1 : ℕ → ℝ) i := by simp
  let y : ℕ → ℝ := fun i => if i < k + 1 then ySeq (fun _ => 1) 0 1 i else 1 / a (k + 1)
  let x : ℕ → ℝ := fun i => if i < k + 1 then 1 / d i else R d (k + 1)
  have spec := ySeq_spec (l := fun _ => 1) (j₀ := 0) (A := 1) one_pos (by simp) (by simp)
  simp only [zero_add] at spec
  have ap : (0 : ℝ) < a (k + 1) := by exact_mod_cast a_pos _
  have Rp := g.R_pos h
  have sx : ∀ j ≤ k + 1, ∑ i ∈ range j, x i = ∑ i ∈ range j, (1 / d i : ℝ) := fun j hj =>
    sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)
  have sy : ∀ j ≤ k + 1, ∑ i ∈ range j, y i = 1 - 1 / a j := fun j hj => by
    rw [a, ← (spec j).1, sub_sub_cancel]
    exact sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)
  have key := compare (x := x) (y := y) (k + 1)
    (fun i hi => by
      simp only [x]; split_ifs with h'
      · have := g.posR (i := i) (by omega); positivity
      · exact Rp)
    (fun i hi => by
      simp only [y]; split_ifs
      · exact ySeq_pos hl0 i
      · positivity)
    (fun i hi => by
      simp only [x, hi, ite_true]; split_ifs with h'
      · exact g.anti i (by omega)
      · rwa [show i = k by omega])
    (fun j hj => by
      rw [sx j hj, sy j hj]; have := g.curtiss (j := j) (by omega); rw [R] at this; linarith)
  have tot : ∑ i ∈ range (k + 1 + 1), y i - ∑ i ∈ range (k + 1 + 1), x i = 0 := by
    rw [sum_range_succ, sum_range_succ x, sx _ le_rfl, sy _ le_rfl]; simp [x, y, R]
  rw [tot, zero_div, Real.exp_zero, mul_one, prod_range_succ, prod_range_succ x] at key
  have px : ∏ i ∈ range (k + 1), x i = 1 / ∏ i ∈ range (k + 1), (d i : ℝ) := by
    rw [one_div, ← prod_inv_distrib]
    simp only [← one_div]
    exact prod_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have py : ∏ i ∈ range (k + 1), y i = 1 / a (k + 1) := by
    rw [a, ← (spec (k + 1)).2]
    exact prod_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  rw [px, py, show y (k + 1) = 1 / a (k + 1) by simp [y],
    show x (k + 1) = R d (k + 1) by simp [x]] at key
  have P : (0 : ℝ) < ∏ i ∈ range (k + 1), (d i : ℝ) :=
    prod_pos fun i hi => g.posR (by simp at hi; omega)
  rw [div_mul_div_comm, one_mul, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) P] at key
  nlinarith

end Good

/-- `2^(0+1+...+(l-1))`. -/
def E : ℕ → ℕ
  | 0 => 1
  | l + 1 => E l * 2 ^ l

/-- Step 4 of (B). -/
theorem const_bound {j m : ℕ} (hm : 1 ≤ m) (h : 5 ≤ j + m) :
    E m * (m + 2).descFactorial m * a j ^ (m + 1) ≤ 3 * a (j + m) := by
  have big : ∀ k, 4 ≤ k → (k + 4) * 2 ^ (k + 1) ≤ a k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [a_succ]
      have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h2 : 4 ≤ a k := le_trans (by nlinarith) ih
      rw [this]; nlinarith
  have step : ∀ m, 1 ≤ m → 5 ≤ j + m →
      E m * (m + 2).descFactorial m * a j ^ (m + 1) ≤ 3 * a (j + m) →
      E (m + 1) * (m + 1 + 2).descFactorial (m + 1) * a j ^ (m + 1 + 1) ≤ 3 * a (j + (m + 1)) := by
    intro m hm h ih
    have r : (m + 3) * 2 ^ m * a j ≤ a (j + m) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      have h1 := big (j + t) (by omega)
      have h2 : a j ≤ a (j + t) := a_mono (by omega)
      have h3 : 2 ^ (t + 1) ≤ 2 ^ (j + t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : (t + 1 + 3) * 2 ^ (t + 1) ≤ a (j + t) :=
        (Nat.mul_le_mul (by omega) h3).trans h1
      calc (t + 1 + 3) * 2 ^ (t + 1) * a j ≤ a (j + t) * a (j + t) := Nat.mul_le_mul h4 h2
        _ ≤ a (j + (t + 1)) := by rw [← add_assoc, a_succ]; nlinarith
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.succ_descFactorial_succ, E, ← add_assoc, a_succ]
    calc E m * 2 ^ m * ((m + 2 + 1) * (m + 2).descFactorial m) * a j ^ (m + 1 + 1)
        = (E m * (m + 2).descFactorial m * a j ^ (m + 1)) * ((m + 3) * 2 ^ m * a j) := by ring
      _ ≤ (3 * a (j + m)) * a (j + m) := Nat.mul_le_mul ih r
      _ ≤ _ := by nlinarith
  by_cases hj : j ≤ 4
  · obtain ⟨t, rfl⟩ : ∃ t, m = 5 - j + t := ⟨m - (5 - j), by omega⟩
    clear h
    induction t with
    | zero => interval_cases j <;> decide
    | succ t ih => exact step (5 - j + t) (by omega) (by omega) (ih (by omega))
  · clear h
    induction m, hm using Nat.le_induction with
    | base => rw [a_succ]; simp [E, Nat.descFactorial]; 
    | succ m hm ih => exact step m hm (by omega) ih

/-- The case `n = 6` of (B): the text's check over `d₁ ≤ d₂ ≤ d₃`. -/
theorem six_check : ∀ p < 7, ∀ q < 11, ∀ r < 25, p ≤ q ∧ q ≤ r ∧
    0 < p * q * r - (q * r + p * r + p * q) ∧
    r ≤ 3 * (p * q * r) / (p * q * r - (q * r + p * r + p * q)) →
    p * q * r * (3 * (p * q * r) / (p * q * r - (q * r + p * r + p * q))) ≤ 5420 := by
  decide +kernel

theorem five_check : ∀ p < 6, ∀ q < 9, p ≤ q ∧ 0 < p * q - (q + p) ∧
    q ≤ 3 * (p * q) / (p * q - (q + p)) →
    p * q * (3 * (p * q) / (p * q - (q + p))) ≤ 128 := by decide +kernel

theorem four_check : ∀ p < 5, 0 < p - 1 → p * (3 * p / (p - 1)) ≤ 16 := by decide

namespace Good

theorem entry_le (g : Good n d) {j : ℕ} (h : j < n) : d j ≤ (n - j) * a j := by
  have h1 := g.next_le h
  have h2 := g.curtiss h
  have p := g.posR h
  have ap : (0 : ℝ) < a j := by exact_mod_cast a_pos j
  rw [div_le_iff₀ ap] at h2
  have : (d j : ℝ) ≤ (n - j : ℕ) * a j := by nlinarith
  exact_mod_cast this

/-- Steps 2 and 3 of (B). -/
theorem prod_growth (g : Good n d) {j m : ℕ} (hm : j + m + 2 = n)
    (big : ∀ i, j ≤ i → i + 1 < j + m → 1 / (d i : ℝ) ≤ R d (i + 1)) :
    ∀ l ≤ m, (l < m → R d j ≤ 2 ^ l * R d (j + l)) ∧
      (∏ i ∈ range (j + l), (d i : ℝ)) * R d j ^ l ≤
        (∏ i ∈ range j, (d i : ℝ)) * (E l * (m + 2).descFactorial l : ℕ) := by
  intro l
  induction l with
  | zero => intro _; simp [E]
  | succ l ih =>
    intro hl
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h1 := h1 (by omega)
    constructor
    · intro hl'
      have b := big (j + l) (by omega) (by omega)
      rw [R_succ] at b
      rw [← add_assoc, R_succ, pow_succ]
      have : (0 : ℝ) < 2 ^ l := by positivity
      nlinarith
    · have p := g.posR (i := j + l) (by omega)
      have nx := g.next_le (j := j + l) (by omega)
      rw [show n - (j + l) = m + 2 - l by omega] at nx
      have t := g.R_pos (j := j) (by omega)
      have f : (d (j + l) : ℝ) * R d j ≤ 2 ^ l * (m + 2 - l : ℕ) := by
        calc (d (j + l) : ℝ) * R d j ≤ d (j + l) * (2 ^ l * R d (j + l)) := by gcongr
          _ = 2 ^ l * (d (j + l) * R d (j + l)) := by ring
          _ ≤ _ := by gcongr
      have P : (0 : ℝ) ≤ (∏ i ∈ range j, (d i : ℝ)) * (E l * (m + 2).descFactorial l : ℕ) := by
        positivity
      rw [← add_assoc, prod_range_succ, pow_succ, Nat.descFactorial_succ, E]
      calc (∏ i ∈ range (j + l), (d i : ℝ)) * d (j + l) * (R d j ^ l * R d j)
          = ((∏ i ∈ range (j + l), (d i : ℝ)) * R d j ^ l) * (d (j + l) * R d j) := by ring
        _ ≤ ((∏ i ∈ range j, (d i : ℝ)) * (E l * (m + 2).descFactorial l : ℕ)) *
            (2 ^ l * (m + 2 - l : ℕ)) := by
              refine mul_le_mul h2 f (by positivity) P
        _ = _ := by push_cast; ring

/-- (B) for `n ≥ 7`. -/
theorem prod_le_large (g : Good n d) (hn : 7 ≤ n) : ∏ i ∈ range (n - 2), d i ≤ 3 * a (n - 2) := by
  classical
  let P : ℕ → Prop := fun j => j = 0 ∨ ∃ k, j = k + 1 ∧ R d (k + 1) ≤ 1 / d k
  obtain ⟨j, hj, hP, hmax⟩ : ∃ j ≤ n - 3, P j ∧ ∀ i, j < i → i ≤ n - 3 → ¬ P i :=
    ⟨Nat.findGreatest P (n - 3), Nat.findGreatest_le _, Nat.findGreatest_spec (Nat.zero_le _)
      (Or.inl rfl), fun i h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  obtain ⟨m, hm⟩ : ∃ m, j + (m + 1) + 2 = n := ⟨n - 3 - j, by omega⟩
  have big : ∀ i, j ≤ i → i + 1 < j + (m + 1) → 1 / (d i : ℝ) ≤ R d (i + 1) := by
    intro i h1 h2
    by_contra h
    exact hmax (i + 1) (by omega) (by omega) (Or.inr ⟨i, rfl, (not_le.mp h).le⟩)
  have h1 := (g.prod_growth hm big (m + 1) le_rfl).2
  have t := g.R_pos (j := j) (by omega)
  have ct := g.curtiss (j := j) (by omega)
  have ap : (0 : ℝ) < a j := by exact_mod_cast a_pos j
  have h2 : ∏ i ∈ range j, (d i : ℝ) ≤ (a j : ℝ) ^ 2 * R d j := by
    rcases hP with rfl | ⟨k, rfl, hk⟩
    · simp [R, a, ext]
    · exact g.prod_le_of_R_lt (by omega) hk
  set C : ℕ := E (m + 1) * (m + 1 + 2).descFactorial (m + 1) with hC
  set T : ℝ := ∏ i ∈ range (j + (m + 1)), (d i : ℝ) with hT
  have T0 : 0 ≤ T := by positivity
  have h3 : T * R d j ^ m ≤ (a j : ℝ) ^ 2 * C := by
    have : (T * R d j ^ m) * R d j ≤ ((a j : ℝ) ^ 2 * C) * R d j := by
      calc (T * R d j ^ m) * R d j = T * R d j ^ (m + 1) := by ring
        _ ≤ _ := h1
        _ ≤ ((a j : ℝ) ^ 2 * R d j) * C := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this t
  have h4 : T ≤ C * (a j : ℝ) ^ (m + 1 + 1) := by
    have one : 1 ≤ (R d j * a j) ^ m := one_le_pow₀ ((div_le_iff₀ ap).mp ct)
    calc T = T * 1 := (mul_one T).symm
      _ ≤ T * (R d j * a j) ^ m := by gcongr
      _ = (T * R d j ^ m) * (a j : ℝ) ^ m := by rw [mul_pow]; ring
      _ ≤ ((a j : ℝ) ^ 2 * C) * (a j : ℝ) ^ m := by gcongr
      _ = _ := by ring
  have h5 := const_bound (j := j) (m := m + 1) (by omega) (by omega)
  rw [← hC] at h5
  rw [show n - 2 = j + (m + 1) by omega]
  have h6 : T ≤ (3 * a (j + (m + 1)) : ℕ) := h4.trans (by exact_mod_cast h5)
  rw [hT] at h6
  exact_mod_cast h6

/-- (B): the product of all but the two largest entries. -/
theorem prod_le (g : Good n d) (hn : 4 ≤ n) : ∏ i ∈ range (n - 2), d i ≤ 3 * a (n - 2) + 2 := by
  rcases Nat.lt_or_ge n 7 with h | h
  swap
  · exact (g.prod_le_large h).trans (by omega)
  have e0 := g.entry_le (j := 0) (by omega)
  have e1 := g.entry_le (j := 1) (by omega)
  have e2 := g.entry_le (j := 2) (by omega)
  have p0 := g.posR (i := 0) (by omega)
  have p1 := g.posR (i := 1) (by omega)
  have p2 := g.posR (i := 2) (by omega)
  have m0 := g.mono 0 (by omega)
  have m1 := g.mono 1 (by omega)
  have m2 := g.mono 2 (by omega)
  simp only [zero_add, Nat.reduceAdd] at m0 m1 m2
  interval_cases n
  · -- n = 4
    obtain ⟨N, hN, e⟩ := g.exists_num (j := 1) (by omega)
    have nx := g.next_le (j := 1) (by omega)
    simp only [R, prod_range_one, sum_range_one] at e nx
    have e' : d 0 = N + 1 := by
      have : (d 0 : ℝ) = N + 1 := by rw [← e]; field_simp; ring
      exact_mod_cast this
    have k : d 1 * (d 0 - 1) ≤ 3 * d 0 := by
      rw [show d 0 - 1 = N by omega]
      have : (d 1 : ℝ) * N ≤ 3 * d 0 := by rw [← e]; push_cast at nx; nlinarith
      exact_mod_cast this
    have := four_check (d 0) (by simp [a, ext] at e0; omega) (by omega)
    have k2 := (Nat.le_div_iff_mul_le (show 0 < d 0 - 1 by omega)).mpr k
    simp only [prod_range_succ, prod_range_zero, one_mul]
    exact (Nat.mul_le_mul_left _ k2).trans (this.trans (by decide))
  · -- n = 5
    obtain ⟨N, hN, e⟩ := g.exists_num (j := 2) (by omega)
    have nx := g.next_le (j := 2) (by omega)
    simp only [R, prod_range_succ, sum_range_succ, prod_range_zero, sum_range_zero, one_mul, zero_add]
      at e nx
    have e' : d 0 * d 1 = N + (d 1 + d 0) := by
      have : (d 0 * d 1 : ℝ) = N + (d 1 + d 0) := by rw [← e]; push_cast; field_simp; ring
      exact_mod_cast this
    have k : d 2 * (d 0 * d 1 - (d 1 + d 0)) ≤ 3 * (d 0 * d 1) := by
      rw [show d 0 * d 1 - (d 1 + d 0) = N by omega]
      have q : (0 : ℝ) < d 0 * d 1 := by positivity
      have : (d 2 : ℝ) * N ≤ 3 * (d 0 * d 1) := by rw [← e]; push_cast at nx ⊢; nlinarith
      exact_mod_cast this
    have k2 := (Nat.le_div_iff_mul_le (show 0 < d 0 * d 1 - (d 1 + d 0) by omega)).mpr k
    have := five_check (d 0) (by simp [a, ext] at e0; omega) (d 1) (by simp [a, ext] at e1; omega)
      ⟨m0, by omega, m1.trans k2⟩
    simp only [prod_range_succ, prod_range_zero, one_mul]
    exact (Nat.mul_le_mul_left _ k2).trans (this.trans (by decide))
  · -- n = 6
    obtain ⟨N, hN, e⟩ := g.exists_num (j := 3) (by omega)
    have nx := g.next_le (j := 3) (by omega)
    simp only [R, prod_range_succ, sum_range_succ, prod_range_zero, sum_range_zero, one_mul, zero_add]
      at e nx
    have e' : d 0 * d 1 * d 2 = N + (d 1 * d 2 + d 0 * d 2 + d 0 * d 1) := by
      have : (d 0 * d 1 * d 2 : ℝ) = N + (d 1 * d 2 + d 0 * d 2 + d 0 * d 1) := by
        rw [← e]; push_cast; field_simp; ring
      exact_mod_cast this
    have hs : d 0 * d 1 * d 2 - (d 1 * d 2 + d 0 * d 2 + d 0 * d 1) = N := by omega
    have k : d 3 * (d 0 * d 1 * d 2 - (d 1 * d 2 + d 0 * d 2 + d 0 * d 1)) ≤
        3 * (d 0 * d 1 * d 2) := by
      rw [hs]
      have q : (0 : ℝ) < d 0 * d 1 * d 2 := by positivity
      have : (d 3 : ℝ) * N ≤ 3 * (d 0 * d 1 * d 2) := by
        rw [← e]; push_cast at nx ⊢; nlinarith
      exact_mod_cast this
    have k2 := (Nat.le_div_iff_mul_le (by rw [hs]; exact hN)).mpr k
    have := six_check (d 0) (by simp [a, ext] at e0; omega) (d 1) (by simp [a, ext] at e1; omega)
      (d 2) (by simp [a, ext] at e2; omega) ⟨m0, m1, by rw [hs]; exact hN, m2.trans k2⟩
    simp only [prod_range_succ, prod_range_zero, one_mul]
    exact (Nat.mul_le_mul_left _ k2).trans (this.trans (by decide))

end Good

end StarCritical
