/-
Theorem D of the paper: for a prime `q ≥ 7` and `λ = (q - 1) / q`, no two distinct positive words with
at most four runs each have the same product.

Proof as in the paper, Section 7:
* reductions: cancel a common first or last letter (the generators are invertible); a nonempty positive
  word is not the identity;
* the ratio argument forces the first runs, and (mirrored) the last runs, to be `1`;
* one run against three, two against two or four: an entry that is `0` or `1` on one side only;
* three runs: `a z = 2 Q`; four runs: `a z w = Q (z + w + 1)`, with `a = 2 q - 1`.
Deviation from the paper in the last step: the congruences modulo `a` are replaced by explicit
witnesses (`4 (a z - Q) + 1 = a (4 z - 2 q - 1)` and so on), since `4 Q - 1 = a (2 q + 1)`.
-/
import LeanProofs.Guyot.Basic

namespace Guyot

open Matrix

/-! ### Positive matrices -/

/-- Nonnegative entries and diagonal at least `1`: every positive word has this shape. -/
def Pos (M : M2) : Prop := 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 1 ≤ M 0 0 ∧ 1 ≤ M 1 1

lemma Pos.mul {M N : M2} (hM : Pos M) (hN : Pos N) : Pos (M * N) := by
  obtain ⟨a1, a2, a3, a4⟩ := hM
  obtain ⟨b1, b2, b3, b4⟩ := hN
  simp only [Pos, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ M 0 0) b1, mul_nonneg a1 (by linarith : (0 : ℚ) ≤ N 1 1)]
  · nlinarith [mul_nonneg a2 (by linarith : (0 : ℚ) ≤ N 0 0), mul_nonneg (by linarith : (0 : ℚ) ≤ M 1 1) b2]
  · nlinarith [mul_nonneg a1 b2, one_le_mul_of_one_le_of_one_le a3 b3]
  · nlinarith [mul_nonneg a2 b1, one_le_mul_of_one_le_of_one_le a4 b4]

lemma pos_gen {t : ℚ} (ht : 0 ≤ t) (b : Bool) : Pos (gen t b) := by
  cases b <;> simp [Pos, gen, shA, shB, ht]

lemma pos_shA {a : ℚ} (ha : 0 ≤ a) : Pos (shA a) := by simp [Pos, shA, ha]

lemma pos_shB {a : ℚ} (ha : 0 ≤ a) : Pos (shB a) := by simp [Pos, shB, ha]

lemma pos_eval {t : ℚ} (ht : 0 ≤ t) (w : List Bool) : Pos (eval t w) := by
  induction w with
  | nil => simp [Pos]
  | cons b w ih => rw [eval_cons]; exact (pos_gen ht b).mul ih

/-- A nonempty positive word is not the identity. -/
lemma eval_ne_one {t : ℚ} (ht : 0 < t) {w : List Bool} (hw : w ≠ []) : eval t w ≠ 1 := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨n1, n2, n3, n4⟩ := pos_eval ht.le w
  rw [eval_cons]
  intro h
  cases b
  · have := congrFun (congrFun h 1) 0
    simp [gen, shB, Matrix.mul_apply, Fin.sum_univ_two] at this
    nlinarith
  · have := congrFun (congrFun h 0) 1
    simp [gen, shA, Matrix.mul_apply, Fin.sum_univ_two] at this
    nlinarith

lemma gen_inv (t : ℚ) (b : Bool) : gen (-t) b * gen t b = 1 := by
  cases b <;> simp only [gen] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two]

lemma gen_inv' (t : ℚ) (b : Bool) : gen t b * gen (-t) b = 1 := by
  simpa using gen_inv (-t) b

lemma cancel_left {t : ℚ} {b : Bool} {M N : M2} (h : gen t b * M = gen t b * N) : M = N := by
  have := congrArg (gen (-t) b * ·) h
  simpa [← mul_assoc, gen_inv] using this

lemma cancel_right {t : ℚ} {b : Bool} {M N : M2} (h : M * gen t b = N * gen t b) : M = N := by
  have := congrArg (· * gen (-t) b) h
  simpa [mul_assoc, gen_inv'] using this

lemma eval_concat (t : ℚ) (l : List Bool) (b : Bool) : eval t (l ++ [b]) = eval t l * gen t b := by
  rw [eval_append, eval_cons, eval_nil, mul_one]

/-! ### Counting runs -/

/-- The number of runs of a word: maximal blocks of equal letters. -/
def nruns : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => nruns (b :: l) + if a = b then 0 else 1

lemma nruns_tail_le (a : Bool) (l : List Bool) : nruns l ≤ nruns (a :: l) := by
  cases l with
  | nil => simp [nruns]
  | cons b l => simp only [nruns]; omega

lemma nruns_concat_le (l : List Bool) (b : Bool) : nruns l ≤ nruns (l ++ [b]) := by
  induction l with
  | nil => simp [nruns]
  | cons a l ih =>
    cases l with
    | nil => simp [nruns]
    | cons c r =>
      simp only [List.cons_append, nruns] at ih ⊢
      omega

/-- Every nonempty word is `runs b xs` for its first letter `b`, positive runs, `nruns` of them. -/
lemma exists_runs : ∀ (w : List Bool) (b : Bool), w.head? = some b →
    ∃ xs : List ℕ, (∀ x ∈ xs, 0 < x) ∧ xs.length = nruns w ∧ w = runs b xs
  | [], _, h => by simp at h
  | [a], b, h => by
    simp at h; subst h
    exact ⟨[1], by simp, by simp [nruns], by simp [runs]⟩
  | a :: c :: r, b, h => by
    simp at h; subst h
    obtain ⟨xs, hpos, hlen, hw⟩ := exists_runs (c :: r) c rfl
    by_cases hca : c = a
    · subst hca
      obtain ⟨x, xs, rfl⟩ : ∃ x xs', xs = x :: xs' := by
        rcases xs with _ | ⟨x, xs⟩
        · simp [runs] at hw
        · exact ⟨x, xs, rfl⟩
      refine ⟨(x + 1) :: xs, ?_, ?_, ?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hpos y (by simp [hy])
      · simp only [nruns, if_true, add_zero, List.length_cons] at hlen ⊢; omega
      · simp only [runs, List.replicate_succ, List.cons_append] at hw ⊢
        rw [hw]
    · have hc : c = !a := by cases a <;> cases c <;> simp_all
      refine ⟨1 :: xs, ?_, ?_, ?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hpos y hy
      · simp only [nruns, List.length_cons, if_neg (Ne.symm hca)]; omega
      · simp only [runs, List.replicate_one, List.singleton_append]
        rw [← hc]
        exact congrArg _ hw

lemma runs_getLast? (b : Bool) (x : ℕ) (hx : 0 < x) :
    ∀ (xs : List ℕ), (∀ y ∈ xs, 0 < y) →
      (runs b (x :: xs)).getLast? = some (if xs.length % 2 = 0 then b else !b)
  | [], _ => by
    simp only [runs, List.append_nil, List.getLast?_replicate, if_neg (Nat.pos_iff_ne_zero.mp hx)]
    simp
  | y :: ys, hy => by
    have ih := runs_getLast? (!b) y (hy y (by simp)) ys (fun z hz ↦ hy z (by simp [hz]))
    have hne : runs (!b) (y :: ys) ≠ [] := runs_ne_nil (hy y (by simp))
    rw [show runs b (x :: y :: ys) = List.replicate x b ++ runs (!b) (y :: ys) from rfl,
      List.getLast?_append_of_ne_nil _ hne, ih]
    simp only [List.length_cons, Bool.not_not]
    rcases Nat.mod_two_eq_zero_or_one ys.length with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]

/-! ### The ratio argument -/

/-- First runs (paper, Section 7): `A^x N = B^y V` with `N`, `V` positive forces `t^2 x y < 1`. -/
lemma ratio {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) {N V : M2} (hN : Pos N) (hV : Pos V)
    (h : shA a * N = shB c * V) : a * c < 1 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  obtain ⟨v1, v2, v3, v4⟩ := hV
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 1) 0
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  by_contra hac
  push Not at hac
  nlinarith [mul_nonneg ha v2, mul_nonneg (mul_nonneg ha hc) (by linarith : (0 : ℚ) ≤ V 0 0)]

/-- Last runs, the mirror image: `N A^x = V B^y` forces `t^2 x y < 1`. -/
lemma ratio' {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) {N V : M2} (hN : Pos N) (hV : Pos V)
    (h : N * shA a = V * shB c) : a * c < 1 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  obtain ⟨v1, v2, v3, v4⟩ := hV
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  by_contra hac
  push Not at hac
  nlinarith [mul_nonneg hc n1, mul_nonneg (mul_nonneg ha hc) (by linarith : (0 : ℚ) ≤ N 0 0)]

lemma eq_one_of_ratio {t : ℚ} (ht : 1 / 2 < t ^ 2) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : t * x * (t * y) < 1) : x = 1 ∧ y = 1 := by
  have hx1 : (1 : ℚ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℚ) ≤ y := by exact_mod_cast hy
  have hxy : (x : ℚ) * y < 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have : x * y < 2 := by exact_mod_cast hxy
  constructor <;> nlinarith

/-! ### Entries that separate one- and two-run words -/

lemma shB_mul_10 {c : ℚ} {N : M2} (hN : Pos N) : c ≤ (shB c * N) 1 0 + (1 - N 0 0) * c := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  simp [shB, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith

/-- A word `B^a N A^b` has bottom-right entry at least `1 + a b`. -/
lemma BA_11 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {N : M2} (hN : Pos N) :
    1 + a * b ≤ (shB a * N * shA b) 1 1 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  nlinarith [mul_nonneg ha n1, mul_nonneg hb n2, mul_le_mul_of_nonneg_left n3 (mul_nonneg ha hb)]

/-- A word `A^a N B^b` has top-left entry at least `1 + a b`. -/
lemma AB_00 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {N : M2} (hN : Pos N) :
    1 + a * b ≤ (shA a * N * shB b) 0 0 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  nlinarith [mul_nonneg ha n2, mul_nonneg hb n1, mul_le_mul_of_nonneg_left n4 (mul_nonneg ha hb)]

/-! ### The arithmetic endings -/

/-- Three runs: `y (2 q - 1) = 2 q ^ 2` has no solution (`(y - q)(2 q - 1) = q` and `0 < q < 2 q - 1`). -/
lemma no_three {q : ℕ} (hq : 2 ≤ q) {y : ℕ} (h : (y : ℤ) * (2 * q - 1) = 2 * (q : ℤ) ^ 2) : False := by
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have key : ((y : ℤ) - q) * (2 * q - 1) = q := by linear_combination h
  rcases le_or_gt (y : ℤ) q with hy | hy
  · nlinarith
  · nlinarith

/-- The last step: `(a m - 1)(a n - 1) = (a + 1)^2 + 4 a` with both factors positive and `a ≥ 13` is
impossible. -/
lemma no_mn {a m n : ℤ} (ha : 13 ≤ a) (hm : 0 < a * m - 1) (hn : 0 < a * n - 1)
    (h : (a * m - 1) * (a * n - 1) = (a + 1) ^ 2 + 4 * a) : False := by
  have hm1 : 1 ≤ m := by
    by_contra hc; push Not at hc; nlinarith
  have hn1 : 1 ≤ n := by
    by_contra hc; push Not at hc; nlinarith
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · nlinarith
    · have h1 : 2 * a - 1 ≤ a * n - 1 := by nlinarith
      nlinarith
  · have h1 : 2 * a - 1 ≤ a * m - 1 := by nlinarith
    have h2 : a - 1 ≤ a * n - 1 := by nlinarith
    nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]

/-- One case of the `q`-adic split: `q` does not divide `X = a z - Q`, so `q ^ 2` divides `Y`. -/
lemma split_coprime {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) {z w : ℤ}
    (hX : 0 < (2 * q - 1) * z - q ^ 2) (hY : 0 < (2 * q - 1) * w - q ^ 2)
    (hXY : ((2 * q - 1) * z - q ^ 2) * ((2 * q - 1) * w - q ^ 2) = (q : ℤ) ^ 2 * (q ^ 2 + (2 * q - 1)))
    (hndvd : ¬ (q : ℤ) ∣ (2 * q - 1) * z - q ^ 2) : False := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcop : IsCoprime ((q : ℤ) ^ 2) ((2 * q - 1) * z - q ^ 2) :=
    ((Prime.coprime_iff_not_dvd hp).mpr hndvd).pow_left
  obtain ⟨v0, hv0⟩ : (q : ℤ) ^ 2 ∣ (2 * q - 1) * w - q ^ 2 :=
    hcop.dvd_of_dvd_mul_left ⟨q ^ 2 + (2 * q - 1), by rw [hXY]⟩
  have hq0 : (q : ℤ) ^ 2 ≠ 0 := by positivity
  have huv : ((2 * q - 1) * z - q ^ 2) * v0 = q ^ 2 + (2 * q - 1) := by
    apply mul_left_cancel₀ hq0
    rw [hv0] at hXY
    linear_combination hXY
  have hq7 : (7 : ℤ) ≤ q := by exact_mod_cast h7
  have hv0pos : 0 < v0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℤ) ≤ q ^ 2) hc]
  refine no_mn (a := 2 * q - 1) (m := 4 * z - 2 * q - 1) (n := 4 * w - (2 * q + 1) * (v0 + 1))
    (by linarith) (by nlinarith) (by nlinarith) ?_
  linear_combination 4 * huv + 16 * ((2 * (q : ℤ) - 1) * z - q ^ 2) * hv0

/-- Four runs: `(2 q - 1) z w = q ^ 2 (z + w + 1)` has no solution for prime `q ≥ 7`. -/
lemma no_four {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) {z w : ℕ}
    (h : (2 * (q : ℤ) - 1) * z * w = (q : ℤ) ^ 2 * (z + w + 1)) : False := by
  have hq7 : (7 : ℤ) ≤ q := by exact_mod_cast h7
  have hz0 : (0 : ℤ) < z := by
    rcases Nat.eq_zero_or_pos z with rfl | h0
    · push_cast at h; nlinarith
    · exact_mod_cast h0
  have hw0 : (0 : ℤ) < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · push_cast at h; nlinarith
    · exact_mod_cast h0
  have hX : 0 < (2 * q - 1) * (z : ℤ) - q ^ 2 := by nlinarith
  have hY : 0 < (2 * q - 1) * (w : ℤ) - q ^ 2 := by nlinarith
  have hXY : ((2 * q - 1) * (z : ℤ) - q ^ 2) * ((2 * q - 1) * w - q ^ 2) =
      (q : ℤ) ^ 2 * (q ^ 2 + (2 * q - 1)) := by
    linear_combination (2 * (q : ℤ) - 1) * h
  by_cases hdX : (q : ℤ) ∣ (2 * q - 1) * (z : ℤ) - q ^ 2
  · by_cases hdY : (q : ℤ) ∣ (2 * q - 1) * (w : ℤ) - q ^ 2
    · obtain ⟨u0, hu0⟩ := hdX
      obtain ⟨v0, hv0⟩ := hdY
      have hq0 : (q : ℤ) ^ 2 ≠ 0 := by positivity
      have huv : u0 * v0 = q ^ 2 + (2 * q - 1) := by
        apply mul_left_cancel₀ hq0
        rw [hu0, hv0] at hXY
        linear_combination hXY
      have hu : 0 < u0 := by
        by_contra hc; push Not at hc; nlinarith
      have hv : 0 < v0 := by
        by_contra hc; push Not at hc; nlinarith
      refine no_mn (a := 2 * q - 1) (m := 4 * z - 2 * u0 - 2 * q - 1)
        (n := 4 * w - 2 * v0 - 2 * q - 1) (by linarith) (by nlinarith) (by nlinarith) ?_
      linear_combination (4 * ((2 * (q : ℤ) - 1) * (4 * w - 2 * v0 - 2 * q - 1) - 1)) * hu0 +
        8 * u0 * hv0 + 4 * huv
    · exact split_coprime hq h7 hY hX (by linear_combination hXY) hdY
  · exact split_coprime hq h7 hX hY hXY hdX

/-! ### The cases, by numbers of runs -/

section cases

variable {t : ℚ}

lemma shB_mul_10' {c : ℚ} (hc : 0 ≤ c) {N : M2} (hN : Pos N) : c ≤ (shB c * N) 1 0 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  simp [shB, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left n3 hc]

lemma shA_mul_01 {c : ℚ} (hc : 0 ≤ c) {N : M2} (hN : Pos N) : c ≤ (shA c * N) 0 1 := by
  obtain ⟨n1, n2, n3, n4⟩ := hN
  simp [shA, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left n4 hc]

lemma c11 (ht : 0 < t) {x a : ℕ} (hx : 0 < x) (h : shA (t * x) = shB (t * a)) : False := by
  have := congrFun (congrFun h 0) 1
  simp [shA, shB, ht.ne', hx.ne'] at this

lemma c13 (ht : 0 < t) {x a b c : ℕ} (ha : 0 < a)
    (h : shA (t * x) = shB (t * a) * (shA (t * b) * shB (t * c))) : False := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have h1 := shB_mul_10' (c := t * a) (by positivity)
    ((pos_shA (by positivity : (0 : ℚ) ≤ t * b)).mul (pos_shB (by positivity : (0 : ℚ) ≤ t * c)))
  rw [← h] at h1
  simp [shA] at h1
  nlinarith

lemma c31 (ht : 0 < t) {x y z a : ℕ} (hx : 0 < x)
    (h : shA (t * x) * (shB (t * y) * shA (t * z)) = shB (t * a)) : False := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have h1 := shA_mul_01 (c := t * x) (by positivity)
    ((pos_shB (by positivity : (0 : ℚ) ≤ t * y)).mul (pos_shA (by positivity : (0 : ℚ) ≤ t * z)))
  rw [h] at h1
  simp [shB] at h1
  nlinarith

lemma c22 (ht : 0 < t) {x y a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : shA (t * x) * shB (t * y) = shB (t * a) * shA (t * b)) : False := by
  have := congrFun (congrFun h 1) 1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two, ht.ne', ha.ne', hb.ne'] at this

lemma c24 (ht : 0 < t) {x y a b c d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : shA (t * x) * shB (t * y) = shB (t * a) * (shA (t * b) * (shB (t * c) * shA (t * d)))) :
    False := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h1 := BA_11 (a := t * a) (b := t * d) (by positivity) (by positivity)
    ((pos_shA (by positivity : (0 : ℚ) ≤ t * b)).mul (pos_shB (by positivity : (0 : ℚ) ≤ t * c)))
  simp only [Matrix.mul_assoc] at h1
  rw [← h] at h1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at h1
  nlinarith [mul_pos (mul_pos ht ha') (mul_pos ht hd')]

lemma c42 (ht : 0 < t) {x y z w a b : ℕ} (hx : 0 < x) (hw : 0 < w)
    (h : shA (t * x) * (shB (t * y) * (shA (t * z) * shB (t * w))) = shB (t * a) * shA (t * b)) :
    False := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have h1 := AB_00 (a := t * x) (b := t * w) (by positivity) (by positivity)
    ((pos_shB (by positivity : (0 : ℚ) ≤ t * y)).mul (pos_shA (by positivity : (0 : ℚ) ≤ t * z)))
  simp only [Matrix.mul_assoc] at h1
  rw [h] at h1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at h1
  nlinarith [mul_pos (mul_pos ht hx') (mul_pos ht hw')]

/-- The value `t = (q - 1) / q` and the facts the cases use. -/
structure Tfacts (q : ℕ) (t : ℚ) : Prop where
  pos : 0 < t
  half : 1 / 2 < t ^ 2
  lt_one : t ^ 2 < 1
  sq : t ^ 2 * (q : ℚ) ^ 2 = ((q : ℚ) - 1) ^ 2

lemma tfacts {q : ℕ} (h7 : 7 ≤ q) : Tfacts q (((q : ℚ) - 1) / q) := by
  have hq : (7 : ℚ) ≤ q := by exact_mod_cast h7
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have h67 : (6 : ℚ) / 7 ≤ ((q : ℚ) - 1) / q := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlt : ((q : ℚ) - 1) / q < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hpos : 0 < ((q : ℚ) - 1) / q := by linarith
  refine ⟨hpos, by nlinarith, by nlinarith, by field_simp⟩

lemma c33 {q : ℕ} (h7 : 7 ≤ q) (hT : Tfacts q t) {x y z a b c : ℕ} (hx : 0 < x) (hz : 0 < z)
    (ha : 0 < a) (hc : 0 < c)
    (h : shA (t * x) * (shB (t * y) * shA (t * z)) = shB (t * a) * (shA (t * b) * shB (t * c))) :
    False := by
  have ht := hT.pos
  obtain ⟨rfl, rfl⟩ : x = 1 ∧ a = 1 := eq_one_of_ratio hT.half hx ha
    (ratio (by positivity) (by positivity)
      ((pos_shB (by positivity)).mul (pos_shA (by positivity)))
      ((pos_shA (by positivity)).mul (pos_shB (by positivity))) h)
  obtain ⟨rfl, rfl⟩ : z = 1 ∧ c = 1 := by
    have h' : shA t * shB (t * y) * shA (t * z) = shB t * shA (t * b) * shB (t * c) := by
      simpa [Matrix.mul_assoc] using h
    exact eq_one_of_ratio hT.half hz hc (ratio' (by positivity) (by positivity)
      ((pos_shA (by positivity)).mul (pos_shB (by positivity)))
      ((pos_shB (by positivity)).mul (pos_shA (by positivity))) h')
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  have hyb : (y : ℚ) = b := by
    have : t ^ 2 * ((y : ℚ) - b) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp this with h0 | h0
    · nlinarith [hT.half]
    · linarith
  rw [← hyb] at e01
  have k : (1 - t ^ 2) * (y : ℚ) = 2 := by
    have : t * ((1 - t ^ 2) * (y : ℚ) - 2) = 0 := by linear_combination -e01
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  apply no_three (q := q) (by omega) (y := y)
  have hq : (y : ℚ) * (2 * (q : ℚ) - 1) = 2 * (q : ℚ) ^ 2 := by
    linear_combination (q : ℚ) ^ 2 * k + (y : ℚ) * hT.sq
  exact_mod_cast hq

lemma c44 {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (hT : Tfacts q t) {x y z w a b c d : ℕ} (hx : 0 < x)
    (hw : 0 < w) (ha : 0 < a) (hd : 0 < d)
    (h : shA (t * x) * (shB (t * y) * (shA (t * z) * shB (t * w))) =
      shB (t * a) * (shA (t * b) * (shB (t * c) * shA (t * d)))) : False := by
  have ht := hT.pos
  obtain ⟨rfl, rfl⟩ : x = 1 ∧ a = 1 := eq_one_of_ratio hT.half hx ha
    (ratio (by positivity) (by positivity)
      ((pos_shB (by positivity)).mul ((pos_shA (by positivity)).mul (pos_shB (by positivity))))
      ((pos_shA (by positivity)).mul ((pos_shB (by positivity)).mul (pos_shA (by positivity)))) h)
  obtain ⟨rfl, rfl⟩ : d = 1 ∧ w = 1 := by
    have h' : shB t * shA (t * b) * shB (t * c) * shA (t * d) =
        shA t * shB (t * y) * shA (t * z) * shB (t * w) := by
      simpa [Matrix.mul_assoc] using h.symm
    exact eq_one_of_ratio hT.half hd hw (ratio' (by positivity) (by positivity)
      (((pos_shB (by positivity)).mul (pos_shA (by positivity))).mul (pos_shB (by positivity)))
      (((pos_shA (by positivity)).mul (pos_shB (by positivity))).mul (pos_shA (by positivity))) h')
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [shA, shB, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : 1 - t ^ 2 ≠ 0 := by linarith [hT.lt_one]
  have hzy : (z : ℚ) * y = b * c := by
    have : t ^ 2 * (1 - t ^ 2) * ((z : ℚ) * y - b * c) = 0 := by
      linear_combination e00 + e11 - t * (e01 + e10)
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) ht0
      · exact absurd h0 h1
    · linarith
  have hzb : (z : ℚ) = b := by
    have : t * ((z : ℚ) - b) = 0 := by linear_combination e01 - t ^ 3 * hzy
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ht0
    · linarith
  have hyc : (y : ℚ) = c := by
    have : t * ((y : ℚ) - c) = 0 := by linear_combination e10 - t ^ 3 * hzy
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ht0
    · linarith
  rw [← hzb, ← hyc] at e00
  have k : (1 - t ^ 2) * y * z = y + z + 1 := by
    have : t ^ 2 * ((1 - t ^ 2) * y * z - (y + z + 1)) = 0 := by linear_combination -e00
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) ht0
    · linarith
  apply no_four hq h7 (z := y) (w := z)
  have hq' : (2 * (q : ℚ) - 1) * y * z = (q : ℚ) ^ 2 * (y + z + 1) := by
    linear_combination (q : ℚ) ^ 2 * k + (y : ℚ) * z * hT.sq
  exact_mod_cast hq'

end cases

/-! ### Theorem D -/

/-- Words that start with different letters and end with different letters, at most four runs each. -/
lemma core {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (xs ys : List ℕ) (hx : ∀ x ∈ xs, 0 < x)
    (hy : ∀ y ∈ ys, 0 < y) (hxn : xs ≠ []) (hyn : ys ≠ []) (hx4 : xs.length ≤ 4)
    (hy4 : ys.length ≤ 4) (hl : (runs true xs).getLast? ≠ (runs false ys).getLast?) :
    eval (((q : ℚ) - 1) / q) (runs true xs) ≠ eval (((q : ℚ) - 1) / q) (runs false ys) := by
  have hT := tfacts h7
  set t := ((q : ℚ) - 1) / q
  intro he
  obtain ⟨x1, xs, rfl⟩ := List.exists_cons_of_ne_nil hxn
  obtain ⟨y1, ys, rfl⟩ := List.exists_cons_of_ne_nil hyn
  rw [runs_getLast? _ _ (hx x1 (by simp)) xs (fun z hz ↦ hx z (by simp [hz])),
    runs_getLast? _ _ (hy y1 (by simp)) ys (fun z hz ↦ hy z (by simp [hz]))] at hl
  rcases xs with _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, xs⟩⟩⟩⟩ <;>
  rcases ys with _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, ys⟩⟩⟩⟩ <;>
  simp only [List.length_cons, List.length_nil] at hx4 hy4 hl <;>
  (try omega) <;> (try (simp at hl; done)) <;>
  simp only [runs, Bool.not_true, Bool.not_false, List.append_nil, eval_append,
    eval_replicate_true, eval_replicate_false] at he
  · exact c11 hT.pos (hx _ (by simp)) he
  · exact c13 hT.pos (hy _ (by simp)) he
  · exact c22 hT.pos (hy _ (by simp)) (hy _ (by simp)) he
  · exact c24 hT.pos (hy _ (by simp)) (hy _ (by simp)) he
  · exact c31 hT.pos (hx _ (by simp)) he
  · exact c33 h7 hT (hx _ (by simp)) (hx _ (by simp)) (hy _ (by simp)) (hy _ (by simp)) he
  · exact c42 hT.pos (hx _ (by simp)) (hx _ (by simp)) he
  · exact c44 hq h7 hT (hx _ (by simp)) (hx _ (by simp)) (hy _ (by simp)) (hy _ (by simp)) he

/-- `core` for any two words with different first letters and different last letters. -/
lemma core' {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (hh : u.head? ≠ v.head?) (hl : u.getLast? ≠ v.getLast?) (hru : nruns u ≤ 4)
    (hrv : nruns v ≤ 4) : eval (((q : ℚ) - 1) / q) u ≠ eval (((q : ℚ) - 1) / q) v := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  have hab : b = !a := by cases a <;> cases b <;> simp_all
  subst hab
  -- the word starting with `A` goes first
  suffices key : ∀ u v : List Bool, u.head? = some true → v.head? = some false →
      u.getLast? ≠ v.getLast? → nruns u ≤ 4 → nruns v ≤ 4 →
      eval (((q : ℚ) - 1) / q) u ≠ eval (((q : ℚ) - 1) / q) v by
    cases a
    · exact fun h ↦ key _ _ rfl rfl (Ne.symm hl) hrv hru h.symm
    · exact key _ _ rfl rfl hl hru hrv
  intro u v hu hv hl hru hrv
  obtain ⟨xs, hxp, hxl, rfl⟩ := exists_runs u true hu
  obtain ⟨ys, hyp, hyl, rfl⟩ := exists_runs v false hv
  have hxn : xs ≠ [] := by rintro rfl; simp [runs] at hu
  have hyn : ys ≠ [] := by rintro rfl; simp [runs] at hv
  exact core hq h7 xs ys hxp hyp hxn hyn (by omega) (by omega) hl

/-- **Theorem D.** Let `q ≥ 7` be prime and `λ = (q - 1) / q`. No two distinct positive words in `A`
and `B`, each with at most four runs, are equal in `S_λ`. -/
theorem theorem_D {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (u v : List Bool) (hu : u ≠ [])
    (hv : v ≠ []) (huv : u ≠ v) (hru : nruns u ≤ 4) (hrv : nruns v ≤ 4) :
    eval (((q : ℚ) - 1) / q) u ≠ eval (((q : ℚ) - 1) / q) v := by
  have ht := (tfacts h7).pos
  set t := ((q : ℚ) - 1) / q
  clear hu hv
  -- strong induction on the total length: cancel common first and last letters
  induction h : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    intro he
    rcases u with _ | ⟨a, u'⟩
    · exact eval_ne_one ht (by simpa using Ne.symm huv) (by rw [← he]; rfl)
    rcases v with _ | ⟨b, v'⟩
    · exact eval_ne_one ht (List.cons_ne_nil a u') (by rw [he]; rfl)
    by_cases hab : a = b
    · subst hab
      refine ih (u'.length + v'.length) (by simp at h; omega) u' v' (fun e ↦ huv (by rw [e]))
        ((nruns_tail_le a u').trans hru) ((nruns_tail_le a v').trans hrv) rfl ?_
      rw [eval_cons, eval_cons] at he
      exact cancel_left he
    · obtain ⟨u'', c, hu''⟩ : ∃ L c, a :: u' = L ++ [c] := by
        rcases List.eq_nil_or_concat (a :: u') with h0 | ⟨L, c, h0⟩
        · simp at h0
        · exact ⟨L, c, by rw [h0, List.concat_eq_append]⟩
      obtain ⟨v'', d, hv''⟩ : ∃ L d, b :: v' = L ++ [d] := by
        rcases List.eq_nil_or_concat (b :: v') with h0 | ⟨L, d, h0⟩
        · simp at h0
        · exact ⟨L, d, by rw [h0, List.concat_eq_append]⟩
      by_cases hcd : c = d
      · subst hcd
        rw [hu''] at he huv hru h
        rw [hv''] at he huv hrv h
        refine ih (u''.length + v''.length) (by simp at h; omega) u'' v''
          (fun e ↦ huv (by rw [e])) ((nruns_concat_le _ _).trans hru)
          ((nruns_concat_le _ _).trans hrv) rfl ?_
        rw [eval_concat, eval_concat] at he
        exact cancel_right he
      · refine core' hq h7 (a :: u') (b :: v') (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (by simpa using hab) ?_ hru hrv he
        rw [hu'', hv'']
        simpa using hcd

end Guyot
