import Mathlib

/-!
# Two-row monomial immanants on `TP₂`: monomials, rectangles and the splitting identity

Formalisation of Section 3 of V. Jandhyala, *Two-row monomial immanants are nonnegative on `TP₂`
matrices* (Hexagon 2612.01525). The paper works with polynomials in `q = x - 1` and coefficientwise
positivity; here every variable is a real number `x c ≥ 1`, which is all that Lemma 2.2 of the paper
uses, so no polynomial ring is needed. (Deviation recorded: real inequalities replace `⪰`.)

* `mon x e` is the monomial `∏ x_c ^ e_c`, `P x R` the product over a set of cuts.
* A list of rectangles is a function `Rs : ℕ → Finset (Cut n)` read up to a length `m`;
  `cnt Rs m c` counts the rectangles containing the cut `c`.
* `B x e Rs m` is `B_W(R_0,…,R_{m-1})` of the paper, for `W = mon x e`.
* `B_split` is Lemma 3.3(1); `B_nest_le` combines Lemma 3.3(1) and (2) in the form used in
  Section 6 (shrink the first rectangles, then append more).
-/

open Finset

namespace Stembridge2Row

variable {n : ℕ}

/-- A cut `(k, l)`: the point between rows `k, k+1` and columns `l, l+1` (0-based). -/
abbrev Cut (n : ℕ) := Fin n × Fin n

section Monomials

variable (x : Cut n → ℝ)

/-- The monomial `∏_c x_c ^ e_c`. -/
noncomputable def mon (e : Cut n → ℕ) : ℝ := ∏ c, x c ^ e c

/-- `P(R) = ∏_{c ∈ R} x_c`. -/
noncomputable def P (R : Finset (Cut n)) : ℝ := ∏ c ∈ R, x c

/-- Indicator exponent of a set of cuts. -/
def ind (R : Finset (Cut n)) (c : Cut n) : ℕ := if c ∈ R then 1 else 0

/-- Number of the rectangles `Rs 0, …, Rs (m-1)` containing `c`. -/
def cnt (Rs : ℕ → Finset (Cut n)) (m : ℕ) (c : Cut n) : ℕ := #{t ∈ range m | c ∈ Rs t}

/-- The list `Rs 0, …, Rs (m-1)` is feasible for the monomial with exponent `e`:
the product of the `P (Rs t)` divides `mon x e`. -/
def Feasible (e : Cut n → ℕ) (Rs : ℕ → Finset (Cut n)) (m : ℕ) : Prop := ∀ c, cnt Rs m c ≤ e c

/-- `B_W(R_0,…,R_{m-1}) = W / ∏ P(R_t) · ∏ (P(R_t) - 1)` with `W = mon x e`. -/
noncomputable def B (e : Cut n → ℕ) (Rs : ℕ → Finset (Cut n)) (m : ℕ) : ℝ :=
  mon x (fun c ↦ e c - cnt Rs m c) * ∏ t ∈ range m, (P x (Rs t) - 1)

variable {x}

lemma mon_pos (hx : ∀ c, 1 ≤ x c) (e : Cut n → ℕ) : 0 < mon x e :=
  prod_pos fun c _ ↦ pow_pos (lt_of_lt_of_le one_pos (hx c)) _

lemma one_le_P (hx : ∀ c, 1 ≤ x c) (R : Finset (Cut n)) : 1 ≤ P x R := by
  unfold P
  induction R using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    nlinarith [hx a]

lemma P_pos (hx : ∀ c, 1 ≤ x c) (R : Finset (Cut n)) : 0 < P x R :=
  lt_of_lt_of_le one_pos (one_le_P hx R)

lemma mon_add (e f : Cut n → ℕ) : mon x (fun c ↦ e c + f c) = mon x e * mon x f := by
  simp [mon, pow_add, prod_mul_distrib]

lemma mon_ind (R : Finset (Cut n)) : mon x (ind R) = P x R := by
  unfold mon P ind
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ R)]
  have h1 : ∏ c ∈ univ.filter (· ∈ R), x c ^ (if c ∈ R then 1 else 0) = ∏ c ∈ R, x c := by
    rw [show univ.filter (· ∈ R) = R by ext; simp]
    exact prod_congr rfl fun c hc ↦ by simp [hc]
  have h2 : ∏ c ∈ univ.filter (· ∉ R), x c ^ (if c ∈ R then 1 else 0) = 1 :=
    prod_eq_one fun c hc ↦ by simp_all
  rw [h1, h2, mul_one]

lemma cnt_eq_sum (Rs : ℕ → Finset (Cut n)) (m : ℕ) (c : Cut n) :
    cnt Rs m c = ∑ t ∈ range m, ind (Rs t) c := by
  rw [cnt, card_filter]; rfl

lemma cnt_zero (Rs : ℕ → Finset (Cut n)) (c : Cut n) : cnt Rs 0 c = 0 := by simp [cnt]

lemma cnt_succ (Rs : ℕ → Finset (Cut n)) (m : ℕ) (c : Cut n) :
    cnt Rs (m + 1) c = cnt Rs m c + ind (Rs m) c := by
  simp [cnt_eq_sum, sum_range_succ]

lemma cnt_mono (Rs : ℕ → Finset (Cut n)) {m m' : ℕ} (h : m ≤ m') (c : Cut n) :
    cnt Rs m c ≤ cnt Rs m' c :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

lemma Feasible.mono {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m m' : ℕ} (h : Feasible e Rs m')
    (hm : m ≤ m') : Feasible e Rs m := fun c ↦ (cnt_mono Rs hm c).trans (h c)

/-- `mon x (cnt Rs m) = ∏_{t<m} P(Rs t)`. -/
lemma mon_cnt (Rs : ℕ → Finset (Cut n)) (m : ℕ) :
    mon x (cnt Rs m) = ∏ t ∈ range m, P x (Rs t) := by
  induction m with
  | zero => simp [mon, cnt_zero]
  | succ m ih =>
    rw [prod_range_succ, ← ih, ← mon_ind, ← mon_add]
    congr 1
    funext c
    exact cnt_succ Rs m c

lemma B_zero (e : Cut n → ℕ) (Rs : ℕ → Finset (Cut n)) : B x e Rs 0 = mon x e := by
  simp [B, cnt_zero]

lemma B_nonneg (hx : ∀ c, 1 ≤ x c) (e : Cut n → ℕ) (Rs : ℕ → Finset (Cut n)) (m : ℕ) :
    0 ≤ B x e Rs m :=
  mul_nonneg (mon_pos hx _).le (prod_nonneg fun t _ ↦ sub_nonneg.2 (one_le_P hx _))

/-- The portion `B_W(R_0..R_{m-1}) / P(R_m)` written as a product (needs `R_m` feasible). -/
lemma B_div_P (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible e Rs (m + 1)) :
    B x e Rs m / P x (Rs m) =
      mon x (fun c ↦ e c - cnt Rs (m + 1) c) * ∏ t ∈ range m, (P x (Rs t) - 1) := by
  have hsplit : mon x (fun c ↦ e c - cnt Rs m c) =
      mon x (fun c ↦ e c - cnt Rs (m + 1) c) * P x (Rs m) := by
    rw [← mon_ind, ← mon_add]
    congr 1
    funext c
    have := h c
    rw [cnt_succ] at this ⊢
    omega
  rw [B, hsplit, div_eq_iff (P_pos hx _).ne']
  ring

/-- Lemma 3.3(1): `B(R) = B(R)/P(R_m) + B(R, R_m)`. -/
lemma B_split (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible e Rs (m + 1)) :
    B x e Rs m = B x e Rs m / P x (Rs m) + B x e Rs (m + 1) := by
  rw [B_div_P hx h]
  have hsplit : mon x (fun c ↦ e c - cnt Rs m c) =
      mon x (fun c ↦ e c - cnt Rs (m + 1) c) * P x (Rs m) := by
    rw [← mon_ind, ← mon_add]
    congr 1
    funext c
    have := h c
    rw [cnt_succ] at this ⊢
    omega
  simp only [B]
  rw [hsplit, prod_range_succ]
  ring

lemma B_div_P_nonneg (hx : ∀ c, 1 ≤ x c) (e : Cut n → ℕ) (Rs : ℕ → Finset (Cut n)) (m : ℕ) :
    0 ≤ B x e Rs m / P x (Rs m) :=
  div_nonneg (B_nonneg hx _ _ _) (P_pos hx _).le

lemma B_succ_le (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible e Rs (m + 1)) : B x e Rs (m + 1) ≤ B x e Rs m := by
  have := B_split hx h
  have := B_div_P_nonneg hx e Rs m
  linarith

/-- Appending feasible rectangles never increases `B`. -/
lemma B_le_of_le (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m m' : ℕ}
    (hm : m ≤ m') (h : Feasible e Rs m') : B x e Rs m' ≤ B x e Rs m := by
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (B_succ_le hx h).trans (ih (h.mono (Nat.le_succ k)))

/-- Lemma 3.3(2), applied to every rectangle at once: shrinking rectangles never increases `B`. -/
lemma B_shrink (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs Rs' : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible e Rs m) (hsub : ∀ t < m, Rs' t ⊆ Rs t) : B x e Rs' m ≤ B x e Rs m := by
  set D : ℕ → Finset (Cut n) := fun t ↦ Rs t \ Rs' t
  have hcnt : ∀ c, cnt Rs m c = cnt Rs' m c + cnt D m c := by
    intro c
    simp only [cnt_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    have hs := hsub t (mem_range.1 ht)
    by_cases h1 : c ∈ Rs' t
    · simp [ind, D, h1, hs h1]
    · by_cases h2 : c ∈ Rs t <;> simp [ind, D, h1, h2]
  have hmon : mon x (fun c ↦ e c - cnt Rs' m c) =
      mon x (fun c ↦ e c - cnt Rs m c) * ∏ t ∈ range m, P x (D t) := by
    rw [← mon_cnt, ← mon_add]
    congr 1
    funext c
    have := h c
    rw [hcnt c] at this ⊢
    omega
  rw [B, B, hmon, mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ ?_) fun t ht ↦ ?_) (mon_pos hx _).le
  · exact mul_nonneg (P_pos hx _).le (sub_nonneg.2 (one_le_P hx _))
  · have hs := hsub t (mem_range.1 ht)
    have hP : P x (D t) * P x (Rs' t) = P x (Rs t) := by
      simp only [P, D]
      rw [prod_sdiff hs]
    have := one_le_P hx (D t)
    nlinarith

/-- Section 6, the inductive step of the balance: shrink the first `m` rectangles, then append
feasible ones. -/
lemma B_nest_le (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs Rs' : ℕ → Finset (Cut n)} {m m' : ℕ}
    (h : Feasible e Rs m) (hsub : ∀ t < m, Rs' t ⊆ Rs t) (hm : m ≤ m') (h' : Feasible e Rs' m') :
    B x e Rs' m' ≤ B x e Rs m :=
  (B_le_of_le hx hm h').trans (B_shrink hx h hsub)

/-- Adding the last rectangle to the exponent: `B_{W·P(R_m)}(R_0..R_{m-1}) / P(R_m) = B_W(...)`. -/
lemma B_add_ind_div (hx : ∀ c, 1 ≤ x c) {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible e Rs m) :
    B x (fun c ↦ e c + ind (Rs m) c) Rs m / P x (Rs m) = B x e Rs m := by
  rw [div_eq_iff (P_pos hx _).ne', B, B, ← mon_ind, mul_right_comm, ← mon_add]
  congr 2
  funext c
  have := h c
  omega

lemma Feasible.add_ind {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ} (h : Feasible e Rs m) :
    Feasible (fun c ↦ e c + ind (Rs m) c) Rs (m + 1) := fun c ↦ by
  rw [cnt_succ]; have := h c; dsimp only; omega

lemma Feasible.of_add_ind {e : Cut n → ℕ} {Rs : ℕ → Finset (Cut n)} {m : ℕ}
    (h : Feasible (fun c ↦ e c + ind (Rs m) c) Rs (m + 1)) : Feasible e Rs m := fun c ↦ by
  have := h c; rw [cnt_succ] at this; dsimp only at this; omega

end Monomials

end Stembridge2Row
