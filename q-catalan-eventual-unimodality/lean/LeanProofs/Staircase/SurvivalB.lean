/-
Staircase unimodality, Lemma `lem:survival`(b): the boundary events under the product law `ℙ_s`.

Setting of Section 8: `ℙ_s = ProductLaw.weight n s` on words `U : Fin (2n) → Bool`, `λ = sn`, `0 < λ ≤ 4`,
`1 ≤ K ≤ n/2`; `E'_K = Reversal.E1 K`, `E''_K = Reversal.E2 K`. Proved:
* `P(E'_K) ∈ [λ/5, λ + 4/√K]` (`prob_E1_ge`, `prob_E1_le`): the first `K` logits lie in `(λ/2, λ)`, so
  `Survival.sv_ge` with `r = e^{-λ/2}` and `Survival.survival_upper` with `a = λ` apply;
  `1 - e^{-λ/2} ≥ λ/5` by convexity of `exp`;
* `P(E''_K) = P(E'_K)` (`prob_E2`, by `Reversal.weight_rho`), and `E'_K`, `E''_K` are independent (`prob_E12`);
* if `λ√K ≥ 1`: `λ²/25 ≤ P(E_K) ≤ 25λ²` (`prob_E_bounds`).

Bridge: a word `U` is the list `List.ofFn U`; `weight = wt (ofFn U)` (`weight_eq_wt`), sums over words split
along `a ++ b` (`sum_words_add`), which gives marginals and independence.
-/
import Mathlib
import LeanProofs.Staircase.Survival
import LeanProofs.Staircase.Reversal

namespace Staircase.SurvivalB

open Finset Staircase.Reflection Staircase.QChain Staircase.Survival

/-! ## Lists and words -/

lemma wt_append (p : ℕ → ℝ) : ∀ (a b : List Bool) (i : ℕ), wt p i (a ++ b) = wt p i a * wt p (i + a.length) b := by
  intro a
  induction a with
  | nil => intro b i; simp [wt]
  | cons x a ih => intro b i; simp only [List.cons_append, wt, ih, List.length_cons]; ring_nf

lemma sum_words_add (K R : ℕ) (F : List Bool → ℝ) :
    ∑ l ∈ words (K + R), F l = ∑ a ∈ words K, ∑ b ∈ words R, F (a ++ b) := by
  induction K generalizing F with
  | zero => simp [words]
  | succ K ih =>
    rw [show K + 1 + R = (K + R) + 1 by omega, sum_words_succ, sum_add_distrib, ih, ih, sum_words_succ,
      ← sum_add_distrib]
    rfl

lemma wt_congr (p p' : ℕ → ℝ) : ∀ (l : List Bool) (i : ℕ), (∀ k, i ≤ k → k < i + l.length → p k = p' k) →
    wt p i l = wt p' i l := by
  intro l
  induction l with
  | nil => intro i _; rfl
  | cons b l ih =>
    intro i h
    simp only [wt, List.length_cons] at h ⊢
    rw [h i le_rfl (by omega), ih (i + 1) (fun k h1 h2 => h k (by omega) (by omega))]

/-- The product weight of a word is `wt` of its list. -/
lemma prod_eq_wt (p : ℕ → ℝ) : ∀ (m : ℕ) (U : Fin m → Bool) (i : ℕ),
    ∏ k : Fin m, (if U k then p (i + k) else 1 - p (i + k)) = wt p i (List.ofFn U) := by
  intro m
  induction m with
  | zero => intro U i; simp [wt]
  | succ m ih =>
    intro U i
    rw [Fin.prod_univ_succ, List.ofFn_succ, wt, ← ih (fun k => U k.succ) (i + 1)]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [show i + (k + 1) = i + 1 + k by ring]

lemma weight_eq_wt (n : ℕ) (s : ℝ) (U : Fin (2 * n) → Bool) :
    ProductLaw.weight n s U = wt (Saddle.q n s) 0 (List.ofFn U) := by
  rw [← prod_eq_wt]
  unfold ProductLaw.weight
  refine prod_congr rfl fun k _ => ?_
  rw [zero_add, Saddle.q_fin]

/-- Sums over functions `Fin m → Bool` are sums over words of length `m`. -/
lemma sum_fun_eq (m : ℕ) (F : List Bool → ℝ) :
    ∑ U : Fin m → Bool, F (List.ofFn U) = ∑ l ∈ words m, F l := by
  refine Finset.sum_nbij' (fun U => List.ofFn U) (fun l => fun k => l.getD k false) ?_ ?_ ?_ ?_ ?_
  · intro U _; rw [mem_words]; simp
  · intro l _; exact mem_univ _
  · intro U _; funext k; simp [List.getD_eq_getElem?_getD]
  · intro l hl
    have hlen := (mem_words _ _).1 hl
    apply List.ext_getElem (by simp [hlen])
    intro k h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · intro U _; rfl

/-! ## The boundary events as list events -/

lemma nnB_iff (a : ℤ) (l : List Bool) :
    nnB a l = true ↔ ∀ i ≤ l.length, 0 ≤ endpt a (l.take i) := by
  induction l generalizing a with
  | nil => simp [nnB, endpt]
  | cons b l ih =>
    simp only [nnB, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · simpa [endpt] using h0
      · simp only [List.take_succ_cons, endpt]; exact h i (by omega)
    · intro h
      refine ⟨by simpa [endpt] using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      simpa [List.take_succ_cons, endpt] using this

/-- The walk of `U` after `i ≤ m` steps is the endpoint of the first `i` letters. -/
lemma S_eq (m : ℕ) (U : Fin (2 * m) → Bool) : ∀ i ≤ 2 * m,
    Reversal.S U i = endpt 0 ((List.ofFn U).take i) := by
  intro i
  induction i with
  | zero => intro _; simp [Reversal.S, endpt]
  | succ i ih =>
    intro hi
    have h1 : Reversal.S U (i + 1) = Reversal.S U i + ProductLaw.X U ⟨i, by omega⟩ := by
      unfold Reversal.S
      rw [show univ.filter (fun k : Fin (2 * m) => (k : ℕ) < i + 1) =
          insert ⟨i, by omega⟩ (univ.filter (fun k : Fin (2 * m) => (k : ℕ) < i)) by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega]
      rw [sum_insert (by simp)]; ring
    rw [h1, ih (by omega)]
    have hlen : i < (List.ofFn U).length := by simp; omega
    rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some, endpt_append]
    rw [QJump.endpt_shift (endpt 0 _) [_]]
    congr 1
    rw [List.getElem_ofFn]
    unfold QJump.X ProductLaw.X
    cases U ⟨i, by omega⟩ <;> simp [endpt, step]

/-- `E'_K` is the event that the first `K` letters form a nonnegative walk. -/
lemma E1_iff (m K : ℕ) (hK : K ≤ 2 * m) (U : Fin (2 * m) → Bool) :
    Reversal.E1 K U ↔ nnB 0 ((List.ofFn U).take K) = true := by
  rw [nnB_iff, Reversal.E1]
  have hl : ((List.ofFn U).take K).length = K := by simp; omega
  rw [hl]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [S_eq m U k (by omega), List.take_take, min_eq_left hk]

/-! ## Probabilities -/

open Classical in
/-- `ℙ_s(A)` for an event `A` on words. -/
noncomputable def prob (n : ℕ) (s : ℝ) (A : (Fin (2 * n) → Bool) → Prop) : ℝ :=
  ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (if A U then 1 else 0)

lemma q_mem (n : ℕ) (s : ℝ) (k : ℕ) : 0 ≤ Saddle.q n s k ∧ Saddle.q n s k ≤ 1 :=
  ⟨(Saddle.q_pos n s k).le, (Saddle.q_lt_one n s k).le⟩

/-- `ℙ_s(E'_K)` is the survival probability of the list walk with the coin probabilities of `ℙ_s`. -/
lemma prob_E1_eq (n : ℕ) (s : ℝ) (K : ℕ) (hK : K ≤ 2 * n) :
    prob n s (Reversal.E1 K) = sv (Saddle.q n s) 0 0 K := by
  classical
  unfold prob
  simp_rw [weight_eq_wt, E1_iff n K hK]
  have := sum_fun_eq (2 * n) (fun l => wt (Saddle.q n s) 0 l * (if nnB 0 (l.take K) = true then 1 else 0))
  rw [this, show 2 * n = K + (2 * n - K) by omega, sum_words_add]
  unfold sv
  refine sum_congr rfl fun a ha => ?_
  have ha' := (mem_words _ _).1 ha
  simp_rw [wt_append, ha', List.take_left' ha']
  rw [← sum_mul, ← mul_sum, sum_wt]; ring

/-- `ℙ_s(E''_K) = ℙ_s(E'_K)`: `ρ` preserves `ℙ_s`. -/
theorem prob_E2 (n : ℕ) (s : ℝ) (K : ℕ) : prob n s (Reversal.E2 K) = prob n s (Reversal.E1 K) := by
  classical
  unfold prob Reversal.E2
  have hinv : Function.Involutive (Reversal.rho (n := n)) := Reversal.rho_rho
  calc ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (if Reversal.E1 K (Reversal.rho U) then 1 else 0)
      = ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s (Reversal.rho U) *
          (if Reversal.E1 K (Reversal.rho U) then 1 else 0) :=
        sum_congr rfl fun U _ => by rw [Reversal.weight_rho]
    _ = ∑ V : Fin (2 * n) → Bool, ProductLaw.weight n s V * (if Reversal.E1 K V then 1 else 0) :=
        Fintype.sum_equiv hinv.toPerm _ _ (fun U => rfl)

/-- The list of the reversed word. -/
lemma ofFn_rho (n : ℕ) (U : Fin (2 * n) → Bool) :
    List.ofFn (Reversal.rho U) = ((List.ofFn U).reverse).map (fun b => !b) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, Reversal.rho, Fin.rev]
  congr 2; simp at h1 ⊢; omega

/-- `E''_K` is an event of the last `K` letters. -/
lemma E2_iff (n K : ℕ) (hK : K ≤ 2 * n) (U : Fin (2 * n) → Bool) :
    Reversal.E2 K U ↔ nnB 0 (((List.ofFn U).drop (2 * n - K)).reverse.map (fun b => !b)) = true := by
  rw [Reversal.E2, E1_iff n K hK, ofFn_rho, ← List.map_take, List.take_reverse]
  simp

/-- Marginal of a prefix event. -/
lemma sum_prefix (p : ℕ → ℝ) (K M : ℕ) (F : List Bool → ℝ) :
    ∑ l ∈ words (K + M), wt p 0 l * F (l.take K) = ∑ a ∈ words K, wt p 0 a * F a := by
  rw [sum_words_add]
  refine sum_congr rfl fun a ha => ?_
  have ha' := (mem_words _ _).1 ha
  simp_rw [wt_append, ha', List.take_left' ha']
  rw [show ∑ b ∈ words M, wt p 0 a * wt p (0 + K) b * F a = wt p 0 a * F a * ∑ b ∈ words M, wt p (0 + K) b by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring, sum_wt]; ring

/-- Marginal of a suffix event. -/
lemma sum_suffix (p : ℕ → ℝ) (M K : ℕ) (G : List Bool → ℝ) :
    ∑ l ∈ words (M + K), wt p 0 l * G (l.drop M) = ∑ c ∈ words K, wt p M c * G c := by
  rw [sum_words_add]
  have : ∀ a ∈ words M, ∑ c ∈ words K, wt p 0 (a ++ c) * G ((a ++ c).drop M) =
      wt p 0 a * ∑ c ∈ words K, wt p M c * G c := by
    intro a ha
    have ha' := (mem_words _ _).1 ha
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [wt_append, ha', zero_add, List.drop_left' ha']; ring
  rw [sum_congr rfl this, ← sum_mul, sum_wt, one_mul]

/-- Independence of a prefix and a suffix event, `2K ≤ m`. -/
lemma sum_prefix_suffix (p : ℕ → ℝ) (K M : ℕ) (F G : List Bool → ℝ) :
    ∑ l ∈ words (K + (M + K)), wt p 0 l * (F (l.take K) * G (l.drop (K + M))) =
      (∑ a ∈ words K, wt p 0 a * F a) * ∑ c ∈ words K, wt p (K + M) c * G c := by
  rw [sum_words_add, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have ha' := (mem_words _ _).1 ha
  have : ∀ l ∈ words (M + K), wt p 0 (a ++ l) * (F ((a ++ l).take K) * G ((a ++ l).drop (K + M))) =
      wt p 0 a * F a * (wt p K l * G (l.drop M)) := by
    intro l _
    rw [wt_append, ha', zero_add, List.take_left' ha', show K + M = a.length + M by omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    ring
  rw [sum_congr rfl this, ← mul_sum]
  congr 1
  -- the suffix marginal with first index K
  rw [sum_words_add]
  have h2 : ∀ b ∈ words M, ∑ c ∈ words K, wt p K (b ++ c) * G ((b ++ c).drop M) =
      wt p K b * ∑ c ∈ words K, wt p (K + M) c * G c := by
    intro b hb
    have hb' := (mem_words _ _).1 hb
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [wt_append, hb', List.drop_left' hb']; ring
  rw [sum_congr rfl h2, ← sum_mul, sum_wt, one_mul]

/-- **Independence** of `E'_K` and `E''_K` for `2K ≤ 2n`. -/
theorem prob_E12 (n : ℕ) (s : ℝ) (K : ℕ) (hK : 2 * K ≤ 2 * n) :
    prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) =
      prob n s (Reversal.E1 K) * prob n s (Reversal.E2 K) := by
  classical
  set M := 2 * n - 2 * K
  have hm : 2 * n = K + (M + K) := by omega
  set F : List Bool → ℝ := fun a => if nnB 0 a = true then 1 else 0
  set G : List Bool → ℝ := fun c => if nnB 0 (c.reverse.map (fun b => !b)) = true then 1 else 0
  have hKM : K + M = 2 * n - K := by omega
  have i1 := fun U => E1_iff n K (by omega) U
  have i2 := fun U => E2_iff n K (by omega) U
  have hP12 : prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) =
      ∑ l ∈ words (2 * n), wt (Saddle.q n s) 0 l * (F (l.take K) * G (l.drop (K + M))) := by
    unfold prob
    rw [← sum_fun_eq (2 * n) (fun l => wt (Saddle.q n s) 0 l * (F (l.take K) * G (l.drop (K + M))))]
    refine sum_congr rfl fun U _ => ?_
    rw [weight_eq_wt, hKM]
    congr 1
    by_cases e1 : nnB 0 ((List.ofFn U).take K) = true <;>
      by_cases e2 : nnB 0 (((List.ofFn U).drop (2 * n - K)).reverse.map (fun b => !b)) = true <;>
      simp [F, G, e1, e2, i1 U, i2 U]
  have hP1 : prob n s (Reversal.E1 K) = ∑ l ∈ words (2 * n), wt (Saddle.q n s) 0 l * F (l.take K) := by
    unfold prob
    rw [← sum_fun_eq (2 * n) (fun l => wt (Saddle.q n s) 0 l * F (l.take K))]
    refine sum_congr rfl fun U _ => ?_
    rw [weight_eq_wt]
    congr 1
    by_cases e1 : nnB 0 ((List.ofFn U).take K) = true <;> simp [F, e1, i1 U]
  have hP2 : prob n s (Reversal.E2 K) = ∑ l ∈ words (2 * n), wt (Saddle.q n s) 0 l * G (l.drop (K + M)) := by
    unfold prob
    rw [← sum_fun_eq (2 * n) (fun l => wt (Saddle.q n s) 0 l * G (l.drop (K + M)))]
    refine sum_congr rfl fun U _ => ?_
    rw [weight_eq_wt, hKM]
    congr 1
    by_cases e2 : nnB 0 (((List.ofFn U).drop (2 * n - K)).reverse.map (fun b => !b)) = true <;>
      simp [G, e2, i2 U]
  rw [hP12, hP1, hP2, hm, sum_prefix_suffix, ← add_assoc, sum_suffix, add_assoc, sum_prefix]

/-! ## The bounds -/

lemma one_sub_exp_ge (x : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : x / 2 * (1 - Real.exp (-2)) ≤ 1 - Real.exp (-x) := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ)) (show 0 ≤ 1 - x / 2 by linarith)
    (show 0 ≤ x / 2 by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [show x / 2 * -2 = -x by ring] at hc
  linarith

lemma exp_neg_two_lt : Real.exp (-2) < 1 / 7 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  norm_num; exact Saddle.exp_two_gt_seven

/-- The coin probabilities of the first `K` steps: logits in `[λ/2, λ]`. -/
lemma c_bounds (n K k : ℕ) (hK : 2 * K ≤ n) (hk : k < K) :
    -((n : ℝ)) ≤ Saddle.c n k ∧ Saddle.c n k ≤ -((n : ℝ) / 2) := by
  unfold Saddle.c
  have h1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have h2 : (2 : ℝ) * K ≤ n := by exact_mod_cast hK
  constructor <;> nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `p'`: the coins of `ℙ_s` for the first `K` steps, the homogeneous coin `1/(1 + e^{-λ})` after. -/
noncomputable def p' (n : ℕ) (s : ℝ) (K : ℕ) (k : ℕ) : ℝ :=
  if k < K then Saddle.q n s k else 1 / (1 + Real.exp (-(s * n)))

lemma sv_p' (n : ℕ) (s : ℝ) (K : ℕ) : sv (Saddle.q n s) 0 0 K = sv (p' n s K) 0 0 K := by
  unfold sv
  refine sum_congr rfl fun l hl => ?_
  rw [wt_congr (Saddle.q n s) (p' n s K) l 0 (fun k _ hk => by
    rw [(mem_words _ _).1 hl] at hk; simp [p', show k < K by omega])]

lemma p'_mem (n : ℕ) (s : ℝ) (K k : ℕ) : 0 ≤ p' n s K k ∧ p' n s K k ≤ 1 := by
  unfold p'
  split_ifs
  · exact q_mem n s k
  · have := Real.exp_pos (-(s * n))
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

/-- **`ℙ_s(E'_K) ≥ λ/5`** for `0 < λ = sn ≤ 4` and `2K ≤ n`. -/
theorem prob_E1_ge (n : ℕ) (s : ℝ) (K : ℕ) (hs : 0 < s) (hlam : s * n ≤ 4) (hK : 2 * K ≤ n) :
    s * n / 5 ≤ prob n s (Reversal.E1 K) := by
  rw [prob_E1_eq n s K (by omega), sv_p']
  set r := Real.exp (-(s * n / 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hn : (0 : ℝ) ≤ n := by positivity
  have hr1 : r ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hpr : ∀ k, 1 ≤ p' n s K k * (1 + r) := by
    intro k
    unfold p'
    split_ifs with hk
    · obtain ⟨_, hc2⟩ := c_bounds n K k hK hk
      unfold Saddle.q
      have : Real.exp (s * Saddle.c n k) ≤ r := Real.exp_le_exp.2 (by nlinarith)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    · have : Real.exp (-(s * n)) ≤ r := Real.exp_le_exp.2 (by nlinarith)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  have h := sv_ge (p' n s K) (p'_mem n s K) r hr0 hr1 hpr K 0
  have hc := one_sub_exp_ge (s * n / 2) (by positivity) (by linarith)
  have he := exp_neg_two_lt
  nlinarith

/-- **`ℙ_s(E'_K) ≤ λ + 4/√K`** for `0 < λ = sn`, `1 ≤ K`, `2K ≤ n`. -/
theorem prob_E1_le (n : ℕ) (s : ℝ) (K : ℕ) (hs : 0 < s) (hK1 : 1 ≤ K) (hK : 2 * K ≤ n) :
    prob n s (Reversal.E1 K) ≤ s * n + 4 / Real.sqrt K := by
  rw [prob_E1_eq n s K (by omega), sv_p']
  set q := 1 / (1 + Real.exp (-(s * n)))
  have hq : 0 ≤ q ∧ q ≤ 1 := by
    have := Real.exp_pos (-(s * n)); exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hpq : ∀ k, p' n s K k ≤ q := by
    intro k
    unfold p'
    split_ifs with hk
    · obtain ⟨hc1, _⟩ := c_bounds n K k hK hk
      unfold Saddle.q
      have : Real.exp (-(s * n)) ≤ Real.exp (s * Saddle.c n k) := Real.exp_le_exp.2 (by nlinarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact le_rfl
  have h1 := sv_le_const (p' n s K) (p'_mem n s K) q hq hpq K 0 0 0
  have h2 := survival_upper (s * n) (by positivity) K hK1 0
  linarith

/-- **`λ²/25 ≤ ℙ_s(E_K) ≤ 25 λ²`** when `λ√K ≥ 1`. -/
theorem prob_E_bounds (n : ℕ) (s : ℝ) (K : ℕ) (hs : 0 < s) (hlam : s * n ≤ 4) (hK1 : 1 ≤ K) (hK : 2 * K ≤ n)
    (hlamK : 1 ≤ s * n * Real.sqrt K) :
    (s * n) ^ 2 / 25 ≤ prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) ∧
      prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) ≤ 25 * (s * n) ^ 2 := by
  rw [prob_E12 n s K (by omega), prob_E2]
  have hlo := prob_E1_ge n s K hs hlam hK
  have hhi := prob_E1_le n s K hs hK1 hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK1)
  have h4 : 4 / Real.sqrt K ≤ 4 * (s * n) := by
    rw [div_le_iff₀ hsK]; nlinarith
  have hlam0 : 0 ≤ s * n / 5 := by positivity
  constructor <;> nlinarith

end Staircase.SurvivalB
