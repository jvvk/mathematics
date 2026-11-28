import Mathlib
import LeanProofs.Staircase.SmallFreq

/-!
# Large frequencies (CF9): pairs of steps

With `L = 1` the blocks are the pairs of steps. A pair is *mixed* if its two steps differ; a mixed pair that starts
at height `≥ 1` is swappable with `|w| = 1`, so its factor is `|cos (θ/2)|`. As in the paper, two counting moment
bounds do the work:
* weighting each mixed pair by `s`, the words of length `2m' + N'` sum to `(2 + 2s)^{m'} 2^{N'}`;
* weighting each pair that starts at height `0` by `2`, the nonnegative words sum to at most `4^{m'} 2^{N'}`
  (from height `0` only the two pairs starting with an up step are allowed).
-/

open Finset Complex Staircase.Reflection Staircase.QChain Staircase.ListSwap Staircase.BlockProd

namespace Staircase.LargeFreq

/-- A pair is mixed if its steps differ. -/
def Mixed (c : List Bool) : Prop := c.take 1 ≠ c.drop 1

lemma words_two : words 2 = {[true, true], [true, false], [false, true], [false, false]} := by
  decide

open Classical in
lemma sum_pair_mixed (s : ℝ) : ∑ c ∈ words 2, (if Mixed c then s else 1) = 2 + 2 * s := by
  rw [words_two]
  simp [Mixed]
  ring

open Classical in
/-- **Mixed pairs.** `∑ s^{#mixed} = (2 + 2s)^{m'} 2^{N'}`. -/
theorem mixed_mgf (s : ℝ) (N' : ℕ) : ∀ m : ℕ,
    ∑ l ∈ words (2 * 1 * m + N'), ∏ b ∈ range m, (if Mixed (blk 1 b l) then s else 1) =
      (2 + 2 * s) ^ m * 2 ^ N' := by
  intro m
  induction m with
  | zero =>
    simp only [range_zero, prod_empty, mul_zero, zero_add, sum_const, QJump.card_words, nsmul_eq_mul,
      mul_one, pow_zero, one_mul]
    push_cast; ring
  | succ m ih =>
    rw [show 2 * 1 * (m + 1) + N' = 2 + (2 * 1 * m + N') by ring, sum_words_append]
    have : ∀ c ∈ words 2, ∑ l' ∈ words (2 * 1 * m + N'),
        ∏ b ∈ range (m + 1), (if Mixed (blk 1 b (c ++ l')) then s else 1) =
        (if Mixed c then s else 1) * ((2 + 2 * s) ^ m * 2 ^ N') := by
      intro c hc
      have hlen : c.length = 2 * 1 := by rw [(mem_words _ _).1 hc]
      rw [← ih, mul_sum]
      refine sum_congr rfl fun l' _ => ?_
      rw [prod_range_succ', blk_zero 1 c l' hlen]
      simp_rw [blk_succ 1 _ c l' hlen]
      ring
    rw [sum_congr rfl this, ← sum_mul, sum_pair_mixed, pow_succ]
    ring

open Classical in
/-- **Pairs starting at height 0.** -/
theorem zero_mgf (N' : ℕ) : ∀ m : ℕ, ∀ h : ℤ, 0 ≤ h →
    ∑ l ∈ words (2 * 1 * m + N'), (if nnB h l = true then
        ∏ b ∈ range m, (if htH h 1 b l = 0 then (2 : ℝ) else 1) else 0) ≤ 4 ^ m * 2 ^ N' := by
  intro m
  induction m with
  | zero =>
    intro h _
    simp only [range_zero, prod_empty, mul_zero, zero_add, pow_zero, one_mul]
    calc ∑ l ∈ words N', (if nnB h l = true then (1 : ℝ) else 0) ≤ ∑ l ∈ words N', (1 : ℝ) :=
          sum_le_sum fun l _ => by split_ifs <;> norm_num
      _ = 2 ^ N' := by rw [sum_const, QJump.card_words, nsmul_eq_mul, mul_one]; push_cast; ring
  | succ m ih =>
    intro h h0
    rw [show 2 * 1 * (m + 1) + N' = 2 + (2 * 1 * m + N') by ring, sum_words_append]
    have step : ∀ c ∈ words 2, ∑ l' ∈ words (2 * 1 * m + N'), (if nnB h (c ++ l') = true then
        ∏ b ∈ range (m + 1), (if htH h 1 b (c ++ l') = 0 then (2 : ℝ) else 1) else 0) ≤
        (if nnB h c = true then (if h = 0 then (2 : ℝ) else 1) else 0) * (4 ^ m * 2 ^ N') := by
      intro c hc
      have hlen : c.length = 2 * 1 := by rw [(mem_words _ _).1 hc]
      by_cases hn : nnB h c = true
      · rw [if_pos hn]
        have he := nnB_end hn
        have heq : ∑ l' ∈ words (2 * 1 * m + N'), (if nnB h (c ++ l') = true then
            ∏ b ∈ range (m + 1), (if htH h 1 b (c ++ l') = 0 then (2 : ℝ) else 1) else 0) =
            (if h = 0 then (2 : ℝ) else 1) * ∑ l' ∈ words (2 * 1 * m + N'), (if nnB (endpt h c) l' = true then
              ∏ b ∈ range m, (if htH (endpt h c) 1 b l' = 0 then (2 : ℝ) else 1) else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun l' _ => ?_
          rw [nnB_append, hn, Bool.true_and]
          by_cases hq : nnB (endpt h c) l' = true
          · rw [if_pos hq, if_pos hq, prod_range_succ', htH_zero]
            simp_rw [htH_succ h 1 _ c l' hlen]
            ring
          · rw [if_neg hq, if_neg hq, mul_zero]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih _ he) (by split_ifs <;> norm_num)
      · rw [if_neg hn, zero_mul]
        exact le_of_eq (sum_eq_zero fun l' _ => by rw [nnB_append]; simp [hn])
    refine (sum_le_sum step).trans ?_
    rw [← sum_mul, pow_succ]
    have h4 : ∑ c ∈ words 2, (if nnB h c = true then (if h = 0 then (2 : ℝ) else 1) else 0) ≤ 4 := by
      rw [words_two]
      by_cases hz : h = 0
      · subst hz; simp [nnB, Reflection.step]; norm_num
      · have h1 : 1 ≤ h := by omega
        simp only [hz, if_false]
        have : ∀ c : List Bool, (if nnB h c = true then (1 : ℝ) else 0) ≤ 1 := fun c => by split_ifs <;> norm_num
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
        linarith [this [true, true], this [true, false], this [false, true], this [false, false]]
    have hpos : (0 : ℝ) ≤ 4 ^ m * 2 ^ N' := by positivity
    nlinarith

/-! ## The factor of a pair -/

lemma pair_cases (c : List Bool) (hc : c.length = 2) :
    c = [true, true] ∨ c = [true, false] ∨ c = [false, true] ∨ c = [false, false] := by
  have : c ∈ words 2 := (mem_words _ _).2 hc
  rw [words_two] at this
  simpa using this

open Classical in
/-- A mixed pair from height `≥ 1` has factor `|cos (θ/2)|`; every pair has factor `≤ 1`. -/
lemma pair_factor (θ : ℝ) (h : ℤ) (c : List Bool) (hc : c.length = 2) :
    |Real.cos (θ * wB 1 h c / 2)| ≤ (if Mixed c ∧ h ≠ 0 ∧ 0 ≤ h then |Real.cos (θ / 2)| else 1) := by
  split_ifs with hm
  · obtain ⟨hmix, hne, h0⟩ := hm
    have h1 : 1 ≤ h := by omega
    rcases pair_cases c hc with rfl | rfl | rfl | rfl
    · simp [Mixed] at hmix
    · have : wB 1 h [true, false] = -1 := by
        unfold wB Useful.swapL
        rw [if_pos (by simp [nnB, Reflection.step]; omega)]
        simp [ups]
      rw [this]; push_cast
      rw [show θ * -1 / 2 = -(θ / 2) by ring, Real.cos_neg]
    · have : wB 1 h [false, true] = 1 := by
        unfold wB Useful.swapL
        rw [if_pos (by simp [nnB, Reflection.step]; omega)]
        simp [ups]
      rw [this]; push_cast; rw [mul_one]
    · simp [Mixed] at hmix
  · exact Real.abs_cos_le_one _

open Classical in
noncomputable def nGood (m : ℕ) (l : List Bool) : ℕ :=
  ((range m).filter (fun b => Mixed (blk 1 b l) ∧ htH 0 1 b l ≠ 0 ∧ 0 ≤ htH 0 1 b l)).card
open Classical in
noncomputable def nMixed (m : ℕ) (l : List Bool) : ℕ := ((range m).filter (fun b => Mixed (blk 1 b l))).card
open Classical in
noncomputable def nZero (m : ℕ) (l : List Bool) : ℕ := ((range m).filter (fun b => htH 0 1 b l = 0)).card

lemma mixed_le (m : ℕ) (l : List Bool) (hnn : nnB 0 l = true) : nMixed m l ≤ nGood m l + nZero m l := by
  classical
  unfold nMixed nGood nZero
  have h0 : ∀ b, 0 ≤ htH 0 1 b l := fun b => by
    unfold htH
    by_cases hb : 2 * 1 * b ≤ l.length
    · exact (Useful.nnB_iff 0 l).1 hnn (2 * 1 * b) hb
    · rw [List.take_of_length_le (by omega)]; exact nnB_end hnn
  calc ((range m).filter (fun b => Mixed (blk 1 b l))).card
      ≤ ((range m).filter (fun b => Mixed (blk 1 b l) ∧ htH 0 1 b l ≠ 0 ∧ 0 ≤ htH 0 1 b l) ∪
          (range m).filter (fun b => htH 0 1 b l = 0)).card := by
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_union] at hb ⊢
        by_cases hz : htH 0 1 b l = 0
        · right; exact ⟨hb.1, hz⟩
        · left; exact ⟨hb.1, hb.2, hz, h0 b⟩
    _ ≤ _ := card_union_le _ _

/-! ## Counting the bad words -/

open Classical in
lemma few_mixed (n : ℕ) (hn : 8 ≤ n) :
    (((words (2 * n)).filter (fun l => (nMixed (n / 2) l : ℝ) < n / 8)).card : ℝ) ≤ 4 ^ n * Real.exp (-(n / 64)) := by
  set m := n / 2
  set N' := 2 * n - 2 * 1 * m
  have hw : words (2 * n) = words (2 * 1 * m + N') := by congr 1; omega
  have hmgf := mixed_mgf (1 / 2) N' m
  rw [← hw] at hmgf
  have hprod : ∀ l, ∏ b ∈ range m, (if Mixed (blk 1 b l) then (1 / 2 : ℝ) else 1) = (1 / 2) ^ nMixed m l := by
    intro l; rw [prod_ite, prod_const_one, mul_one, prod_const]; rfl
  simp_rw [hprod] at hmgf
  -- Markov
  have hmk : (((words (2 * n)).filter (fun l => (nMixed m l : ℝ) < n / 8)).card : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) / 8) ≤
      ∑ l ∈ words (2 * n), (1 / 2 : ℝ) ^ nMixed m l := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
    refine sum_le_sum fun l _ => ?_
    split_ifs with h
    · rw [Nat.cast_one, one_mul, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h.le
    · positivity
  rw [hmgf] at hmk
  -- numerics: `3^m 2^{N'} 2^{n/8} ≤ 4^n e^{-n/64}`
  have hm38 : (3 : ℝ) * n / 8 ≤ m := by
    have : n ≤ 2 * m + 1 := by omega
    have : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast this
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (2 + 2 * (1 / 2 : ℝ)) ^ m * 2 ^ N' = 4 ^ n * (3 / 4 : ℝ) ^ m := by
    have : (4 : ℝ) ^ n = 4 ^ m * 2 ^ N' := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [this, show (2 + 2 * (1 / 2 : ℝ)) = 4 * (3 / 4) by norm_num, mul_pow]; ring
  rw [h2] at hmk
  have h34 : (3 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ ((3 : ℝ) * n / 8) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm38
  have hkey : (3 / 4 : ℝ) ^ ((3 : ℝ) * n / 8) / (1 / 2 : ℝ) ^ ((n : ℝ) / 8) ≤ Real.exp (-(n / 64)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_sub]
    apply Real.exp_le_exp.2
    have hl : Real.log (27 / 32) ≤ 27 / 32 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have he : Real.log (27 / 32) = 3 * Real.log (3 / 4) - Real.log (1 / 2) := by
      rw [show (27 / 32 : ℝ) = (3 / 4) ^ 3 / (1 / 2) by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((n : ℝ) / 8) := by positivity
  rw [← le_div_iff₀ hpos] at hmk
  calc _ ≤ 4 ^ n * (3 / 4 : ℝ) ^ m / (1 / 2 : ℝ) ^ ((n : ℝ) / 8) := hmk
    _ ≤ 4 ^ n * ((3 / 4 : ℝ) ^ ((3 : ℝ) * n / 8) / (1 / 2 : ℝ) ^ ((n : ℝ) / 8)) := by
        rw [mul_div_assoc]; gcongr
    _ ≤ 4 ^ n * Real.exp (-(n / 64)) := by gcongr

open Classical in
lemma many_zeros (n : ℕ) :
    (((words (2 * n)).filter (fun l => nnB 0 l = true ∧ (n : ℝ) / 16 ≤ nZero (n / 2) l)).card : ℝ) ≤
      4 ^ n * Real.exp (-(n / 64)) := by
  set m := n / 2
  set N' := 2 * n - 2 * 1 * m
  have hw : words (2 * n) = words (2 * 1 * m + N') := by congr 1; omega
  have hz := zero_mgf N' m 0 le_rfl
  rw [← hw] at hz
  have h4 : (4 : ℝ) ^ m * 2 ^ N' = 4 ^ n := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  rw [h4] at hz
  have hprod : ∀ l, ∏ b ∈ range m, (if htH 0 1 b l = 0 then (2 : ℝ) else 1) = 2 ^ nZero m l := by
    intro l; rw [prod_ite, prod_const_one, mul_one, prod_const]; rfl
  simp_rw [hprod] at hz
  have hmk : (((words (2 * n)).filter (fun l => nnB 0 l = true ∧ (n : ℝ) / 16 ≤ nZero m l)).card : ℝ) *
      (2 : ℝ) ^ ((n : ℝ) / 16) ≤ ∑ l ∈ words (2 * n), (if nnB 0 l = true then (2 : ℝ) ^ nZero m l else 0) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
    refine sum_le_sum fun l _ => ?_
    split_ifs with h1 h2
    · rw [Nat.cast_one, one_mul, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.2
    · exact absurd h1.1 h2
    · positivity
    · exact le_rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 16) := by positivity
  have hb := hmk.trans hz
  rw [← le_div_iff₀ hpos] at hb
  refine hb.trans ?_
  rw [div_eq_mul_inv]
  gcongr
  rw [← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.2
  have := Real.log_two_gt_d9
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `#DL n ≥ 4^n / (2√(2n)(n+1))`. -/
lemma DL_lower (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ) ^ n / (2 * Real.sqrt (2 * n) * (n + 1)) ≤ (QCompare.DL n).card := by
  rw [QCompare.card_DL]
  have hm := Staircase.BinomBounds.mode_ge (m := 2 * n) (by omega)
  rw [show 2 * n / 2 = n by omega] at hm
  push_cast at hm
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4] at hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hm
  nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]

lemma poly_exp (n : ℕ) (hn : 8 ≤ n) :
    4 * (2 * Real.sqrt (2 * n) * (n + 1)) * Real.exp (-(n / 128)) ≤ 2 ^ 19 := by
  have hn1 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (2 * n) ≤ n / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hq : ((n : ℝ) / 128) ^ 2 / 2 ≤ Real.exp (n / 128) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (n : ℝ) / 128) (by positivity)
    nlinarith [sq_nonneg ((n : ℝ) / 128)]
  have he : Real.exp (-(n / 128)) * Real.exp (n / 128) = 1 := by rw [← Real.exp_add]; simp
  have hepos := Real.exp_pos (-(n / 128))
  have h1 : (n : ℝ) ^ 2 * Real.exp (-(n / 128)) ≤ 2 * 128 ^ 2 := by
    have : (n : ℝ) ^ 2 = 2 * 128 ^ 2 * (((n : ℝ) / 128) ^ 2 / 2) := by ring
    rw [this]
    calc 2 * 128 ^ 2 * (((n : ℝ) / 128) ^ 2 / 2) * Real.exp (-(n / 128))
        ≤ 2 * 128 ^ 2 * Real.exp (n / 128) * Real.exp (-(n / 128)) := by gcongr
      _ = 2 * 128 ^ 2 := by rw [mul_assoc, mul_comm (Real.exp _), he, mul_one]
  have h2 : 4 * (2 * Real.sqrt (2 * n) * (n + 1)) ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
  calc 4 * (2 * Real.sqrt (2 * n) * (n + 1)) * Real.exp (-(n / 128))
      ≤ 16 * (n : ℝ) ^ 2 * Real.exp (-(n / 128)) := by gcongr
    _ ≤ 16 * (2 * 128 ^ 2) := by nlinarith
    _ = 2 ^ 19 := by norm_num

open Classical in
/-- **Large frequencies.** For `n ≥ 8` and `2^{-44} ≤ θ ≤ π`. -/
theorem large_freq (n : ℕ) (hn : 8 ≤ n) (θ : ℝ) (hθ1 : (2 : ℝ) ^ (-(44 : ℤ)) ≤ θ) (hθπ : θ ≤ Real.pi) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤
      (Real.exp (-((2 : ℝ) ^ (-(96 : ℤ)) * n)) + 2 ^ 19 * Real.exp (-(n / 128))) * (QCompare.DL n).card := by
  obtain ⟨m, hmdef⟩ : ∃ k : ℕ, k = n / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ1
  -- the factor `|cos (θ/2)| ≤ e^{-2^{-92}}`
  obtain ⟨θ₁, hθ₁def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(44 : ℤ)) := ⟨_, rfl⟩
  rw [← hθ₁def] at hθ1
  have hθ₁0 : 0 < θ₁ := by rw [hθ₁def]; positivity
  have hθ₁1 : θ₁ ≤ 1 := by rw [hθ₁def]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hc0 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc1 : Real.cos (θ / 2) ≤ Real.cos (θ₁ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hθ0, hθπ]) (by linarith [hθ1])
  have hc2 : Real.cos (θ₁ / 2) ≤ 1 - θ₁ ^ 2 / 16 := by
    have h := Real.cos_bound (x := θ₁ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_le] at h
    have hx : |θ₁ / 2| ^ 4 * (5 / 96) ≤ θ₁ ^ 2 / 16 := by
      rw [abs_of_pos (by positivity)]
      have : θ₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg θ₁]
    nlinarith [h.2]
  have hc3 : |Real.cos (θ / 2)| ≤ Real.exp (-((2 : ℝ) ^ (-(92 : ℤ)))) := by
    rw [abs_of_nonneg hc0]
    have hq : θ₁ ^ 2 / 16 = (2 : ℝ) ^ (-(92 : ℤ)) := by rw [hθ₁def]; norm_num
    have hex := Real.add_one_le_exp (-(θ₁ ^ 2 / 16))
    have h' : Real.cos (θ / 2) ≤ Real.exp (-(θ₁ ^ 2 / 16)) := by linarith
    rwa [hq] at h'
  -- step 1
  have h1 := list_swap_bound n 1 m (by omega) θ
  refine h1.trans ?_
  -- step 2: pointwise
  have hpt : ∀ l ∈ QCompare.DL n, ∏ b ∈ range m, |Real.cos (θ * w 1 b l / 2)| ≤
      Real.exp (-((2 : ℝ) ^ (-(96 : ℤ)) * n)) + (if (nGood m l : ℝ) < n / 16 then 1 else 0) := by
    intro l hl
    have hlen : l.length = 2 * n := by simp only [QCompare.DL, mem_filter, mem_words] at hl; exact hl.1
    have hb : ∏ b ∈ range m, |Real.cos (θ * w 1 b l / 2)| ≤ |Real.cos (θ / 2)| ^ nGood m l := by
      have : ∏ b ∈ range m, |Real.cos (θ * w 1 b l / 2)| ≤ ∏ b ∈ range m,
          (if Mixed (blk 1 b l) ∧ htH 0 1 b l ≠ 0 ∧ 0 ≤ htH 0 1 b l then |Real.cos (θ / 2)| else 1) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b hb => by
          have := mem_range.1 hb
          exact pair_factor θ (htH 0 1 b l) (blk 1 b l) (by rw [len_blk (by omega)])
      refine this.trans (le_of_eq ?_)
      rw [prod_ite, prod_const_one, mul_one, prod_const]; rfl
    have hcpow : |Real.cos (θ / 2)| ^ nGood m l ≤ Real.exp (-((2 : ℝ) ^ (-(92 : ℤ))) * nGood m l) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hc3 _
    by_cases hs : (nGood m l : ℝ) < n / 16
    · rw [if_pos hs]
      have hle1 : |Real.cos (θ / 2)| ^ nGood m l ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have hex := (Real.exp_pos (-((2 : ℝ) ^ (-(96 : ℤ)) * n))).le
      exact hb.trans (hle1.trans (by linarith))
    · rw [if_neg hs]
      push_neg at hs
      rw [add_zero]
      refine hb.trans (hcpow.trans (Real.exp_le_exp.2 ?_))
      have e : (2 : ℝ) ^ (-(96 : ℤ)) = 2 ^ (-(92 : ℤ)) / 16 := by norm_num
      rw [e]
      have : (0 : ℝ) < 2 ^ (-(92 : ℤ)) := by positivity
      nlinarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
  -- step 3: the bad words
  have hsub : (QCompare.DL n).filter (fun l => (nGood m l : ℝ) < n / 16) ⊆
      (words (2 * n)).filter (fun l => (nMixed m l : ℝ) < n / 8) ∪
        (words (2 * n)).filter (fun l => nnB 0 l = true ∧ (n : ℝ) / 16 ≤ nZero m l) := by
    intro l hl
    simp only [QCompare.DL, mem_filter] at hl
    obtain ⟨⟨hw, hnn, -⟩, hg⟩ := hl
    have hmz := mixed_le m l hnn
    have hmz' : (nMixed m l : ℝ) ≤ nGood m l + nZero m l := by exact_mod_cast hmz
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : (nMixed m l : ℝ) < n / 8
    · left; exact ⟨hw, h⟩
    · right; push_neg at h; exact ⟨hw, hnn, by linarith⟩
  have hbad : (((QCompare.DL n).filter (fun l => (nGood m l : ℝ) < n / 16)).card : ℝ) ≤
      2 * (4 ^ n * Real.exp (-(n / 64))) := by
    have := card_le_card hsub
    have h' := card_union_le ((words (2 * n)).filter (fun l => (nMixed m l : ℝ) < n / 8))
      ((words (2 * n)).filter (fun l => nnB 0 l = true ∧ (n : ℝ) / 16 ≤ nZero m l))
    have hA := few_mixed n hn
    have hB := many_zeros n
    rw [← hmdef] at hA hB
    have : (((QCompare.DL n).filter (fun l => (nGood m l : ℝ) < n / 16)).card : ℝ) ≤
        (((words (2 * n)).filter (fun l => (nMixed m l : ℝ) < n / 8)).card : ℝ) +
          (((words (2 * n)).filter (fun l => nnB 0 l = true ∧ (n : ℝ) / 16 ≤ nZero m l)).card : ℝ) := by
      exact_mod_cast this.trans h'
    linarith
  have hDL := DL_lower n (by omega)
  have hpe := poly_exp n hn
  have hsplit : Real.exp (-(n / 64 : ℝ)) = Real.exp (-(n / 128)) * Real.exp (-(n / 128)) := by
    rw [← Real.exp_add]; ring_nf
  have hD0 : (0 : ℝ) < 2 * Real.sqrt (2 * n) * (n + 1) := by positivity
  have h4 : (4 : ℝ) ^ n ≤ 2 * Real.sqrt (2 * n) * (n + 1) * (QCompare.DL n).card := by
    rw [div_le_iff₀ hD0] at hDL; linarith
  have hfin : 2 * (4 ^ n * Real.exp (-(n / 64 : ℝ))) ≤ 2 ^ 19 * Real.exp (-(n / 128)) * (QCompare.DL n).card := by
    rw [hsplit]
    have he := (Real.exp_pos (-(n / 128 : ℝ))).le
    have hDLn : (0 : ℝ) ≤ (QCompare.DL n).card := Nat.cast_nonneg _
    calc 2 * (4 ^ n * (Real.exp (-(n / 128 : ℝ)) * Real.exp (-(n / 128))))
        ≤ 2 * ((2 * Real.sqrt (2 * n) * (n + 1) * (QCompare.DL n).card) *
            (Real.exp (-(n / 128 : ℝ)) * Real.exp (-(n / 128)))) := by gcongr
      _ = (4 * (2 * Real.sqrt (2 * n) * (n + 1)) * Real.exp (-(n / 128))) / 2 *
            Real.exp (-(n / 128)) * (QCompare.DL n).card := by ring
      _ ≤ 2 ^ 19 / 2 * Real.exp (-(n / 128)) * (QCompare.DL n).card := by gcongr
      _ ≤ 2 ^ 19 * Real.exp (-(n / 128)) * (QCompare.DL n).card := by
          gcongr; norm_num
  nlinarith

end Staircase.LargeFreq
