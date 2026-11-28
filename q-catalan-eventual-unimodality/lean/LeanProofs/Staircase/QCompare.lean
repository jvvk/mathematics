import Mathlib
import LeanProofs.Staircase.QChain

/-!
# Lemma `lem:Q`(a): `ℙ(E) ≤ 8 ℚ(E)` for events on the first half (CF3c)

`DL n` is the set of Dyck words of length `2n` (lists of steps). For a property `E` of words of length `n`,
  `#{l ∈ DL n : E (l.take n)} ≤ 8 · #(DL n) · ∑_{u} [E u] ℚ_0(u)`.
Proof as in the paper: a Dyck word with first half `u` (nonnegative, ending at `v`) has
`F_n(v) - F_n(v + 2)` completions (reflection at `-1`), which is at most
`2 (v + 1)/(n + 2) · 2^n √(2/n)`; and `#(DL n) = binom(2n, n)/(n + 1) ≥ 4^n / (2√(2n) (n + 1))`.
-/

open Finset Staircase.Reflection Staircase.QChain

namespace Staircase.QCompare

/-- Dyck words of semilength `n`. -/
def DL (n : ℕ) : Finset (List Bool) :=
  (words (2 * n)).filter (fun l => nnB 0 l = true ∧ endpt 0 l = 0)

lemma card_DL (n : ℕ) : ((DL n).card : ℝ) = ((2 * n).choose n : ℝ) / (n + 1) := by
  have h1 : (DL n).card = cnt 0 (2 * n) (2 * n) 0 0 := by
    unfold DL cnt
    congr 1
    refine filter_congr fun l hl => ?_
    rw [confB_eq_nnB _ l 0 (by rw [(mem_words _ _).1 hl]; push_cast; omega)]
  have h2 := dyck_count n (2 * n) (by push_cast; omega)
  have h0 : c n 0 = ((2 * n).choose n : ℤ) := by simpa using c_nat n 0
  have h3 : c n 1 = ((2 * n).choose (n + 1) : ℤ) := by simpa using c_nat n 1
  rw [h0, h3] at h2
  have h4 : ((2 * n).choose (n + 1) : ℝ) * (n + 1) = ((2 * n).choose n : ℝ) * n := by
    have := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  rw [h1]
  have h5 : ((cnt 0 (2 * n) (2 * n) 0 0 : ℕ) : ℝ) = ((2 * n).choose n : ℝ) - (2 * n).choose (n + 1) := by
    have : ((cnt 0 (2 * n) (2 * n) 0 0 : ℕ) : ℤ) = ((2 * n).choose n : ℤ) - (2 * n).choose (n + 1) := by
      simpa using h2
    exact_mod_cast this
  rw [h5, eq_div_iff (by positivity)]
  linarith

/-- Nonnegative completions from height `v ≥ 0` back to `0` in `n` steps. -/
lemma suffix_count (n : ℕ) (v : ℤ) (hv : 0 ≤ v) :
    (((words n).filter (fun t => nnB v t = true ∧ endpt v t = 0)).card : ℤ) = F n v - F n (v + 2) := by
  have h1 : ((words n).filter (fun t => nnB v t = true ∧ endpt v t = 0)).card = cnt 0 (v + n) n v 0 := by
    unfold cnt
    congr 1
    refine filter_congr fun l hl => ?_
    rw [confB_eq_nnB _ l v (by rw [(mem_words _ _).1 hl])]
  rw [h1, TwoBarrier.cnt_flip]
  have h := BridgeReflection.below_barrier (-(v + n)) 1 0 (by omega) (by omega) n (-v) (by omega) (by omega)
  rw [show (1 : ℤ) - 1 = 0 by ring] at h
  simp only [neg_zero] at h ⊢
  rw [h, show (0 : ℤ) - -v = v by ring, show 2 * 1 - 0 - -v = v + 2 by ring]

/-- The completion count is at most `2 (v + 1)/(n + 2) · 2^n √(2/n)`. -/
lemma suffix_bound (n : ℕ) (hn : 1 ≤ n) (v : ℤ) (hv : 0 ≤ v) :
    (F n v : ℝ) - F n (v + 2) ≤ 2 * (v + 1) / (n + 2) * (2 ^ n * Real.sqrt (2 / n)) := by
  have hFv : (F n v : ℝ) ≤ 2 ^ n * Real.sqrt (2 / n) := by
    rw [TwoBarrier.F_eq_p]; exact mul_le_mul_of_nonneg_left (BinomBounds.p_le_sqrt hn v) (by positivity)
  have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
  by_cases hA : BinomBounds.Attainable n v
  · obtain ⟨k, hk, rfl⟩ := BinomBounds.exists_of_attainable hA
    have h2k : (n : ℤ) ≤ 2 * k := by linarith
    have e1 : F n (2 * (k : ℤ) - n) = n.choose k := by
      rw [F_eq, if_pos ⟨k, by ring⟩]; unfold ch
      rw [if_pos (by omega)]; congr 1; omega
    have e2 : F n (2 * (k : ℤ) - n + 2) = n.choose (k + 1) := by
      rw [F_eq, if_pos ⟨k + 1, by push_cast; ring⟩]; unfold ch
      rw [if_pos (by omega)]; congr 1; omega
    have hrel : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      have hc : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hk]
      rw [← hc]; exact_mod_cast this
    rw [e1] at hFv
    rw [e1, e2]
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hdiff : (n.choose k : ℝ) - n.choose (k + 1) = (n.choose k : ℝ) * (2 * k + 1 - n) / (k + 1) := by
      field_simp; linarith
    rw [hdiff]
    push_cast
    have hkn : (n : ℝ) ≤ 2 * k := by exact_mod_cast h2k
    have hC : (0 : ℝ) ≤ n.choose k := by positivity
    -- `(2k + 1 - n)/(k + 1) ≤ 2 (2k - n + 1)/(n + 2)` because `2(k + 1) ≥ n + 2`
    have hfac : (2 * (k : ℝ) + 1 - n) / (k + 1) ≤ 2 * (2 * k - n + 1) / (n + 2) := by
      rw [div_le_div_iff₀ hk1 (by positivity)]
      nlinarith
    calc (n.choose k : ℝ) * (2 * k + 1 - n) / (k + 1)
        = (n.choose k : ℝ) * ((2 * k + 1 - n) / (k + 1)) := by ring
      _ ≤ (2 ^ n * Real.sqrt (2 / n)) * (2 * (2 * k - n + 1) / (n + 2)) :=
          mul_le_mul hFv hfac (div_nonneg (by linarith) hk1.le) (by positivity)
      _ = 2 * (2 * k - n + 1) / (n + 2) * (2 ^ n * Real.sqrt (2 / n)) := by ring
  · have h0 : (F n v : ℝ) = 0 := by
      rw [TwoBarrier.F_eq_p]; simp [BinomBounds.p, hA]
    rw [h0]
    have : (0 : ℝ) ≤ F n (v + 2) := by positivity
    have : 0 ≤ 2 * ((v : ℝ) + 1) / (n + 2) * (2 ^ n * Real.sqrt (2 / n)) := by positivity
    linarith

/-- Dyck words with a given first half `u`. -/
lemma card_fiber (n : ℕ) (u : List Bool) (hu : u ∈ words n) :
    ((DL n).filter (fun l => l.take n = u)).card =
      if nnB 0 u = true then
        ((words n).filter (fun t => nnB (endpt 0 u) t = true ∧ endpt (endpt 0 u) t = 0)).card
      else 0 := by
  have hlen := (mem_words _ _).1 hu
  split_ifs with hnn
  · symm
    refine card_nbij' (fun t => u ++ t) (fun l => l.drop n) (fun t ht => ?_) (fun l hl => ?_)
      (fun t ht => ?_) (fun l hl => ?_)
    · simp only [mem_coe, mem_filter, mem_words] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      simp only [DL, mem_coe, mem_filter, mem_words]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.length_append, hlen, h1]; ring
      · rw [nnB_append, hnn, h2]; rfl
      · rw [endpt_append, h3]
      · exact List.take_left' hlen
    · simp only [DL, mem_coe, mem_filter, mem_words] at hl
      obtain ⟨⟨hl1, hl2, hl3⟩, hl4⟩ := hl
      have hsplit : l = u ++ l.drop n := by rw [← hl4, List.take_append_drop]
      rw [hsplit, nnB_append, Bool.and_eq_true] at hl2
      rw [hsplit, endpt_append] at hl3
      simp only [mem_coe, mem_filter, mem_words, List.length_drop, hl1]
      exact ⟨by omega, hl2.2, hl3⟩
    · simp [List.drop_left' hlen]
    · simp only [DL, mem_coe, mem_filter] at hl
      rw [← hl.2]; exact List.take_append_drop n l
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro l hl hlu
    simp only [DL, mem_filter] at hl
    have hsplit : l = u ++ l.drop n := by rw [← hlu, List.take_append_drop]
    have := hl.2.1
    rw [hsplit, nnB_append, Bool.and_eq_true] at this
    exact hnn this.1

/-- **Lemma `lem:Q`(a).** -/
theorem Q_compare (n : ℕ) (hn : 1 ≤ n) (E : List Bool → Prop) [DecidablePred E] :
    (((DL n).filter (fun l => E (l.take n))).card : ℝ) ≤
      8 * (DL n).card * ∑ u ∈ words n, (if E u then qw 0 u else 0) := by
  -- sort by first half
  have hsort : ((DL n).filter (fun l => E (l.take n))).card =
      ∑ u ∈ words n, if E u then ((DL n).filter (fun l => l.take n = u)).card else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun l => l.take n) (t := words n)]
    · refine sum_congr rfl fun u _ => ?_
      rw [filter_filter]
      split_ifs with hE
      · congr 1; refine filter_congr fun l _ => ⟨fun h => h.2, fun h => ⟨h ▸ hE, h⟩⟩
      · rw [card_eq_zero, filter_eq_empty_iff]; rintro l _ ⟨h1, h2⟩; exact hE (h2 ▸ h1)
    · intro l hl
      simp only [DL, mem_coe, mem_filter, mem_words] at hl ⊢
      rw [List.length_take]; omega
  rw [hsort, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hlen := (mem_words _ _).1 hu
  by_cases hE : E u
  · simp only [hE, if_true]
    rw [card_fiber n u hu]
    unfold qw
    split_ifs with hnn
    · set v := endpt 0 u
      have hv : 0 ≤ v := nnB_end hnn
      have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
      have hc : (((words n).filter (fun t => nnB v t = true ∧ endpt v t = 0)).card : ℝ) =
          (F n v : ℝ) - F n (v + 2) := by exact_mod_cast suffix_count n v hv
      rw [hc, card_DL, hlen]
      refine (suffix_bound n hn v hv).trans ?_
      -- compare with `8 binom(2n,n)/(n+1) · (v+1)/2^n`
      have hm := BinomBounds.mode_ge (m := 2 * n) (by omega)
      rw [show 2 * n / 2 = n by omega] at hm
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : Real.sqrt (2 / n) * Real.sqrt (2 * n) = 2 := by
        rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) / n * (2 * n) = 4 by field_simp; ring]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hr : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
      have h4 : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
      push_cast at hm
      rw [h4] at hm
      set C := ((2 * n).choose n : ℝ)
      set P := (2 : ℝ) ^ n
      have hP : 0 < P := by positivity
      have hC : P * P / (2 * Real.sqrt (2 * n)) ≤ C := by
        rw [div_le_iff₀ (by positivity)] at hm ⊢
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hm
        nlinarith
      simp only [Int.cast_zero, zero_add, one_mul]
      -- goal: 2(v+1)/(n+2) · (P √(2/n)) ≤ 8 (C/(n+1)) ((v+1)/P)
      have key : 2 * ((v : ℝ) + 1) / (n + 2) * (P * Real.sqrt (2 / n)) ≤
          8 * (P * P / (2 * Real.sqrt (2 * n)) / (n + 1)) * (((v : ℝ) + 1) / P) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        field_simp
        have hsq : Real.sqrt (2 / n) * Real.sqrt (2 * n) * (n + 1) ≤ 2 * (n + 2) := by rw [hs]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (v + 1) * P * P)]
      refine key.trans ?_
      gcongr
    · simp
  · simp [hE]

end Staircase.QCompare
