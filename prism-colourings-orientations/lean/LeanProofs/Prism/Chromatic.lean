import LeanProofs.Prism.RunWords

/-!
# Stanley EC1 supplement 4.7(b): the chromatic polynomial of the prism (paper, Section 4.3-4.4)

* `pow_TB_eq_sum`: `(T + B)^m` is the sum of the ordered products over the words in `t, b` of length `m`.
* `sum_trace_words` (**Lemma sumruns**): `∑_w f(w) = 2^m (q-1)^m + (q-1)(q^m + (q-2)^m)` for `m ≥ 1`, by Lemma runs
  and the parity count with weights `q - 1` and `1`.
* `card_colourings_closed`: **`χ_{L_n}(q) = (q^2-3q+3)^n + (q-1)(3-q)^n + (q-1)(1-q)^n + q^2-3q+1`** for every
  positive integer `q`: the type words with a free gap (Lemma free) and those without, summed by the binomial theorem.
-/

namespace Prism

open Matrix Finset

variable (q : ℕ)

lemma pow_TB_eq_sum : ∀ m : ℕ, (Tt q + Bt q) ^ m = ∑ w : Fin m → Bool, Pw q (List.ofFn w)
  | 0 => by simp [Pw]
  | m + 1 => by
    rw [pow_succ', pow_TB_eq_sum m]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Pw_cons]
    rw [Fintype.sum_bool, ← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.add_mul]
    simp only [Xm, ite_true, Bool.false_eq_true, ite_false, add_comm (Bt q)]

lemma linW_ofFn : ∀ (k : ℕ) (w : Fin (k + 1) → Bool),
    linW q (List.ofFn w) = ∏ j : Fin k, wW q (w j.castSucc) (w j.succ)
  | 0, w => by simp [linW]
  | k + 1, w => by
    rw [List.ofFn_succ, List.ofFn_succ, Fin.prod_univ_succ]
    simp only [linW]
    have := linW_ofFn k (fun i => w i.succ)
    rw [List.ofFn_succ] at this
    rw [this]
    simp only [Fin.succ_castSucc]
    rfl

lemma cycW_ofFn {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) :
    cycW q (List.ofFn w) = ∏ j : Fin m, wW q (w j) (w (nxt hm j)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold cycW
  rw [linW_ofFn, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [nxt_of_lt hm t.castSucc (by simp)]; rfl
  · rw [nxt_last hm (Fin.last k) (by simp)]
    have h1 : (List.ofFn w).getLastD false = w (Fin.last k) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLastD_eq_getLast?, List.getLast?_append]; simp
    have h2 : (List.ofFn w).headD false = w 0 := by rw [List.ofFn_succ]; rfl
    rw [h1, h2]; rfl

/-- **Lemma sumruns.** -/
theorem sum_trace_words (hq : 1 ≤ q) {m : ℕ} (hm : 0 < m) :
    trace ((Tt q + Bt q) ^ m) =
      2 ^ m * ((q : ℤ) - 1) ^ m + ((q : ℤ) - 1) * ((q : ℤ) ^ m + ((q : ℤ) - 2) ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_TB_eq_sum, trace_sum]
  rw [Finset.sum_congr rfl fun w _ => trace_Pw q k (List.ofFn w) (by simp)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [cycW_ofFn q hm]
  -- the parity count with weights `q - 1` (a repeated letter) and `1` (a change)
  have hpar := sum_rungWeights hm (q - 1) 1
  have hcast : ∀ w : Fin (k + 1) → Bool, (∏ j, wW q (w j) (w (nxt hm j))) =
      ((∏ i, (if w i = w (nxt hm i) then q - 1 else 1 : ℕ) : ℕ) : ℤ) := by
    intro w; push_cast; refine Finset.prod_congr rfl fun i _ => ?_
    unfold wW; split_ifs <;> simp [cast_pred hq]
  simp only [hcast]
  rw [← Nat.cast_sum, hpar]
  push_cast [Nat.cast_sub hq]
  ring

/-- The type words with no free gap. -/
theorem trace_Kt_pow (hq : 1 ≤ q) (n : ℕ) :
    trace (Kt (q := q) ^ n) = (3 - 2 * (q : ℤ)) ^ n + ((q : ℤ) - 1) * (1 - q) ^ n + ((q : ℤ) - 1) * (3 - q) ^ n +
      ((q : ℤ) ^ 2 - 3 * q + 1) := by
  have hK : Kt (q := q) = (-1 : ℤ) • (Tt q + Bt q) + 1 := by rw [Kt]; module
  rw [hK, (Commute.one_right _).add_pow, trace_sum]
  simp only [one_pow, Matrix.mul_one, smul_pow]
  rw [Finset.sum_congr rfl fun m _ => show trace (((-1 : ℤ) ^ m • (Tt q + Bt q) ^ m) *
      ((n.choose m : ℕ) : Matrix (Column q) (Column q) ℤ)) = ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * trace ((Tt q + Bt q) ^ m)) by
    rw [← Nat.smul_one_eq_cast, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, nsmul_eq_mul,
      smul_eq_mul]]
  -- the `m`-th term, `m ≥ 1` from Lemma sumruns, `m = 0` the constant column sequences
  set g : ℕ → ℤ := fun m => 2 ^ m * ((q : ℤ) - 1) ^ m + ((q : ℤ) - 1) * ((q : ℤ) ^ m + ((q : ℤ) - 2) ^ m)
  have htr : ∀ m, trace ((Tt q + Bt q) ^ m) = g m + if m = 0 then (q : ℤ) ^ 2 - 3 * q + 1 else 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, trace_one, card_column, g, ite_true]
      push_cast [Nat.cast_sub hq]; ring
    · rw [sum_trace_words q hq hm, if_neg (by omega)]; simp [g]
  simp only [htr, mul_add, Finset.sum_add_distrib]
  have hcorr : ∑ m ∈ range (n + 1), ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * if m = 0 then (q : ℤ) ^ 2 - 3 * q + 1 else 0) =
      (q : ℤ) ^ 2 - 3 * q + 1 := by
    rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp)]; simp
  rw [hcorr]
  have b1 : ∑ m ∈ range (n + 1), ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * (2 ^ m * ((q : ℤ) - 1) ^ m)) =
      (3 - 2 * (q : ℤ)) ^ n := by
    rw [show (3 - 2 * (q : ℤ)) = (-2 * ((q : ℤ) - 1)) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, neg_pow (2 : ℤ) m]; ring
  have b2 : ∑ m ∈ range (n + 1), ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * (q : ℤ) ^ m) = (1 - q) ^ n := by
    rw [show (1 - (q : ℤ)) = -(q : ℤ) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, neg_pow (q : ℤ) m]; ring
  have b3 : ∑ m ∈ range (n + 1), ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * ((q : ℤ) - 2) ^ m) = (3 - q) ^ n := by
    rw [show (3 - (q : ℤ)) = -((q : ℤ) - 2) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, neg_pow ((q : ℤ) - 2) m]; ring
  have hsplit : ∀ m, ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * g m) =
      ((n.choose m : ℕ) : ℤ) * ((-1) ^ m * (2 ^ m * ((q : ℤ) - 1) ^ m)) +
      ((q : ℤ) - 1) * (((n.choose m : ℕ) : ℤ) * ((-1) ^ m * (q : ℤ) ^ m)) +
      ((q : ℤ) - 1) * (((n.choose m : ℕ) : ℤ) * ((-1) ^ m * ((q : ℤ) - 2) ^ m)) := fun m => by simp only [g]; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, b1, b2, b3]

/-- **The chromatic polynomial of the prism** `C_n × K_2`, at every positive integer `q`. -/
theorem card_colourings_closed {n : ℕ} (hn : 0 < n) (hq : 1 ≤ q) :
    ((colourings hn q).card : ℤ) = ((q : ℤ) ^ 2 - 3 * q + 3) ^ n + ((q : ℤ) - 1) * (3 - q) ^ n +
      ((q : ℤ) - 1) * (1 - q) ^ n + (q : ℤ) ^ 2 - 3 * q + 1 := by
  rw [card_colourings, trace_free, trace_Kt_pow q hq]
  ring

end Prism
