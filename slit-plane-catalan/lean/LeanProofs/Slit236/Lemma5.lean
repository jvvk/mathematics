import LeanProofs.Slit236.CycleLemma
import LeanProofs.Slit236.StopTime
import LeanProofs.Slit236.Basic

/-!
# Stanley's Problems 236–237: Lemma 5, `2r g_r = C(2r, r)` and `2r h_r = 4^r`

`g_r = ∑_P 1/k(P)` over Dyck paths of semilength `r` and `h_r = ∑_B 1/k(B)` over bridges, `k` the number of returns
(`zeros`). Dyck paths with `k` returns number `F(k, r-k) = k/(2r-k) C(2r-k, r)` (`card_DPk` and `cycle_lemma`), and
bridges `2^k` times as many (`card_BR`). With `(2r/(2r-k)) C(2r-k, r) = 2 C(2r-k-1, r-1)` (`return_count_step`) the
two sums are the stopping-time sums `stop_balanced` and `stop_free` (`StopTime.lean`: read the word until one letter
has occurred `r` times).

* **`lemma5_dyck`**: `∑_{P} 2r / k(P) = C(2r, r)`;
* **`lemma5_bridge`**: `∑_{B} 2r / k(B) = 4^r`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

lemma card_KC_lt {n k : ℕ} (h : n < k) : (KC n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hl, hi, -⟩ := mem_KC.1 hx
  rw [inc_pm_eq, hl] at hi
  have : (0 : ℤ) ≤ x.count true := by positivity
  omega

/-- Dyck paths of length `2r` with `k` returns, weighted by `2r/k`. -/
lemma dyck_term (r k : ℕ) (hk : k ∈ range (2 * r + 1)) :
    ((DPk (2 * r) k).card : ℚ) * ((2 * r : ℕ) / k) =
      if 1 ≤ k ∧ k ≤ r then 2 * ((2 * r - k - 1).choose (r - 1) : ℚ) else 0 := by
  rw [Finset.mem_range] at hk
  have hD : (DPk (2 * r) k).card = (KC (2 * r - k) k).card := by
    rw [← card_DPk, show 2 * r - k + k = 2 * r by omega]
  split_ifs with h
  · obtain ⟨hk1, hkr⟩ := h
    have hc := cycle_lemma (r - k) k hk1
    rw [show 2 * (r - k) + k = 2 * r - k by omega] at hc
    have hstep := return_count_step r k hk1 hkr
    have hsym : (2 * r - k).choose (r - k) = (2 * r - k).choose r := Nat.choose_symm_of_eq_add (by omega)
    rw [hsym] at hc
    rw [hD]
    have hc' : ((2 * r - k : ℕ) : ℚ) * (KC (2 * r - k) k).card = k * ((2 * r - k).choose r) := by
      exact_mod_cast hc
    have hstep' : ((2 * r : ℕ) : ℚ) * ((2 * r - k).choose r) =
        2 * ((2 * r - k : ℕ) : ℚ) * ((2 * r - k - 1).choose (r - 1)) := by exact_mod_cast hstep
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hn0 : ((2 * r - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * r - k ≠ 0)
    have e : ((KC (2 * r - k) k).card : ℚ) = k * ((2 * r - k).choose r) / ((2 * r - k : ℕ) : ℚ) := by
      rw [eq_div_iff hn0, ← hc']; ring
    rw [e]
    field_simp
    rw [mul_comm _ ((2 * r : ℕ) : ℚ), hstep']; ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [hD, card_KC_lt (by omega)]; simp

/-- Sum over `k` of the weighted return counts. -/
lemma sum_fiber_zeros (s : Finset (List Bool)) (n : ℕ) (hs : ∀ x ∈ s, x.length = n) (g : ℕ → ℚ) :
    ∑ x ∈ s, g (zeros pm x) = ∑ k ∈ range (n + 1), ((s.filter fun x => zeros pm x = k).card : ℚ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := zeros pm) (t := range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
  · intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hs x hx, zeros_eq_zc]
    exact zc_le_length 0 x

lemma sum_stop (r : ℕ) (T : ℕ → ℚ) :
    ∑ k ∈ range (2 * r + 1), (if 1 ≤ k ∧ k ≤ r then T k else 0) = ∑ j ∈ range r, T (r - j) := by
  rw [← Finset.sum_range_add_sum_Ico _ (show r + 1 ≤ 2 * r + 1 by omega),
    Finset.sum_eq_zero (s := Finset.Ico (r + 1) (2 * r + 1)) fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [if_neg (by omega)], add_zero, Finset.sum_range_succ', if_neg (by omega),
    add_zero, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [if_pos (by omega), show r - 1 - j + 1 = r - j by omega]

/-- **Lemma 5, Dyck paths**: `2r g_r = C(2r, r)`. -/
theorem lemma5_dyck (r : ℕ) (hr : 1 ≤ r) :
    ∑ P ∈ DP (2 * r), ((2 * r : ℕ) : ℚ) / zeros pm P = (2 * r).choose r := by
  rw [sum_fiber_zeros (DP (2 * r)) (2 * r) (fun x hx => (mem_DP.1 hx).1) fun k => ((2 * r : ℕ) : ℚ) / k]
  have e : ∀ k ∈ range (2 * r + 1), (((DP (2 * r)).filter fun x => zeros pm x = k).card : ℚ) *
      (((2 * r : ℕ) : ℚ) / k) = if 1 ≤ k ∧ k ≤ r then 2 * ((2 * r - k - 1).choose (r - 1) : ℚ) else 0 := by
    intro k hk; exact dyck_term r k hk
  rw [Finset.sum_congr rfl e, sum_stop]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hb := stop_balanced s
  have hb' : ((∑ j ∈ range (s + 1), 2 * (s + j).choose s : ℕ) : ℚ) = ((2 * (s + 1)).choose (s + 1) : ℕ) := by
    exact_mod_cast hb
  rw [← hb']; push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show 2 * (s + 1) - (s + 1 - j) - 1 = s + j by omega]

/-- **Lemma 5, bridges**: `2r h_r = 4^r`. -/
theorem lemma5_bridge (r : ℕ) (hr : 1 ≤ r) :
    ∑ B ∈ CW pm (2 * r), ((2 * r : ℕ) : ℚ) / zeros pm B = 4 ^ r := by
  rw [sum_fiber_zeros (CW pm (2 * r)) (2 * r) (fun x hx => (mem_CW.1 hx).1) fun k => ((2 * r : ℕ) : ℚ) / k]
  have e : ∀ k ∈ range (2 * r + 1), (((CW pm (2 * r)).filter fun x => zeros pm x = k).card : ℚ) *
      (((2 * r : ℕ) : ℚ) / k) = if 1 ≤ k ∧ k ≤ r then 2 ^ k * (2 * ((2 * r - k - 1).choose (r - 1) : ℚ)) else 0 := by
    intro k hk
    have h := card_BR k (2 * r)
    rw [BR] at h
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, dyck_term r k hk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, sum_stop]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hb := stop_free s
  have hb' : ((∑ j ∈ range (s + 1), 2 ^ (s + 2 - j) * (s + j).choose s : ℕ) : ℚ) = ((4 ^ (s + 1) : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast at hb'
  rw [← hb']
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show 2 * (s + 1) - (s + 1 - j) - 1 = s + j by omega, show s + 1 - 1 = s by omega,
    show s + 2 - j = (s + 1 - j) + 1 by omega, pow_succ]
  ring

end Slit236
