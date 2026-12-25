import Mathlib

/-!
# Distributing decreasing values into gaps (Zhou-Yu, proof of Theorem 3.1)

Zhou-Yu insert the values `1, …, m-1` in decreasing order into the gaps after the larger values, every
gap after a fixed point getting at least one. Inserting them one at a time from the left, the state is the
stretch of larger values right of the last inserted one: `r` of them, `u` of them fixed points still to be
covered. With `K` values still to come the number of completions is `w K r u = C(K - u + r, r)` (zero if
`u > K`). The next value goes into the current gap or after any later larger value, but not past an
uncovered fixed point; `tele` is the resulting telescoping (Pascal's rule), and `tele_M` the same with the
gap right after the value `M` forbidden.
-/

open Finset

namespace ArrowCompanion

/-- Completions of a stretch with `r` larger values, `u` of them uncovered fixed points, by `K` values. -/
def w (K r u : ℕ) : ℕ := if u ≤ K then (K - u + r).choose r else 0

lemma w_zero (K : ℕ) : w K 0 0 = 1 := by simp [w]

/-- Passing a larger value that is not a fixed point. -/
lemma w_pascal1 (K r u : ℕ) : w (K + 1) (r + 1) u = w K (r + 1) u + w (K + 1) r u := by
  unfold w
  rcases Nat.lt_or_ge K u with h | h
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
    · simp
    · simp [show ¬ u ≤ K + 1 by omega, show ¬ u ≤ K by omega]
  · rw [if_pos (by omega), if_pos h, if_pos (by omega), show K + 1 - u + (r + 1) = (K - u + r + 1) + 1 by omega,
      Nat.choose_succ_succ', show K - u + (r + 1) = K - u + r + 1 by omega,
      show K + 1 - u + r = K - u + r + 1 by omega]
    ring

/-- Covering a fixed point: the next value goes right after it. -/
lemma w_pascal2 (K r u : ℕ) : w (K + 1) (r + 1) (u + 1) = w K (r + 1) (u + 1) + w K r u := by
  unfold w
  rcases Nat.lt_or_ge K (u + 1) with h | h
  · rcases Nat.lt_or_ge K u with h' | h'
    · simp [show ¬ u + 1 ≤ K + 1 by omega, show ¬ u + 1 ≤ K by omega, show ¬ u ≤ K by omega]
    · have : u = K := by omega
      subst this; simp
  · rw [if_pos (by omega), if_pos h, if_pos (by omega),
      show K + 1 - (u + 1) + (r + 1) = (K - u + r) + 1 by omega, Nat.choose_succ_succ',
      show K - (u + 1) + (r + 1) = K - u + r by omega]
    ring

variable (B F : ℕ → Prop) [DecidablePred B] [DecidablePred F] (K n : ℕ)

/-- Larger values at positions `≥ x`. -/
def Rc (x : ℕ) : ℕ := ∑ i ∈ Ico x n, if B i then 1 else 0

/-- Larger fixed points at positions `≥ x`. -/
def Uc (x : ℕ) : ℕ := ∑ i ∈ Ico x n, if B i ∧ F i then 1 else 0

/-- The next value may go into gap `g` (after position `g - 1`) only if no larger fixed point lies at a
position in `[x, g - 1)`. -/
def Ok (x g : ℕ) : Prop := ∀ i < g, x ≤ i → i + 1 < g → ¬ (B i ∧ F i)

instance (x g : ℕ) : Decidable (Ok B F x g) := by unfold Ok; infer_instance

lemma Rc_succ {x : ℕ} (hx : x < n) : Rc B n x = (if B x then 1 else 0) + Rc B n (x + 1) := by
  unfold Rc; rw [sum_eq_sum_Ico_succ_bot hx]

lemma Uc_succ {x : ℕ} (hx : x < n) : Uc B F n x = (if B x ∧ F x then 1 else 0) + Uc B F n (x + 1) := by
  unfold Uc; rw [sum_eq_sum_Ico_succ_bot hx]

lemma Rc_self : Rc B n n = 0 := by simp [Rc]
lemma Uc_self : Uc B F n n = 0 := by simp [Uc]

/-- **Telescoping over a stretch of larger values.** -/
theorem tele : ∀ d x, n - x = d → x ≤ n → (∀ i, x ≤ i → i < n → B i) → ∀ K,
    ∑ g ∈ Ico x (n + 1), (if Ok B F x g then w K (Rc B n g) (Uc B F n g) else 0) =
      w (K + 1) (Rc B n x) (Uc B F n x)
  | 0, x, hd, hx, _, K => by
    have : x = n := by omega
    subst this
    rw [Nat.Ico_succ_singleton, sum_singleton, if_pos (show Ok B F x x from fun i hi h1 _ => by omega), Rc_self, Uc_self,
      w_zero, w_zero]
  | d + 1, x, hd, hx, hB, K => by
    have hxn : x < n := by omega
    have ih := tele d (x + 1) (by omega) hxn (fun i h1 h2 => hB i (by omega) h2) K
    rw [sum_eq_sum_Ico_succ_bot (show x < n + 1 by omega),
      if_pos (show Ok B F x x from fun i hi h1 _ => by omega), Rc_succ B n hxn, Uc_succ B F n hxn, if_pos (hB x le_rfl hxn)]
    by_cases hF : F x
    · rw [if_pos ⟨hB x le_rfl hxn, hF⟩]
      -- only the gap right after the fixed point `x` survives
      rw [sum_eq_single_of_mem (x + 1) (by simp; omega)]
      · rw [if_pos (show Ok B F x (x + 1) from fun i hi h1 h2 => by omega)]
        rw [add_comm 1 (Rc B n (x + 1)), add_comm 1 (Uc B F n (x + 1)), w_pascal2]
      · intro g hg hne
        rw [mem_Ico] at hg
        rw [if_neg]
        intro h
        exact h x (by omega) le_rfl (by omega) ⟨hB x le_rfl hxn, hF⟩
    · rw [if_neg (fun h => hF h.2), zero_add]
      have hc : ∀ g ∈ Ico (x + 1) (n + 1), (if Ok B F x g then w K (Rc B n g) (Uc B F n g) else 0) =
          if Ok B F (x + 1) g then w K (Rc B n g) (Uc B F n g) else 0 := by
        intro g _
        congr 1
        apply propext
        constructor
        · intro h i hi h1 h2; exact h i hi (by omega) h2
        · intro h i hi h1 h2
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact fun hh => hF hh.2
          · exact h i hi (by omega) h2
      rw [sum_congr rfl hc, ih, add_comm 1 (Rc B n (x + 1)), w_pascal1]

/-- **The same with the value `M` at position `x`**: the gap right after `M` is forbidden (it would stop
`M` being a fixed point), and `M` itself is not a larger value. -/
theorem tele_M {x : ℕ} (hxn : x < n) (hBx : ¬ B x) (hB : ∀ i, x < i → i < n → B i) :
    ∑ g ∈ Ico x (n + 1), (if g ≠ x + 1 ∧ Ok B F x g then w K (Rc B n g) (Uc B F n g) else 0) =
      w (K + 1) (Rc B n x) (Uc B F n x) := by
  have ih := tele B F n (n - (x + 1)) (x + 1) rfl hxn (fun i h1 h2 => hB i (by omega) h2) K
  have hR : Rc B n x = Rc B n (x + 1) := by rw [Rc_succ B n hxn, if_neg hBx, zero_add]
  have hU : Uc B F n x = Uc B F n (x + 1) := by
    rw [Uc_succ B F n hxn, if_neg (fun h => hBx h.1), zero_add]
  have h1 : ∑ g ∈ Ico x (n + 1), (if g ≠ x + 1 ∧ Ok B F x g then w K (Rc B n g) (Uc B F n g) else 0) =
      w K (Rc B n (x + 1)) (Uc B F n (x + 1)) + ∑ g ∈ Ico (x + 2) (n + 1),
        (if g ≠ x + 1 ∧ Ok B F x g then w K (Rc B n g) (Uc B F n g) else 0) := by
    rw [sum_eq_sum_Ico_succ_bot (show x < n + 1 by omega),
      sum_eq_sum_Ico_succ_bot (show x + 1 < n + 1 by omega),
      if_pos ⟨by omega, show Ok B F x x from fun i hi h1 _ => by omega⟩, if_neg (fun h => h.1 rfl), hR, hU,
      zero_add]
  have h2 : ∑ g ∈ Ico (x + 1) (n + 1), (if Ok B F (x + 1) g then w K (Rc B n g) (Uc B F n g) else 0) =
      w K (Rc B n (x + 1)) (Uc B F n (x + 1)) + ∑ g ∈ Ico (x + 2) (n + 1),
        (if Ok B F (x + 1) g then w K (Rc B n g) (Uc B F n g) else 0) := by
    rw [sum_eq_sum_Ico_succ_bot (show x + 1 < n + 1 by omega),
      if_pos (show Ok B F (x + 1) (x + 1) from fun i hi h1 _ => by omega)]
  rw [hR, hU, ← ih, h1, h2]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  rw [mem_Ico] at hg
  congr 1
  apply propext
  constructor
  · rintro ⟨-, h⟩ i hi h1 h2; exact h i hi (by omega) h2
  · intro h
    refine ⟨by omega, fun i hi h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fun hh => hBx hh.1
    · exact h i hi (by omega) h2

end ArrowCompanion
