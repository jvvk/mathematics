/-
Staircase unimodality, positivity of the coefficients (paper: Lemma `lem:positive`).

For `n ≥ 1` and every `0 ≤ j ≤ N = n(n-1)/2` there is a Dyck word of semilength `n` with area `j`, so
`b_n(j) = #{l ∈ DL n : J(l) = j} > 0` (`TiltedCF.b`). This is the Dyck-word form of the paper's proof (which uses
the area word `(0, 1, …, p-1, x, 0, …, 0)`); it needs no bijection between area words and Dyck paths.

The witness is `U^p D^y U D^{p-y+1} (UD)^{n-p-1}` with `y ≤ p ≤ n - 1`: it has area `p(p+1)/2 - y`, and these
values cover `[0, N]`.
-/
import Mathlib
import LeanProofs.Staircase.TiltedCF

namespace Staircase.Positive

open Finset Staircase.ListSwap Staircase.Reflection Staircase.QChain

/-- `(UD)^m`. -/
def zz : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: false :: zz m

/-- `U^p D^y U D^{p-y+1}`. -/
def seg (p y : ℕ) : List Bool :=
  List.replicate p true ++ List.replicate y false ++ [true] ++ List.replicate (p - y + 1) false

/-- The witness of area `p(p+1)/2 - y`. -/
def word (n p y : ℕ) : List Bool := seg p y ++ zz (n - p - 1)

lemma length_zz (m : ℕ) : (zz m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [zz, ih]; ring

lemma endpt_rep (a : ℤ) (k : ℕ) (b : Bool) :
    endpt a (List.replicate k b) = a + k * step b := by
  induction k generalizing a with
  | zero => simp [endpt]
  | succ k ih => rw [List.replicate_succ, endpt, ih]; push_cast; ring

lemma endpt_zz (a : ℤ) (m : ℕ) : endpt a (zz m) = a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp only [zz, endpt, ih, step]; simp

lemma nnB_rep_true (a : ℤ) (ha : 0 ≤ a) (k : ℕ) : nnB a (List.replicate k true) = true := by
  induction k generalizing a with
  | zero => simp [nnB, ha]
  | succ k ih => rw [List.replicate_succ, nnB, ih _ (by simp [step]; linarith)]; simp [ha]

lemma nnB_rep_false (a : ℤ) (k : ℕ) (hk : (k : ℤ) ≤ a) : nnB a (List.replicate k false) = true := by
  induction k generalizing a with
  | zero => simp [nnB]; exact_mod_cast hk
  | succ k ih =>
    rw [List.replicate_succ, nnB, ih _ (by simp [step]; push_cast at hk; linarith)]
    simp; push_cast at hk; linarith

lemma nnB_zz (a : ℤ) (ha : 0 ≤ a) (m : ℕ) : nnB a (zz m) = true := by
  induction m generalizing a with
  | zero => simp [zz, nnB, ha]
  | succ m ih =>
    simp only [zz, nnB, step]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [show a + 1 + -1 = a by ring, ih a ha]
    simp [ha]; linarith

lemma W_rep_true (k : ℕ) : 2 * W (List.replicate k true) = k * (k + 1) := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [List.replicate_succ, W]
    have : ups (List.replicate k true) = k := by simp [ups]
    rw [this]; push_cast; simp only [ite_true]; linarith

lemma W_rep_false (k : ℕ) : W (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [List.replicate_succ, W, ih]
    have : ups (List.replicate k false) = 0 := by simp [ups, List.count_replicate]
    simp [this]

lemma ups_zz (m : ℕ) : ups (zz m) = m := by
  induction m with
  | zero => simp [zz, ups]
  | succ m ih => simp only [zz, ups] at ih ⊢; simp [ih]

lemma W_zz (m : ℕ) : W (zz m) = (m : ℤ) ^ 2 := by
  induction m with
  | zero => simp [zz, W]
  | succ m ih =>
    simp only [zz, W, ih]
    have h1 : ups (false :: zz m) = m := by simp [ups]; exact ups_zz m
    rw [h1]; simp; rw [ups_zz]; ring

lemma length_seg (p y : ℕ) (hy : y ≤ p) : (seg p y).length = 2 * p + 2 := by
  simp [seg]; omega

lemma ups_seg (p y : ℕ) : ups (seg p y) = p + 1 := by
  simp [seg, ups, List.count_append, List.count_replicate]

lemma W_seg (p y : ℕ) : 2 * W (seg p y) = (p : ℤ) * (p + 1) + 2 * (p + y + 1) := by
  unfold seg
  simp only [W_append, W_rep_false]
  have hu1 : ups (List.replicate (p - y + 1) false) = 0 := by simp [ups, List.count_replicate]
  have hu2 : ups (List.replicate y false) = 0 := by simp [ups, List.count_replicate]
  have hu3 : ups [true] = 1 := by simp [ups]
  have hw : W [true] = 1 := by simp [W, ups]
  rw [hu1, hu2, hu3, hw]
  have := W_rep_true p
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  push_cast
  linarith

/-- The walk of `seg p y`: nonnegative, back at `0`. -/
lemma seg_walk (p y : ℕ) (hy : y ≤ p) : nnB 0 (seg p y) = true ∧ endpt 0 (seg p y) = 0 := by
  have hyz : (y : ℤ) ≤ p := by exact_mod_cast hy
  have hc : ((p - y + 1 : ℕ) : ℤ) = (p : ℤ) - y + 1 := by push_cast [Nat.cast_sub hy]; ring
  have h1 : nnB 0 (List.replicate p true) = true := nnB_rep_true 0 le_rfl p
  have e1 : endpt 0 (List.replicate p true) = p := by rw [endpt_rep]; simp [step]
  have h2 : nnB (p : ℤ) (List.replicate y false) = true := nnB_rep_false _ _ hyz
  have e2 : endpt (p : ℤ) (List.replicate y false) = (p : ℤ) - y := by rw [endpt_rep]; simp [step]; ring
  have h3 : nnB ((p : ℤ) - y) [true] = true := by simp [nnB, step]; constructor <;> linarith
  have e3 : endpt ((p : ℤ) - y) [true] = (p : ℤ) - y + 1 := by simp [endpt, step]
  have h4 : nnB ((p : ℤ) - y + 1) (List.replicate (p - y + 1) false) = true := nnB_rep_false _ _ (by rw [hc])
  have e4 : endpt ((p : ℤ) - y + 1) (List.replicate (p - y + 1) false) = 0 := by
    rw [endpt_rep, hc]; simp [step]
  unfold seg
  simp only [List.append_assoc, nnB_append, endpt_append, e1, e2, e3, e4, h1, h2, h3, h4, Bool.and_self,
    and_self]

/-- The witness is a Dyck word of semilength `n`. -/
lemma word_mem (n p y : ℕ) (hy : y ≤ p) (hp : p + 1 ≤ n) : word n p y ∈ QCompare.DL n := by
  obtain ⟨hn, he⟩ := seg_walk p y hy
  unfold QCompare.DL word
  rw [mem_filter, mem_words]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, length_seg p y hy, length_zz]; omega
  · rw [nnB_append, hn, he, nnB_zz 0 le_rfl]; rfl
  · rw [endpt_append, he, endpt_zz]

/-- Its area: `2 J = p(p+1) - 2y`. -/
lemma word_area (n p y : ℕ) (hy : y ≤ p) (hp : p + 1 ≤ n) :
    2 * J n (word n p y) = (p : ℤ) * (p + 1) - 2 * y := by
  unfold J word
  rw [W_append, W_zz, ups_zz, length_seg p y hy]
  have hs := W_seg p y
  obtain ⟨m, rfl⟩ : ∃ m, n = p + 1 + m := ⟨n - p - 1, by omega⟩
  rw [show p + 1 + m - p - 1 = m by omega]
  push_cast
  nlinarith

/-- **Lemma `lem:positive`.** For `n ≥ 1` and `0 ≤ j ≤ N = n(n-1)/2` some Dyck word of semilength `n` has
area `j`. -/
theorem exists_area (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * j ≤ n * (n - 1)) :
    ∃ l ∈ QCompare.DL n, J n l = j := by
  have hex : ∃ p, 2 * j ≤ p * (p + 1) := ⟨n - 1, by rw [show n - 1 + 1 = n by omega, Nat.mul_comm (n - 1) n]; exact hj⟩
  classical
  set p := Nat.find hex with hpdef
  have hpj : 2 * j ≤ p * (p + 1) := Nat.find_spec hex
  have hpn : p + 1 ≤ n := by
    have := Nat.find_min' hex (show 2 * j ≤ (n - 1) * (n - 1 + 1) by
      rw [show n - 1 + 1 = n by omega, Nat.mul_comm (n - 1) n]; exact hj)
    omega
  have hev : 2 * (p * (p + 1) / 2) = p * (p + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self p))
  set y := p * (p + 1) / 2 - j with hydef
  have hy2 : 2 * y = p * (p + 1) - 2 * j := by omega
  have hyp : y ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · have : j = 0 := by rw [h0] at hpj; omega
      simp [hydef, h0, this]
    · have hmin : ¬ 2 * j ≤ (p - 1) * (p - 1 + 1) := Nat.find_min hex (by omega)
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq, show q + 1 - 1 = q by omega] at hmin
      rw [hq] at hy2 ⊢
      have : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by ring
      omega
  refine ⟨word n p y, word_mem n p y hyp hpn, ?_⟩
  have h := word_area n p y hyp hpn
  have : (2 * y : ℕ) = p * (p + 1) - 2 * j := hy2
  have hz : (2 : ℤ) * y = (p : ℤ) * (p + 1) - 2 * j := by
    have : ((2 * y : ℕ) : ℤ) = ((p * (p + 1) - 2 * j : ℕ) : ℤ) := by rw [hy2]
    push_cast [Nat.cast_sub hpj] at this; linarith
  linarith

/-- **`b_n(j) > 0`** for `n ≥ 1` and `0 ≤ j ≤ N`, with `b_n(j) = #{l ∈ DL n : J(l) = j}` as in `TiltedCF.b`. -/
theorem b_pos (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * j ≤ n * (n - 1)) : 0 < TiltedCF.b n j := by
  obtain ⟨l, hl, hJ⟩ := exists_area n hn j hj
  unfold TiltedCF.b
  have : 0 < ((QCompare.DL n).filter (fun l => (J n l).toNat = j)).card :=
    card_pos.2 ⟨l, mem_filter.2 ⟨hl, by rw [hJ]; simp⟩⟩
  exact_mod_cast this

end Staircase.Positive
