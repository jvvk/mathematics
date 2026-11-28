/-
Staircase unimodality, the path expansion of the Jacobi operator (paper: Lemma `lem:jacobi`(b), Section 5).

`K_w` has entries `(K_w)_{h,h+1} = (K_w)_{h+1,h} = e^{-wh/2}`. Its truncation `Kmat w H` to heights `0..H` is a
finite matrix. Proved:
* `pow_apply`: `(K^m)_{ab}` is the sum over walks of length `m` from `a` to `b` inside `[0, H]` of
  `∏ e^{-w min(S_{i-1}, S_i)/2}`;
* `pw_eq`: on a Dyck word this product is `e^{-wJ}`, since `∑ min(S_{i-1}, S_i) = ∑ S_i - n = 2J`;
* `jacobi_path`: for `H ≥ 2n` (no walk of length `2n` from `0` reaches height `H + 1`),
  `(K_w^{2n})_{00} = ∑_{Dyck words} e^{-wJ} = B_n(e^{-w})`, for every complex `w`.
-/
import Mathlib
import LeanProofs.Staircase.HighFreq
import LeanProofs.Staircase.Survival

namespace Staircase.JacobiPath

open Finset Staircase.ListSwap Staircase.Reflection Staircase.QChain Staircase.Survival

/-- The entries `(K_w)_{h,h+1} = (K_w)_{h+1,h} = e^{-wh/2}`. -/
noncomputable def kN (w : ℂ) (i c : ℕ) : ℂ :=
  if c = i + 1 then Complex.exp (-w * (i : ℂ) / 2) else if i = c + 1 then Complex.exp (-w * (c : ℂ) / 2) else 0

/-- The truncated Jacobi matrix on heights `0..H`. -/
noncomputable def Kmat (w : ℂ) (H : ℕ) : Matrix (Fin (H + 1)) (Fin (H + 1)) ℂ := fun i j => kN w i j

/-- `∑ min(S_{i-1}, S_i)` along the walk of `l` from `a`. -/
def msum : ℤ → List Bool → ℤ
  | _, [] => 0
  | a, b :: l => (if b then a else a - 1) + msum (a + step b) l

/-- The weight `∏ e^{-w min(S_{i-1}, S_i)/2}`. -/
noncomputable def pw (w : ℂ) : ℤ → List Bool → ℂ
  | _, [] => 1
  | a, b :: l => Complex.exp (-w * ((if b then a else a - 1 : ℤ) : ℂ) / 2) * pw w (a + step b) l

lemma pw_exp (w : ℂ) : ∀ (l : List Bool) (a : ℤ), pw w a l = Complex.exp (-w * (msum a l : ℂ) / 2) := by
  intro l
  induction l with
  | nil => intro a; simp [pw, msum]
  | cons b l ih =>
    intro a
    rw [pw, msum, ih, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- `2 ∑ min = 2 ∑ S_i + a - S_L - L`. -/
lemma two_msum : ∀ (l : List Bool) (a : ℤ), 2 * msum a l = 2 * HighFreq.hs a l + a - endpt a l - l.length := by
  intro l
  induction l with
  | nil => intro a; simp [msum, HighFreq.hs, endpt]
  | cons b l ih =>
    intro a
    simp only [msum, HighFreq.hs, endpt, List.length_cons]
    have := ih (a + step b)
    unfold step at this ⊢
    cases b <;> simp at this ⊢ <;> push_cast <;> linarith

/-- **On a Dyck word the weight is `e^{-wJ}`.** -/
theorem pw_eq (w : ℂ) (n : ℕ) (l : List Bool) (hl : l ∈ QCompare.DL n) : pw w 0 l = Complex.exp (-w * (J n l : ℂ)) := by
  have hlen : l.length = 2 * n := (mem_words _ _).1 (mem_filter.1 hl).1
  have hend : endpt 0 l = 0 := (mem_filter.1 hl).2.2
  have hups : (ups l : ℤ) = n := by
    have he := Survival.endpt_eq 0 l
    rw [hend, hlen] at he
    have : (ups l : ℤ) = (l.count true : ℤ) := rfl
    push_cast at he; omega
  have h1 := two_msum l 0
  have h2 := HighFreq.two_hs 0 l
  rw [hend, hlen] at h1
  rw [hlen, hups] at h2
  have hm : msum 0 l = 2 * J n l := by unfold J; push_cast at h1 h2 ⊢; linarith
  rw [pw_exp, hm]; congr 1; push_cast; ring

/-- Walks of length `m` from `a` to `b` inside `[0, H]`, weighted. -/
noncomputable def Ps (w : ℂ) (H m : ℕ) (a b : ℤ) : ℂ :=
  ∑ l ∈ (words m).filter (fun l => confB 0 H a l = true ∧ endpt a l = b), pw w a l

lemma Ps_zero (w : ℂ) (H : ℕ) (a b : ℤ) : Ps w H 0 a b = if 0 ≤ a ∧ a ≤ H ∧ a = b then 1 else 0 := by
  unfold Ps
  rw [sum_filter, show words 0 = {[]} from rfl, sum_singleton]
  simp only [confB, endpt, pw, decide_eq_true_eq, and_assoc]

lemma Ps_out (w : ℂ) (H m : ℕ) (a b : ℤ) (h : ¬ (0 ≤ a ∧ a ≤ H)) : Ps w H m a b = 0 := by
  unfold Ps
  rw [sum_eq_zero]
  intro l hl
  rw [mem_filter] at hl
  exfalso
  cases l with
  | nil => simp [confB] at hl; omega
  | cons x l => simp [confB] at hl; omega

lemma Ps_succ (w : ℂ) (H m : ℕ) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ H) :
    Ps w H (m + 1) a b = Complex.exp (-w * (a : ℂ) / 2) * Ps w H m (a + 1) b +
      Complex.exp (-w * ((a - 1 : ℤ) : ℂ) / 2) * Ps w H m (a - 1) b := by
  unfold Ps
  rw [sum_filter, sum_filter, sum_filter]
  have := sum_words_succ m (fun l => if confB 0 H a l = true ∧ endpt a l = b then (pw w a l : ℂ) else 0)
  -- the first-step decomposition, over ℂ
  rw [show (∑ l ∈ words (m + 1), if confB 0 H a l = true ∧ endpt a l = b then pw w a l else 0) =
      ∑ l ∈ words m, ((if confB 0 H a (true :: l) = true ∧ endpt a (true :: l) = b then pw w a (true :: l) else 0) +
        (if confB 0 H a (false :: l) = true ∧ endpt a (false :: l) = b then pw w a (false :: l) else 0)) by
    rw [words, sum_union (words_disj m), sum_map, sum_map, ← sum_add_distrib]; rfl]
  rw [sum_add_distrib, mul_sum, mul_sum]
  have hd : decide (0 ≤ a ∧ a ≤ (H : ℤ)) = true := by simp [ha.1, ha.2]
  congr 1 <;> refine sum_congr rfl fun l _ => ?_ <;> simp only [confB, endpt, pw, hd, Bool.true_and, step] <;>
    simp <;> split_ifs <;> simp_all [sub_eq_add_neg]

/-- A row of `K` against a column: the two neighbours. -/
lemma row_sum (w : ℂ) (H m : ℕ) (i : ℕ) (hi : i ≤ H) (b : ℤ) :
    ∑ c ∈ range (H + 1), kN w i c * Ps w H m c b =
      Complex.exp (-w * (i : ℂ) / 2) * Ps w H m ((i : ℤ) + 1) b +
        Complex.exp (-w * (((i : ℤ) - 1 : ℤ) : ℂ) / 2) * Ps w H m ((i : ℤ) - 1) b := by
  have split : ∀ c, kN w i c * Ps w H m c b =
      (if c = i + 1 then Complex.exp (-w * (i : ℂ) / 2) * Ps w H m c b else 0) +
      (if i = c + 1 then Complex.exp (-w * (c : ℂ) / 2) * Ps w H m c b else 0) := by
    intro c; unfold kN
    by_cases h1 : c = i + 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg h1]; split_ifs <;> ring
  rw [sum_congr rfl fun c _ => split c, sum_add_distrib, sum_ite_eq']
  congr 1
  · split_ifs with h
    · push_cast; rfl
    · rw [Ps_out w H m _ b (by rw [mem_range] at h; omega)]; simp
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [sum_eq_zero (fun c _ => by rw [if_neg (by omega)]), Ps_out w H m _ b (by omega)]; simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hc : ∀ c, (if i' + 1 = c + 1 then Complex.exp (-w * (c : ℂ) / 2) * Ps w H m c b else 0) =
          (if c = i' then Complex.exp (-w * (c : ℂ) / 2) * Ps w H m c b else 0) := by
        intro c; by_cases h : c = i'
        · subst h; simp
        · rw [if_neg (by omega), if_neg h]
      rw [sum_congr rfl fun c _ => hc c, sum_ite_eq', if_pos (by rw [mem_range]; omega)]
      push_cast; ring_nf

/-- **Path expansion of the powers of the truncated Jacobi matrix.** -/
theorem pow_apply (w : ℂ) (H : ℕ) : ∀ (m : ℕ) (i j : Fin (H + 1)),
    (Kmat w H ^ m) i j = Ps w H m (i : ℕ) (j : ℕ) := by
  intro m
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Ps_zero, Matrix.one_apply]
    have hi := i.isLt
    by_cases h : i = j
    · subst h; simp; omega
    · rw [if_neg h, if_neg]; rintro ⟨_, _, h'⟩; exact h (Fin.ext (by exact_mod_cast h'))
  | succ m ih =>
    intro i j
    have hi := i.isLt
    rw [pow_succ', Matrix.mul_apply, Ps_succ w H m _ _ ⟨by positivity, by omega⟩]
    simp_rw [ih]
    simp only [Kmat]
    rw [Fin.sum_univ_eq_sum_range (fun c => kN w i c * Ps w H m (c : ℤ) (j : ℕ)) (H + 1)]
    rw [row_sum w H m i (by omega)]
    norm_cast

/-- **Lemma `lem:jacobi`(b).** For `H ≥ 2n`, `(K_w^{2n})_{00} = ∑_{Dyck words} e^{-wJ} = B_n(e^{-w})`. -/
theorem jacobi_path (w : ℂ) (n H : ℕ) (hH : 2 * n ≤ H) :
    (Kmat w H ^ (2 * n)) 0 0 = ∑ l ∈ QCompare.DL n, Complex.exp (-w * (J n l : ℂ)) := by
  rw [pow_apply]
  unfold Ps QCompare.DL
  simp only [Fin.val_zero, Nat.cast_zero]
  rw [show (words (2 * n)).filter (fun l => confB 0 H 0 l = true ∧ endpt 0 l = 0) =
      (words (2 * n)).filter (fun l => nnB 0 l = true ∧ endpt 0 l = 0) by
    refine filter_congr fun l hl => ?_
    rw [confB_eq_nnB _ l 0 (by rw [(mem_words _ _).1 hl]; push_cast; omega)]]
  refine sum_congr rfl fun l hl => pw_eq w n l hl

end Staircase.JacobiPath
