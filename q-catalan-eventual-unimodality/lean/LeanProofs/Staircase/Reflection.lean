/-
Staircase unimodality, Lemma A (combinatorial part): the reflection count for walks in a strip.
Walks are words in {up, down}; `cnt lo hi L a x` counts words of length L that start at height a, stay in
[lo, hi] at every time (including the start), and end at x.
Main result: for 0 ≤ a, x ≤ h - 1 and d = h + 1,
  cnt 0 (h-1) L a x = Σ_{k ∈ Z} ( F_L(x - a + 2kd) - F_L(x + a + 2 + 2kd) ),
where F_L(y) = number of free words of length L with displacement y = C(L, (L+y)/2).
-/
import Mathlib

namespace Staircase.Reflection

open Finset

def step (b : Bool) : ℤ := if b then 1 else -1

/-- All words of length `L`. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (words L).map ⟨List.cons true, List.cons_injective⟩ ∪
      (words L).map ⟨List.cons false, List.cons_injective⟩

lemma mem_words (L : ℕ) (l : List Bool) : l ∈ words L ↔ l.length = L := by
  induction L generalizing l with
  | zero => simp [words]
  | succ L ih =>
    cases l with
    | nil => simp [words]
    | cons b l => cases b <;> simp [words, ih]

def endpt : ℤ → List Bool → ℤ
  | a, [] => a
  | a, b :: l => endpt (a + step b) l

/-- The walk started at `a` stays in `[lo, hi]` at every time. -/
def confB (lo hi : ℤ) : ℤ → List Bool → Bool
  | a, [] => decide (lo ≤ a ∧ a ≤ hi)
  | a, b :: l => decide (lo ≤ a ∧ a ≤ hi) && confB lo hi (a + step b) l

def cnt (lo hi : ℤ) (L : ℕ) (a x : ℤ) : ℕ :=
  ((words L).filter (fun l => confB lo hi a l = true ∧ endpt a l = x)).card

lemma cnt_zero (lo hi a x : ℤ) : cnt lo hi 0 a x = if lo ≤ a ∧ a ≤ hi ∧ a = x then 1 else 0 := by
  unfold cnt; simp only [words, filter_singleton, confB, endpt, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

lemma cnt_succ (lo hi : ℤ) (L : ℕ) (a x : ℤ) :
    cnt lo hi (L + 1) a x =
      if lo ≤ a ∧ a ≤ hi then cnt lo hi L (a + 1) x + cnt lo hi L (a - 1) x else 0 := by
  unfold cnt
  rw [words, filter_union, card_union_of_disjoint]
  · rw [filter_map, filter_map, card_map, card_map]
    split_ifs with h
    · congr 1 <;> (congr 1; ext l; simp [confB, endpt, step, h, sub_eq_add_neg])
    · have e : ∀ b, ((words L).filter ((fun l => confB lo hi a l = true ∧ endpt a l = x) ∘
          ⇑(⟨List.cons b, List.cons_injective⟩ : List Bool ↪ List Bool))) = ∅ := by
        intro b; ext l; simp [confB, h]
      rw [e, e]; simp
  · rw [disjoint_left]
    intro l h1 h2
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨⟨u, -, rfl⟩, -⟩ := h1
    obtain ⟨⟨v, -, hv⟩, -⟩ := h2
    simp at hv

lemma cnt_out (lo hi : ℤ) (L : ℕ) (a x : ℤ) (h : ¬ (lo ≤ a ∧ a ≤ hi)) : cnt lo hi L a x = 0 := by
  cases L with
  | zero => rw [cnt_zero]; simp only [ite_eq_right_iff]; intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h
  | succ L => rw [cnt_succ, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

/-- Free count: words of length `L` with displacement `y`. -/
def F : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | L + 1, y => F L (y - 1) + F L (y + 1)

lemma F_vanish (L : ℕ) (y : ℤ) (hy : (L : ℤ) < |y|) : F L y = 0 := by
  induction L generalizing y with
  | zero => simp only [F]; rw [if_neg]; intro h; simp [h] at hy
  | succ L ih =>
    simp only [F]
    have h1 := abs_sub_abs_le_abs_sub y 1
    have h2 := abs_sub_abs_le_abs_sub y (-1)
    rw [abs_neg, abs_one, sub_neg_eq_add] at h2
    rw [abs_one] at h1
    push_cast at hy
    rw [ih _ (by linarith), ih _ (by linarith)]

/-- The image sum over `k = i - K`, `i < 2K + 1`, with period `2d`, `d = h + 1`. -/
def R (K : ℕ) (h : ℤ) (L : ℕ) (a x : ℤ) : ℤ :=
  ∑ i ∈ range (2 * K + 1), ((F L (x - a + 2 * ((i : ℤ) - K) * (h + 1)) : ℤ) -
    F L (x + a + 2 + 2 * ((i : ℤ) - K) * (h + 1)))

lemma R_succ (K : ℕ) (h : ℤ) (L : ℕ) (a x : ℤ) :
    R K h (L + 1) a x = R K h L (a + 1) x + R K h L (a - 1) x := by
  unfold R; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  simp only [F]; push_cast
  set t : ℤ := 2 * ((i : ℤ) - K) * (h + 1)
  rw [show x - a + t - 1 = x - (a + 1) + t by ring, show x - a + t + 1 = x - (a - 1) + t by ring,
    show x + a + 2 + t - 1 = x + (a - 1) + 2 + t by ring,
    show x + a + 2 + t + 1 = x + (a + 1) + 2 + t by ring]
  ring

lemma R_bottom (K : ℕ) (h : ℤ) (L : ℕ) (x : ℤ) : R K h L (-1) x = 0 := by
  unfold R; refine sum_eq_zero fun i _ => ?_
  rw [show x - -1 + 2 * ((i : ℤ) - K) * (h + 1) = x + -1 + 2 + 2 * ((i : ℤ) - K) * (h + 1) by ring]
  simp

lemma R_top (K : ℕ) (h : ℤ) (L : ℕ) (x : ℤ) (hL : L ≤ K) (hx0 : 0 ≤ x) (hx1 : x ≤ h - 1) :
    R K h L h x = 0 := by
  unfold R
  set g : ℕ → ℤ := fun i => (F L (x - h + 2 * ((i : ℤ) - K) * (h + 1)) : ℤ)
  have hterm : ∀ i ∈ range (2 * K + 1), ((F L (x - h + 2 * ((i : ℤ) - K) * (h + 1)) : ℤ) -
      F L (x + h + 2 + 2 * ((i : ℤ) - K) * (h + 1))) = g i - g (i + 1) := by
    intro i _; simp only [g]; push_cast
    rw [show x + h + 2 + 2 * ((i : ℤ) - K) * (h + 1) = x - h + 2 * ((i : ℤ) + 1 - K) * (h + 1) by ring]
  rw [sum_congr rfl hterm, sum_range_sub']
  have hK : (L : ℤ) ≤ K := by exact_mod_cast hL
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hKh : (K : ℤ) ≤ K * (h + 1) := by nlinarith
  simp only [g]; push_cast
  rw [F_vanish, F_vanish]
  · simp
  · rw [lt_abs]; left; nlinarith
  · rw [lt_abs]; right; nlinarith

/-- **Reflection count.** For `0 ≤ a, x ≤ h - 1` and `L ≤ K`, the number of words of length `L` from `a` to
`x` that stay in `[0, h - 1]` equals the image sum `R`. -/
theorem reflection (K : ℕ) (h x : ℤ) (hx0 : 0 ≤ x) (hx1 : x ≤ h - 1) :
    ∀ L : ℕ, L ≤ K → ∀ a : ℤ, 0 ≤ a → a ≤ h - 1 → (cnt 0 (h - 1) L a x : ℤ) = R K h L a x := by
  intro L
  induction L with
  | zero =>
    intro _ a ha0 ha1
    rw [cnt_zero]
    unfold R
    simp only [F, sum_sub_distrib]
    have hz : ∑ i ∈ range (2 * K + 1),
        ((if x + a + 2 + 2 * ((i : ℤ) - K) * (h + 1) = 0 then 1 else 0 : ℕ) : ℤ) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [if_neg]; · simp
      intro he
      rcases le_or_gt 0 ((i : ℤ) - K) with ht | ht
      · nlinarith
      · nlinarith
    rw [hz, sub_zero, sum_eq_single K]
    · simp only [sub_self, mul_zero, zero_mul, add_zero]
      by_cases hax : a = x
      · subst hax; simp [ha0, ha1]
      · rw [if_neg (by tauto), if_neg (by intro h'; apply hax; linarith)]
    · intro i _ hi
      rw [if_neg]; · simp
      intro he
      have : (i : ℤ) - K ≠ 0 := by intro h0; apply hi; omega
      rcases lt_or_gt_of_ne this with ht | ht
      · nlinarith
      · nlinarith
    · intro hK; exfalso; exact hK (mem_range.mpr (by omega))
  | succ L ih =>
    intro hL a ha0 ha1
    rw [cnt_succ, if_pos ⟨ha0, ha1⟩, R_succ]
    push_cast
    congr 1
    · by_cases hb : a + 1 ≤ h - 1
      · exact ih (by omega) (a + 1) (by omega) hb
      · have : a + 1 = h := by omega
        rw [this, cnt_out _ _ _ _ _ (by omega), R_top K h L x (by omega) hx0 hx1]; simp
    · by_cases hb : 0 ≤ a - 1
      · exact ih (by omega) (a - 1) hb (by omega)
      · have : a - 1 = -1 := by omega
        rw [this, cnt_out _ _ _ _ _ (by omega), R_bottom]; simp

/-! ### Binomial form -/

/-- `C(L, j)` extended by zero to negative `j`. -/
def ch (L : ℕ) (j : ℤ) : ℕ := if 0 ≤ j then L.choose j.toNat else 0

lemma ch_succ (L : ℕ) (j : ℤ) : ch L (j - 1) + ch L j = ch (L + 1) j := by
  unfold ch
  rcases lt_trichotomy j 0 with hj | hj | hj
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · subst hj; simp
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    rw [show ((t : ℤ) + 1 - 1).toNat = t by omega, show ((t : ℤ) + 1).toNat = t + 1 by omega]
    exact (Nat.choose_succ_succ' L t).symm

lemma F_eq (L : ℕ) (y : ℤ) : F L y = if Even (y + L) then ch L ((y + L) / 2) else 0 := by
  induction L generalizing y with
  | zero =>
    simp only [F, CharP.cast_eq_zero, add_zero]
    by_cases hy : y = 0
    · subst hy; simp [ch]
    · rw [if_neg hy]
      split_ifs with he
      · obtain ⟨r, hr⟩ := he
        unfold ch
        split_ifs with h0
        · rw [Nat.choose_eq_zero_of_lt]; omega
        · rfl
      · rfl
  | succ L ih =>
    simp only [F]
    rw [ih, ih]
    push_cast
    by_cases he : Even (y + (L + 1))
    · obtain ⟨r, hr⟩ := he
      rw [if_pos ⟨r - 1, by omega⟩, if_pos ⟨r, by omega⟩, if_pos ⟨r, hr⟩,
        show (y - 1 + L) / 2 = r - 1 by omega, show (y + 1 + L) / 2 = r by omega,
        show (y + (L + 1)) / 2 = r by omega, ch_succ]
    · have h1 : ¬ Even (y - 1 + L) := by
        intro ⟨r, hr⟩; exact he ⟨r + 1, by omega⟩
      have h2 : ¬ Even (y + 1 + L) := by
        intro ⟨r, hr⟩; exact he ⟨r, by omega⟩
      rw [if_neg h1, if_neg h2, if_neg he]

/-- **Strip formula for Dyck-type walks.** Walks of length `2n` from 0 to 0 staying in `[0, h - 1]`:
`Σ_{k ∈ Z} ( C(2n, n + kd) - C(2n, n + kd + 1) )`, `d = h + 1` (any `K ≥ 2n` suffices for the range of k). -/
theorem strip_formula (n : ℕ) (h : ℤ) (hh : 1 ≤ h) (K : ℕ) (hK : 2 * n ≤ K) :
    (cnt 0 (h - 1) (2 * n) 0 0 : ℤ) = ∑ i ∈ range (2 * K + 1),
      ((ch (2 * n) (n + ((i : ℤ) - K) * (h + 1)) : ℤ) - ch (2 * n) (n + ((i : ℤ) - K) * (h + 1) + 1)) := by
  rw [reflection K h 0 le_rfl (by omega) (2 * n) hK 0 le_rfl (by omega)]
  unfold R
  refine sum_congr rfl fun i _ => ?_
  rw [F_eq, F_eq]
  push_cast
  set t : ℤ := ((i : ℤ) - K) * (h + 1)
  rw [if_pos ⟨t + n, by ring⟩, if_pos ⟨t + n + 1, by ring⟩,
    show (0 + 2 * ((i : ℤ) - K) * (h + 1) + 2 * n) = 2 * (n + t) by ring,
    show (2 + 2 * ((i : ℤ) - K) * (h + 1) + 2 * n) = 2 * (n + t + 1) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]

/-! ### Dyck count and the second-difference formula for the height tail -/

/-- `c_j = C(2n, n + j)` (zero outside `|j| ≤ n`). -/
def c (n : ℕ) (j : ℤ) : ℤ := ch (2 * n) (n + j)

lemma c_nat (n x : ℕ) : c n x = ((2 * n).choose (n + x) : ℤ) := by
  simp [c, ch, show (0 : ℤ) ≤ n + x by positivity]; norm_cast

lemma c_vanish (n : ℕ) (j : ℤ) (hj : (n : ℤ) < |j|) : c n j = 0 := by
  unfold c ch
  rcases lt_abs.mp hj with h | h
  · rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg (by omega)]; simp

lemma c_symm (n : ℕ) (j : ℤ) : c n (-j) = c n j := by
  by_cases hj : (n : ℤ) < |j|
  · rw [c_vanish n j hj, c_vanish n (-j) (by rwa [abs_neg])]
  · push Not at hj
    have h1 := (abs_le.mp hj).1
    have h2 := (abs_le.mp hj).2
    unfold c ch
    rw [if_pos (by omega), if_pos (by omega)]
    rw [Nat.choose_symm_of_eq_add (show 2 * n = ((n : ℤ) + -j).toNat + ((n : ℤ) + j).toNat by omega)]

lemma sum_split (K : ℕ) (f : ℤ → ℤ) :
    ∑ i ∈ range (2 * K + 1), f ((i : ℤ) - K) = f 0 + ∑ k ∈ range K, (f (k + 1) + f (-(k + 1))) := by
  rw [show 2 * K + 1 = (K + 1) + K by ring, sum_range_add, sum_range_succ, sum_add_distrib]
  have h1 : ∑ i ∈ range K, f ((i : ℤ) - K) = ∑ k ∈ range K, f (-((k : ℤ) + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    congr 1; rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ∑ i ∈ range K, f (((K + 1 + i : ℕ) : ℤ) - K) = ∑ k ∈ range K, f ((k : ℤ) + 1) := by
    refine sum_congr rfl fun j _ => ?_; congr 1; push_cast; ring
  rw [h1, h2]; simp only [sub_self]; ring

/-- Strip formula in second-difference form. -/
theorem strip_c (n : ℕ) (h : ℤ) (hh : 1 ≤ h) (K : ℕ) (hK : 2 * n ≤ K) :
    (cnt 0 (h - 1) (2 * n) 0 0 : ℤ) = c n 0 - c n 1 - ∑ k ∈ range K,
      (c n (((k : ℤ) + 1) * (h + 1) - 1) - 2 * c n (((k : ℤ) + 1) * (h + 1)) +
        c n (((k : ℤ) + 1) * (h + 1) + 1)) := by
  rw [strip_formula n h hh K hK]
  let f : ℤ → ℤ := fun t => c n (t * (h + 1)) - c n (t * (h + 1) + 1)
  rw [show (∑ i ∈ range (2 * K + 1), ((ch (2 * n) (n + ((i : ℤ) - K) * (h + 1)) : ℤ) -
      ch (2 * n) (n + ((i : ℤ) - K) * (h + 1) + 1))) = ∑ i ∈ range (2 * K + 1), f ((i : ℤ) - K) from
    sum_congr rfl fun i _ => by simp only [f, c, add_assoc]]
  rw [sum_split]
  simp only [f, zero_mul, zero_add, sub_eq_add_neg, ← sum_neg_distrib, add_assoc]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [show -((k : ℤ) + 1) * (h + 1) = -(((k : ℤ) + 1) * (h + 1)) by ring, c_symm,
    show -(((k : ℤ) + 1) * (h + 1)) + 1 = -(((k : ℤ) + 1) * (h + 1) + -1) by ring, c_symm]
  ring

/-- **Dyck count.** For every cap `H ≥ n`, walks of length `2n` from 0 to 0 in `[0, H]` number
`C(2n, n) - C(2n, n + 1)` (in particular the count does not depend on the cap: these are the Dyck paths). -/
theorem dyck_count (n : ℕ) (H : ℤ) (hH : (n : ℤ) ≤ H) :
    (cnt 0 H (2 * n) 0 0 : ℤ) = c n 0 - c n 1 := by
  have := strip_c n (H + 1) (by omega) (2 * n) le_rfl
  rw [show H + 1 - 1 = H by ring] at this
  rw [this, sub_eq_self]
  refine sum_eq_zero fun k _ => ?_
  have hk : (0 : ℤ) ≤ k := by positivity
  have hs : H + 2 ≤ ((k : ℤ) + 1) * (H + 1 + 1) := by nlinarith
  rw [c_vanish, c_vanish, c_vanish] <;> [simp; skip; skip; skip] <;>
    (rw [lt_abs]; left; linarith)

/-- **Height tail, exact form.** The number of Dyck paths of semilength `n` whose maximum height is at least
`h` (all Dyck paths minus those confined to `[0, h - 1]`) is
`Σ_{k ≥ 1} ( c_{kd - 1} - 2 c_{kd} + c_{kd + 1} )`, `d = h + 1`, `c_j = C(2n, n + j)`. -/
theorem tail_count (n : ℕ) (H : ℤ) (hH : (n : ℤ) ≤ H) (h : ℤ) (hh : 1 ≤ h) (K : ℕ) (hK : 2 * n ≤ K) :
    (cnt 0 H (2 * n) 0 0 : ℤ) - cnt 0 (h - 1) (2 * n) 0 0 = ∑ k ∈ range K,
      (c n (((k : ℤ) + 1) * (h + 1) - 1) - 2 * c n (((k : ℤ) + 1) * (h + 1)) +
        c n (((k : ℤ) + 1) * (h + 1) + 1)) := by
  rw [dyck_count n H hH, strip_c n h hh K hK]; ring

end Staircase.Reflection
