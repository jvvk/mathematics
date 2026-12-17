import Mathlib

open Finset

namespace Rooted

/-- Height after `k` steps; the word `a` (length `L`) is read twice around the circle. -/
def H (L : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, (a (i % L) - b i)

/-- The rooted exchange: swap `a 0` and `b 0`. -/
def ex (a b : ℕ → ℤ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  (Function.update a 0 (b 0), Function.update b 0 (a 0))

def Bits (f : ℕ → ℤ) : Prop := ∀ i, f i = 0 ∨ f i = 1

/-- Source: initial bits 0 and 1, total height -1, heights ≥ -1 on [1,2L]. -/
def SrcP (L : ℕ) (a b : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ b 0 = 1 ∧ Bits a ∧ Bits b ∧ H L a b (2 * L) = -1 ∧
  ∀ k, 1 ≤ k → k ≤ 2 * L → -1 ≤ H L a b k

/-- Target: initial bits 1 and 0, total height 2, the two lower bounds. -/
def TgtP (L : ℕ) (a b : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ b 0 = 0 ∧ Bits a ∧ Bits b ∧ H L a b (2 * L) = 2 ∧
  (∀ k, 1 ≤ k → k ≤ L → 1 ≤ H L a b k) ∧
  (∀ k, L < k → k ≤ 2 * L → 2 ≤ H L a b k)

/-- The exchange is involutive. -/
theorem ex_ex (a b : ℕ → ℤ) : ex (ex a b).1 (ex a b).2 = (a, b) := by
  simp [ex]

theorem bits_upd {f g : ℕ → ℤ} (hf : Bits f) (hg : Bits g) :
    Bits (Function.update f 0 (g 0)) := by
  intro i
  by_cases h : i = 0
  · subst h; simpa using hg 0
  · simpa [Function.update_apply, h] using hf i

/-- For `k < 2L`, `k % L = 0` iff `k = 0` or `k = L`. -/
theorem mod_cases {L k : ℕ} (_hL : 0 < L) (hk : k < 2 * L) (h : k % L = 0) :
    k = 0 ∨ k = L := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have : m < 2 := by nlinarith
  interval_cases m <;> simp

/-- Exact height change under the exchange. -/
theorem H_ex {L : ℕ} (hL : 0 < L) (a b : ℕ → ℤ) :
    ∀ k, k ≤ 2 * L → H L (ex a b).1 (ex a b).2 k =
      H L a b k + (if 1 ≤ k then 2 * (b 0 - a 0) else 0)
        + (if L < k then (b 0 - a 0) else 0) := by
  intro k
  induction k with
  | zero => intro _; simp [H]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have step : (ex a b).1 (k % L) - (ex a b).2 k =
        (a (k % L) - b k) + (if k = 0 then 2 * (b 0 - a 0) else 0)
          + (if k = L then b 0 - a 0 else 0) := by
      by_cases h0 : k = 0
      · subst h0; simp [ex, hL.ne]; linarith
      · by_cases h1 : k = L
        · subst h1; simp [ex, hL.ne']
        · have hm : k % L ≠ 0 := fun h => by
            rcases mod_cases hL (by omega) h with h | h <;> contradiction
          simp [ex, hm, h0, h1]
    simp only [H, Finset.sum_range_succ] at ih ⊢
    rw [ih, step]
    split_ifs <;> omega

theorem src_tgt {L : ℕ} (hL : 0 < L) {a b : ℕ → ℤ} (h : SrcP L a b) :
    TgtP L (ex a b).1 (ex a b).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have E := H_ex hL a b
  refine ⟨by simp [ex, h2], by simp [ex, h1], bits_upd h3 h4, bits_upd h4 h3,
    ?_, ?_, ?_⟩
  · have := E (2 * L) le_rfl
    split_ifs at this <;> omega
  · intro k hk1 hk2
    have := E k (by omega)
    have := h6 k hk1 (by omega)
    split_ifs at * <;> omega
  · intro k hk1 hk2
    have := E k hk2
    have := h6 k (by omega) hk2
    split_ifs at * <;> omega

theorem tgt_src {L : ℕ} (hL : 0 < L) {a b : ℕ → ℤ} (h : TgtP L a b) :
    SrcP L (ex a b).1 (ex a b).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have E := H_ex hL a b
  refine ⟨by simp [ex, h2], by simp [ex, h1], bits_upd h3 h4, bits_upd h4 h3,
    ?_, ?_⟩
  · have := E (2 * L) le_rfl
    split_ifs at this <;> omega
  · intro k hk1 hk2
    have := E k hk2
    by_cases hkL : k ≤ L
    · have := h6 k hk1 hkL
      split_ifs at * <;> omega
    · have := h7 k (by omega) hk2
      split_ifs at * <;> omega

/-- The rooted exchange as an `Equiv` between source and target subtypes. -/
def exEquiv {L : ℕ} (hL : 0 < L) :
    {x : (ℕ → ℤ) × (ℕ → ℤ) // SrcP L x.1 x.2} ≃
    {x : (ℕ → ℤ) × (ℕ → ℤ) // TgtP L x.1 x.2} where
  toFun x := ⟨ex x.1.1 x.1.2, src_tgt hL x.2⟩
  invFun y := ⟨ex y.1.1 y.1.2, tgt_src hL y.2⟩
  left_inv x := Subtype.ext (by simp [ex_ex])
  right_inv y := Subtype.ext (by simp [ex_ex])

end Rooted

#print axioms Rooted.exEquiv
namespace Rooted

/-- Sum of `update f 0 v` over `range M`, for `M > 0`. -/
theorem sum_upd (f : ℕ → ℤ) (v : ℤ) (M : ℕ) (hM : 0 < M) :
    ∑ i ∈ range M, Function.update f 0 v i = ∑ i ∈ range M, f i + v - f 0 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_range_succ, sum_range_succ, ih, Function.update_of_ne (by omega)]
    ring

/-- Source words with zero tails and prescribed bit sums. -/
def SrcW (m n : ℕ) (a b : ℕ → ℤ) : Prop :=
  SrcP (m + n + 1) a b ∧ (∀ i, m + n + 1 ≤ i → a i = 0) ∧
  (∀ i, 2 * (m + n + 1) ≤ i → b i = 0) ∧
  ∑ i ∈ range (m + n + 1), a i = n ∧
  ∑ i ∈ range (2 * (m + n + 1)), b i = 2 * n + 1

/-- Target words with zero tails and prescribed bit sums. -/
def TgtW (m n : ℕ) (a b : ℕ → ℤ) : Prop :=
  TgtP (m + n + 1) a b ∧ (∀ i, m + n + 1 ≤ i → a i = 0) ∧
  (∀ i, 2 * (m + n + 1) ≤ i → b i = 0) ∧
  ∑ i ∈ range (m + n + 1), a i = n + 1 ∧
  ∑ i ∈ range (2 * (m + n + 1)), b i = 2 * n

theorem srcW_tgtW {m n : ℕ} {a b : ℕ → ℤ} (h : SrcW m n a b) :
    TgtW m n (ex a b).1 (ex a b).2 := by
  obtain ⟨hs, ha, hb, sa, sb⟩ := h
  have h1 := hs.1
  have h2 := hs.2.1
  refine ⟨src_tgt (by omega) hs, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [ex]
    rw [Function.update_of_ne (by omega)]
    exact ha i hi
  · intro i hi
    simp only [ex]
    rw [Function.update_of_ne (by omega)]
    exact hb i hi
  · simp only [ex]
    rw [sum_upd _ _ (m + n + 1) (by omega), sa, h2, h1]
    ring
  · simp only [ex]
    rw [sum_upd _ _ (2 * (m + n + 1)) (by omega), sb, h1, h2]
    ring

theorem tgtW_srcW {m n : ℕ} {a b : ℕ → ℤ} (h : TgtW m n a b) :
    SrcW m n (ex a b).1 (ex a b).2 := by
  obtain ⟨hs, ha, hb, sa, sb⟩ := h
  have h1 := hs.1
  have h2 := hs.2.1
  refine ⟨tgt_src (by omega) hs, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [ex]
    rw [Function.update_of_ne (by omega)]
    exact ha i hi
  · intro i hi
    simp only [ex]
    rw [Function.update_of_ne (by omega)]
    exact hb i hi
  · simp only [ex]
    rw [sum_upd _ _ (m + n + 1) (by omega), sa, h2, h1]
    ring
  · simp only [ex]
    rw [sum_upd _ _ (2 * (m + n + 1)) (by omega), sb, h1, h2]
    ring

/-- Equivalence of the word-level source and target subtypes. -/
def exEquivW (m n : ℕ) :
    {x : (ℕ → ℤ) × (ℕ → ℤ) // SrcW m n x.1 x.2} ≃
    {x : (ℕ → ℤ) × (ℕ → ℤ) // TgtW m n x.1 x.2} where
  toFun x := ⟨ex x.1.1 x.1.2, srcW_tgtW x.2⟩
  invFun y := ⟨ex y.1.1 y.1.2, tgtW_srcW y.2⟩
  left_inv x := Subtype.ext (by simp [ex_ex])
  right_inv y := Subtype.ext (by simp [ex_ex])

end Rooted

#print axioms Rooted.exEquivW
