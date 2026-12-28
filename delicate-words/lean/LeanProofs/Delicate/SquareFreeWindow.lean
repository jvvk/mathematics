/-
# The cost of a window

Over any 300 consecutive cuts the near part of the cost is below 28; the rest, summed over all
windows, is below `0.56 n`. Marked places are also rare. So some pair of windows is cheap on both sides.
-/
import LeanProofs.Delicate.SquareFreeCut
import LeanProofs.Delicate.SquareFreeHuge

namespace Delicate.Ternary

open Finset

/-- Least match length used for prefixes of length `t`. -/
def base (t : ℕ) : ℕ := max 1 (47 - t)

/-- Bound for the near part of the cost of a window of 300 cuts. -/
def nearBound : ℚ := ∑ t ∈ Ico 1 142, drop' t * (300 * ((t - 46 : ℕ) : ℚ) +
  ∑ j ∈ range 5, (300 / (2 ^ j * base t : ℕ) + 2 : ℚ))

/-- Bound for the far part, per letter of the word. -/
def farBound : ℚ := ∑ t ∈ Ico 1 142, drop' t * (300 * (2 / (32 * base t : ℕ) : ℚ))

theorem nearBound_lt : nearBound < 28 := by
  unfold nearBound drop' share base H
  decide +kernel

theorem farBound_lt : farBound < 56 / 100 := by
  unfold farBound drop' share base H
  decide +kernel

/-- Counting in dyadic bands. -/
theorem dyadic_count {β : Type*} (P : Finset β) (m : β → ℕ) (B K : ℕ) (hB : 1 ≤ B)
    (hm : ∀ u ∈ P, B ≤ m u)
    (h : ∀ j, ((P.filter fun u => B * 2 ^ j ≤ m u ∧ m u < 2 * (B * 2 ^ j)).card) * (B * 2 ^ j) ≤ K) :
    P.card * B ≤ 2 * K := by
  classical
  -- after `J` bands the uncounted elements have `m` at least `B * 2 ^ J`
  have key : ∀ J, (((P.filter fun u => m u < B * 2 ^ J).card : ℚ)) * B ≤ (2 - 2 / 2 ^ J) * K := by
    intro J
    induction J with
    | zero =>
      rw [filter_eq_empty_iff.2 (fun u hu => by have := hm u hu; simp; omega)]
      simp
    | succ J ih =>
      have hsplit : (P.filter fun u => m u < B * 2 ^ (J + 1)) ⊆
          (P.filter fun u => m u < B * 2 ^ J) ∪
          P.filter fun u => B * 2 ^ J ≤ m u ∧ m u < 2 * (B * 2 ^ J) := by
        intro u hu
        obtain ⟨h1, h2⟩ := mem_filter.1 hu
        rw [pow_succ] at h2
        by_cases h3 : m u < B * 2 ^ J
        · exact mem_union_left _ (mem_filter.2 ⟨h1, h3⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨h1, by omega, by linarith⟩)
      have h1 : ((P.filter fun u => m u < B * 2 ^ (J + 1)).card : ℚ) ≤
          (P.filter fun u => m u < B * 2 ^ J).card +
          (P.filter fun u => B * 2 ^ J ≤ m u ∧ m u < 2 * (B * 2 ^ J)).card := by
        exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
      have h2 : ((P.filter fun u => B * 2 ^ J ≤ m u ∧ m u < 2 * (B * 2 ^ J)).card : ℚ) *
          (B * 2 ^ J) ≤ K := by exact_mod_cast h J
      have h3 : (0 : ℚ) < 2 ^ J := by positivity
      have h4 : ((P.filter fun u => B * 2 ^ J ≤ m u ∧ m u < 2 * (B * 2 ^ J)).card : ℚ) * B ≤
          K / 2 ^ J := by
        rw [le_div_iff₀ h3]; linarith
      have h5 : (0 : ℚ) ≤ B := by positivity
      calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 h5
        _ ≤ (2 - 2 / 2 ^ J) * K + K / 2 ^ J := by rw [add_mul]; exact add_le_add ih h4
        _ = _ := by rw [pow_succ]; field_simp; ring
  obtain ⟨J, hJ⟩ : ∃ J, ∀ u ∈ P, m u < B * 2 ^ J := by
    refine ⟨P.sup m, fun u hu => ?_⟩
    have h1 : m u ≤ P.sup m := le_sup hu
    have h2 : P.sup m < 2 ^ P.sup m := Nat.lt_two_pow_self
    nlinarith
  have := key J
  rw [filter_true_of_mem hJ] at this
  have h1 : (0 : ℚ) ≤ 2 / 2 ^ J * K := by positivity
  have h2 : (P.card : ℚ) * B ≤ 2 * K := by linarith
  exact_mod_cast h2

section
variable {x : Word}

open Classical in
/-- Threats with matches of length at least `32 * base t`. -/
noncomputable def farThreats (x : Word) (t i : ℕ) : Finset ℕ :=
  (threats x t i).filter fun p => 32 * base t ≤ p - t

/-- The far part of the cost. -/
noncomputable def farCost (x : Word) (i : ℕ) : ℚ :=
  ∑ t ∈ Ico 1 142, drop' t * (farThreats x t i).card

set_option maxRecDepth 4000 in
open Classical in
/-- Near threats at one length `t` over a window. -/
theorem near_window (hx : SquareFree x) (t i₀ : ℕ) :
    ((∑ i ∈ range 300, ((threats x t (i₀ + i)).filter fun p => p - t < 32 * base t).card : ℕ) : ℚ) ≤
      300 * ((t - 46 : ℕ) : ℚ) + ∑ j ∈ range 5, (300 / (2 ^ j * base t : ℕ) + 2 : ℚ) := by
  have hb : 1 ≤ base t := le_max_left _ _
  -- pairs (centre, period) in band `j`
  set D : ℕ → Finset (ℕ × ℕ) := fun j => ((range 300).biUnion fun i =>
    ((threats x t (i₀ + i)).filter fun p => 2 ^ j * base t ≤ p - t ∧ p - t < 2 * (2 ^ j * base t)).image
      fun p => (i₀ + i - p, p))
  have hD : ∀ j, ((D j).card : ℚ) ≤ 300 / (2 ^ j * base t : ℕ) + 2 := by
    intro j
    have hB : 1 ≤ 2 ^ j * base t := Nat.mul_pos (by positivity) hb
    have := band_window (B := 2 ^ j * base t) (i₀ := i₀) (W := 300) (t := t) hx.sf hB (by norm_num)
      (D j) (by
        intro u hu
        obtain ⟨i, hi, hu⟩ := mem_biUnion.1 hu
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
        obtain ⟨hp, h1, h2⟩ := mem_filter.1 hp
        obtain ⟨h3, h4⟩ := mem_filter.1 hp
        rw [mem_Icc] at h3
        rw [mem_range] at hi
        exact ⟨h4, h1, h2, by simp only; omega, by simp only; omega⟩)
    have h' : ((D j).card : ℚ) * (2 ^ j * base t : ℕ) ≤ 300 + 2 * (2 ^ j * base t : ℕ) := by
      exact_mod_cast this
    have hpos : (0 : ℚ) < (2 ^ j * base t : ℕ) := by exact_mod_cast hB
    rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
    exact h'
  have hone : ∀ i ∈ range 300, ((threats x t (i₀ + i)).filter fun p => p - t < 32 * base t).card ≤
      (t - 46) + ∑ j ∈ range 5, ((threats x t (i₀ + i)).filter fun p =>
        2 ^ j * base t ≤ p - t ∧ p - t < 2 * (2 ^ j * base t)).card := by
    intro i _
    have hsub : (threats x t (i₀ + i)).filter (fun p => p - t < 32 * base t) ⊆
        Icc 47 t ∪ (range 5).biUnion fun j => (threats x t (i₀ + i)).filter fun p =>
          2 ^ j * base t ≤ p - t ∧ p - t < 2 * (2 ^ j * base t) := by
      intro p hp
      obtain ⟨hp0, h1⟩ := mem_filter.1 hp
      have h47 := (mem_Icc.1 (mem_filter.1 hp0).1).1
      by_cases hpt : p ≤ t
      · exact mem_union_left _ (mem_Icc.2 ⟨h47, hpt⟩)
      · refine mem_union_right _ ?_
        have hbp : base t ≤ p - t := by unfold base; omega
        simp only [mem_biUnion, mem_range, mem_filter]
        generalize base t = b at *
        generalize p - t = m at *
        rcases lt_or_ge m (2 * b) with c | c
        · exact ⟨0, by norm_num, hp0, by omega, by omega⟩
        rcases lt_or_ge m (4 * b) with c | c
        · exact ⟨1, by norm_num, hp0, by omega, by omega⟩
        rcases lt_or_ge m (8 * b) with c | c
        · exact ⟨2, by norm_num, hp0, by omega, by omega⟩
        rcases lt_or_ge m (16 * b) with c | c
        · exact ⟨3, by norm_num, hp0, by omega, by omega⟩
        · exact ⟨4, by norm_num, hp0, by omega, by omega⟩
    refine (card_le_card hsub).trans <| (card_union_le _ _).trans <| Nat.add_le_add ?_ card_biUnion_le
    rw [Nat.card_Icc]; omega
  have hsum : ∑ i ∈ range 300, ((threats x t (i₀ + i)).filter fun p => p - t < 32 * base t).card ≤
      300 * (t - 46) + ∑ j ∈ range 5, (D j).card := by
    refine (sum_le_sum hone).trans ?_
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_comm]
    refine Nat.add_le_add_left (sum_le_sum fun j _ => ?_) _
    rw [card_biUnion]
    · refine sum_le_sum fun i _ => ?_
      rw [card_image_of_injOn]
      intro p _ q _ h
      exact (Prod.mk.inj h).2
    · intro i _ i' _ hii
      simp only [disjoint_left, mem_image, not_exists, not_and]
      rintro _ ⟨p, hp, rfl⟩ q hq h
      have h1 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hp).1).1
      have h2 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hq).1).1
      obtain ⟨h3, h4⟩ := Prod.mk.inj h
      omega
  calc _ ≤ ((300 * (t - 46) + ∑ j ∈ range 5, (D j).card : ℕ) : ℚ) := by exact_mod_cast hsum
    _ ≤ _ := by
      push_cast
      refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
      have := hD j
      push_cast at this
      exact this

/-- **Cost of a window.** -/
theorem window_cost (hx : SquareFree x) (i₀ : ℕ) :
    ∑ i ∈ range 300, cost x (i₀ + i) ≤ 28 + ∑ i ∈ range 300, farCost x (i₀ + i) := by
  classical
  have hsplit : ∀ i, cost x i = (∑ t ∈ Ico 1 142, drop' t *
      ((threats x t i).filter fun p => p - t < 32 * base t).card) + farCost x i := by
    intro i
    rw [cost, farCost, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_add, farThreats]
    congr 1
    have := card_filter_add_card_filter_not (s := threats x t i) (fun p => p - t < 32 * base t)
    simp only [not_lt] at this
    exact_mod_cast this.symm
  simp_rw [hsplit]
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [sum_comm]
  refine le_trans ?_ nearBound_lt.le
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (drop'_nonneg t)
  have := near_window hx t i₀
  push_cast at this ⊢
  exact this

/-- **Total far cost.** -/
theorem total_far (hx : SquareFree x) :
    300 * ∑ i ∈ range x.length, farCost x i ≤ 56 / 100 * x.length := by
  classical
  have hone : ∀ t, ((∑ i ∈ range x.length, (farThreats x t i).card : ℕ) : ℚ) ≤
      2 / (32 * base t : ℕ) * x.length := by
    intro t
    have hb : 1 ≤ base t := le_max_left _ _
    set D := (range x.length).biUnion fun i => (farThreats x t i).image fun p => (i - p, p)
    have hcard : ∑ i ∈ range x.length, (farThreats x t i).card = D.card := by
      rw [card_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [card_image_of_injOn]
        intro p _ q _ h
        exact (Prod.mk.inj h).2
      · intro i _ i' _ hii
        simp only [disjoint_left, mem_image, not_exists, not_and]
        rintro _ ⟨p, hp, rfl⟩ q hq h
        have h1 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hp).1).1
        have h2 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hq).1).1
        obtain ⟨h3, h4⟩ := Prod.mk.inj h
        omega
    have hD : ∀ u ∈ D, Hit (at' x) x.length u.1 u.2 (u.2 - t) ∧ 32 * base t ≤ u.2 - t := by
      intro u hu
      obtain ⟨i, _, hu⟩ := mem_biUnion.1 hu
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
      obtain ⟨hp, h1⟩ := mem_filter.1 hp
      exact ⟨(mem_filter.1 hp).2, h1⟩
    have := dyadic_count D (fun u => u.2 - t) (32 * base t) x.length (by omega)
      (fun u hu => (hD u hu).2) (fun j => band_global (t := t) hx.sf (Nat.mul_pos (by omega) (by positivity)) _
        fun u hu => ⟨(hD u (mem_filter.1 hu).1).1, (mem_filter.1 hu).2.1, (mem_filter.1 hu).2.2⟩)
    rw [hcard]
    have hpos : (0 : ℚ) < (32 * base t : ℕ) := by exact_mod_cast (by omega : 0 < 32 * base t)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact_mod_cast this
  unfold farCost
  rw [sum_comm, mul_sum]
  calc _ ≤ ∑ t ∈ Ico 1 142, drop' t * (300 * (2 / (32 * base t : ℕ) : ℚ)) * x.length := by
        refine sum_le_sum fun t _ => ?_
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (hone t) (drop'_nonneg t)
        push_cast at this ⊢
        linarith
    _ = farBound * x.length := by rw [← sum_mul, farBound]
    _ ≤ _ := mul_le_mul_of_nonneg_right farBound_lt.le (by positivity)

end
end Delicate.Ternary
