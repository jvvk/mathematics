/-
The probabilistic core of Lemma 6.1, for a general product of independent uniform choices: many unlikely
choices `z` in rows, each of which is allowed only if another row `t z` takes a value in a set of
proportion at most `1/2`. The rows are divided into two parts, and one part is chosen first.
-/
import Mathlib

namespace SlaterSeq

open Finset Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quarter of all sets contain `a` and not `b`. -/
lemma four_mul_card_sep {a b : ι} (hab : a ≠ b) :
    4 * #{D : Finset ι | a ∈ D ∧ b ∉ D} = 2 ^ Fintype.card ι := by
  have h1 : ({D : Finset ι | a ∈ D ∧ b ∉ D} : Finset (Finset ι)) =
      (univ \ {a, b} : Finset ι).powerset.image (insert a) := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨D.erase a, fun x hx ↦ ?_, insert_erase h1⟩
      obtain ⟨h3, h4⟩ := mem_erase.1 hx
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨h3, fun h ↦ h2 (h ▸ h4)⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨mem_insert_self _ _, fun h ↦ ?_⟩
      rcases mem_insert.1 h with h | h
      · exact hab h.symm
      · have := hs h; simp at this
  have h2 : #((univ \ {a, b} : Finset ι).powerset.image (insert a)) = 2 ^ (Fintype.card ι - 2) := by
    rw [card_image_of_injOn, card_powerset, card_sdiff_of_subset (subset_univ _), card_univ,
      card_pair hab]
    intro s hs s' hs' he
    have n1 : ∀ s ∈ (univ \ {a, b} : Finset ι).powerset, a ∉ s := fun s hs h ↦ by
      have := mem_powerset.1 hs h; simp at this
    rw [← erase_insert (n1 s hs), ← erase_insert (n1 s' hs')]
    rw [he]
  have h3 : 2 ≤ Fintype.card ι := by
    rw [← card_univ, ← card_pair hab]; exact card_le_card (subset_univ _)
  rw [h1, h2, show 4 = 2 ^ 2 by norm_num, ← pow_add]
  congr 1; omega

/-- Some division of the rows separates a quarter of the weight. -/
lemma exists_split {Z : Type*} (P : Finset Z) (d t : Z → ι) (hdt : ∀ z ∈ P, d z ≠ t z)
    (w : Z → ℝ) :
    ∃ D : Finset ι, (∑ z ∈ P, w z) / 4 ≤ ∑ z ∈ P.filter fun z ↦ d z ∈ D ∧ t z ∉ D, w z := by
  by_contra! hcon
  have h1 : ∑ D : Finset ι, ∑ z ∈ P.filter (fun z ↦ d z ∈ D ∧ t z ∉ D), w z <
      ∑ _D : Finset ι, (∑ z ∈ P, w z) / 4 := sum_lt_sum_of_nonempty univ_nonempty fun D _ ↦ hcon D
  have h2 : ∑ D : Finset ι, ∑ z ∈ P.filter (fun z ↦ d z ∈ D ∧ t z ∉ D), w z =
      ∑ z ∈ P, 2 ^ Fintype.card ι / 4 * w z := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z hz ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have := four_mul_card_sep (hdt z hz)
    have h : (4 : ℝ) * #{D : Finset ι | d z ∈ D ∧ t z ∉ D} = 2 ^ Fintype.card ι := by
      exact_mod_cast this
    linarith
  rw [h2, ← mul_sum, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

variable {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]

/-- Mixing two outcomes along `D`. -/
def mix (D : Finset ι) (ω ω' : ∀ i, R i) : ∀ i, R i := fun i ↦ if i ∈ D then ω i else ω' i

omit [∀ i, Nonempty (R i)] in
lemma card_mix (D : Finset ι) (E : (∀ i, R i) → Prop) :
    Fintype.card (∀ i, R i) * #{ω | E ω} = ∑ ω', #{ω | E (mix D ω ω')} := by
  have h1 : ∑ ω', #{ω | E (mix D ω ω')} =
      #{p : (∀ i, R i) × (∀ i, R i) | E (mix D p.2 p.1)} := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  have h2 : #{p : (∀ i, R i) × (∀ i, R i) | E (mix D p.2 p.1)} =
      #{p : (∀ i, R i) × (∀ i, R i) | E p.2} := by
    refine card_nbij' (fun p ↦ (mix D p.1 p.2, mix D p.2 p.1))
      (fun p ↦ (mix D p.1 p.2, mix D p.2 p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p hp
      have e : mix D (mix D p.2 p.1) (mix D p.1 p.2) = p.2 := by
        funext i; simp only [mix]; split_ifs <;> rfl
      simpa [e] using hp
    · intro p _
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        simp only [mix] <;> split_ifs <;> rfl
    · intro p _
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        simp only [mix] <;> split_ifs <;> rfl
  have h3 : #{p : (∀ i, R i) × (∀ i, R i) | E p.2} = Fintype.card (∀ i, R i) * #{ω | E ω} := by
    rw [← card_univ, ← card_product]
    congr 1; ext p; simp
  rw [h1, h2, h3]

/-- Every chosen `z ∈ P` has a target row with a value in `Dev`. -/
def Blocked (P : Finset (Σ i, R i)) (t : (Σ i, R i) → ι) (Dev : ∀ i, R i → Prop)
    (ω : ∀ i, R i) : Prop := ∀ z ∈ P, ω z.1 = z.2 → Dev (t z) (ω (t z))

/-- **The splitting bound.** -/
theorem card_blocked_le (P : Finset (Σ i, R i)) (t : (Σ i, R i) → ι) (Dev : ∀ i, R i → Prop)
    (hdt : ∀ z ∈ P, z.1 ≠ t z) (hDev : ∀ z ∈ P, 2 * #{a | Dev (t z) a} ≤ Fintype.card (R (t z)))
    {B Wt : ℝ} (hB : 0 ≤ B) (hWt : Wt ≤ ∑ z ∈ P, (1 : ℝ) / Fintype.card (R z.1))
    (hj : ∀ j, ∑ z ∈ P.filter (fun z ↦ t z = j), (1 : ℝ) / Fintype.card (R z.1) ≤ B) :
    (#{ω : ∀ i, R i | Blocked P t Dev ω} : ℝ) ≤
      Real.exp (-(Wt / (8 * (1 + B)))) * Fintype.card (∀ i, R i) := by
  set wt : (Σ i, R i) → ℝ := fun z ↦ (1 : ℝ) / Fintype.card (R z.1) with hwt
  have hcard : ∀ i, (0 : ℝ) < Fintype.card (R i) := fun i ↦ by exact_mod_cast Fintype.card_pos
  have hwt0 : ∀ z, 0 ≤ wt z := fun z ↦ by simp only [hwt]; positivity
  obtain ⟨D, hD⟩ := exists_split P (fun z ↦ z.1) t hdt wt
  set P' := P.filter fun z ↦ z.1 ∈ D ∧ t z ∉ D with hP'
  set Ω : ℝ := (Fintype.card (∀ i, R i) : ℝ) with hΩ
  have hΩ0 : 0 < Ω := by rw [hΩ]; exact_mod_cast Fintype.card_pos
  let V : ι → ℝ := fun j ↦ ∑ z ∈ P'.filter fun z ↦ t z = j, wt z
  have hV0 : ∀ j, 0 ≤ V j := fun j ↦ sum_nonneg fun z _ ↦ hwt0 z
  have hVB : ∀ j, V j ≤ B := fun j ↦ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (filter_subset _ _)) fun z _ _ ↦ hwt0 z).trans (hj j)
  have hVs : ∑ j, V j = ∑ z ∈ P', wt z := sum_fiberwise _ _ _
  let φ : ∀ j, R j → ℝ := fun j r ↦ if Dev j r then 1 else Real.exp (-V j)
  -- the part `D` after the other part
  have step : ∀ ω' : ∀ i, R i,
      (#{ω : ∀ i, R i | Blocked P t Dev (mix D ω ω')} : ℝ) ≤
        (∏ j, φ j (ω' j)) * Ω := by
    intro ω'
    let Bd : ∀ i, Finset (R i) := fun i ↦
      {r | (⟨i, r⟩ : Σ i, R i) ∈ P' ∧ ¬Dev (t ⟨i, r⟩) (ω' (t ⟨i, r⟩))}
    have hsub : ({ω : ∀ i, R i | Blocked P t Dev (mix D ω ω')} : Finset _) ⊆ Fintype.piFinset fun i ↦ (Bd i)ᶜ := by
      intro ω hω
      have h1 := (mem_filter.1 hω).2
      refine Fintype.mem_piFinset.2 fun i ↦ ?_
      rw [mem_compl]
      intro hi
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 h2
      have h7 := h1 _ h4 (by simp only [mix]; rw [ite_eq_left h5])
      simp only [mix] at h7
      rw [ite_eq_right h6] at h7
      exact h3 h7
    have h1 : (#(Fintype.piFinset fun i ↦ (Bd i)ᶜ) : ℝ) ≤
        ∏ i, Real.exp (-((#(Bd i) : ℝ) / Fintype.card (R i))) * Fintype.card (R i) := by
      rw [Fintype.card_piFinset]
      push_cast
      refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
      have h2 := Real.add_one_le_exp (-((#(Bd i) : ℝ) / Fintype.card (R i)))
      calc _ = (-((#(Bd i) : ℝ) / Fintype.card (R i)) + 1) * Fintype.card (R i) := by
            have := (hcard i).ne'
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (hcard i).le
    refine (Nat.cast_le.2 (card_le_card hsub)).trans (h1.trans (le_of_eq ?_))
    rw [prod_mul_distrib, ← Real.exp_sum, hΩ, Fintype.card_pi]
    push_cast
    congr 1
    have h3 : ∏ j, φ j (ω' j) = Real.exp (∑ j, if Dev j (ω' j) then 0 else -V j) := by
      rw [Real.exp_sum]
      refine prod_congr rfl fun j _ ↦ ?_
      simp only [φ]
      split_ifs <;> simp
    rw [h3]
    congr 1
    have h4 : ∑ i, (#(Bd i) : ℝ) / Fintype.card (R i) =
        ∑ z ∈ P'.filter fun z ↦ ¬Dev (t z) (ω' (t z)), wt z := by
      have h5 : P'.filter (fun z ↦ ¬Dev (t z) (ω' (t z))) = univ.sigma Bd := by
        ext ⟨i, r⟩
        simp only [mem_filter, mem_sigma, mem_univ, true_and, Bd]
      rw [h5, sum_sigma]
      refine sum_congr rfl fun i _ ↦ ?_
      have h6 : ∑ r ∈ Bd i, wt ⟨i, r⟩ = #(Bd i) • ((1 : ℝ) / Fintype.card (R i)) := by
        rw [← sum_const]
      rw [h6, nsmul_eq_mul, mul_one_div]
    rw [sum_neg_distrib, h4, ← sum_fiberwise _ t wt, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with h6
    · rw [neg_eq_zero]
      refine sum_eq_zero fun z hz ↦ ?_
      obtain ⟨h7, h8⟩ := mem_filter.1 hz
      exact absurd (h8 ▸ h6) (mem_filter.1 h7).2
    · simp only [V, neg_inj]
      congr 1
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h7, -⟩, h8⟩; exact ⟨h7, h8⟩
      · rintro ⟨h7, h8⟩; exact ⟨⟨h7, by rw [h8]; exact h6⟩, h8⟩
  -- average over the other part
  have hφ : ∀ j, ∑ r, φ j r ≤ Real.exp (-(V j / (2 * (1 + B)))) * Fintype.card (R j) := by
    intro j
    by_cases hj0 : (P'.filter fun z ↦ t z = j).Nonempty
    · obtain ⟨z, hz⟩ := hj0
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      have h3 := hDev z (mem_filter.1 h1).1
      rw [h2] at h3
      have h4 : (2 : ℝ) * #{a | Dev j a} ≤ Fintype.card (R j) := by exact_mod_cast h3
      have h5 : (#{a | Dev j a} : ℝ) + #{a | ¬Dev j a} = Fintype.card (R j) := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (R j))) (Dev j)
        rw [card_univ] at this
        exact_mod_cast this
      have h6 : ∑ r, φ j r = #{a | Dev j a} + #{a | ¬Dev j a} * Real.exp (-V j) := by
        simp only [φ]
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hB1 : 0 < 1 + B := by linarith
      have h7 : V j / (1 + B) ≤ 1 - Real.exp (-V j) := by
        have h8 := Real.add_one_le_exp (V j)
        have h9 : Real.exp (-V j) ≤ 1 / (1 + V j) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith [hV0 j]) (by linarith)
        have h10 : V j / (1 + B) ≤ V j / (1 + V j) := by
          have := hV0 j
          gcongr
          exact hVB j
        have h11 : V j / (1 + V j) = 1 - 1 / (1 + V j) := by
          have : (1 + V j) ≠ 0 := by linarith [hV0 j]
          field_simp; ring
        linarith
      have h12 := Real.add_one_le_exp (-(V j / (2 * (1 + B))))
      have h13 : V j / (2 * (1 + B)) = V j / (1 + B) / 2 := by field_simp
      have h14 := mul_le_mul_of_nonneg_right h12 (hcard j).le
      rw [h6]
      refine le_trans ?_ h14
      rw [h13]
      have h15 : 0 ≤ 1 - Real.exp (-V j) := le_trans (div_nonneg (hV0 j) hB1.le) h7
      nlinarith [mul_le_mul_of_nonneg_right h7 (hcard j).le]
    · have h1 : V j = 0 := by
        simp only [V]; rw [not_nonempty_iff_eq_empty.1 hj0, sum_empty]
      have h2 : ∀ r, φ j r = 1 := fun r ↦ by simp only [φ, h1]; simp
      simp [h1, h2]
  have hmain : Ω * (#{ω : ∀ i, R i | Blocked P t Dev ω} : ℝ) ≤
      Ω * (Real.exp (-(Wt / (8 * (1 + B)))) * Ω) := by
    have h1 := card_mix D (Blocked P t Dev)
    have h2 : Ω * (#{ω : ∀ i, R i | Blocked P t Dev ω} : ℝ) =
        ∑ ω' : ∀ i, R i, (#{ω : ∀ i, R i | Blocked P t Dev (mix D ω ω')} : ℝ) := by
      rw [hΩ]; exact_mod_cast h1
    rw [h2]
    refine (sum_le_sum fun ω' _ ↦ step ω').trans ?_
    rw [← sum_mul, mul_comm Ω]
    have h3 : ∑ ω' : ∀ i, R i, ∏ j, φ j (ω' j) = ∏ j, ∑ r, φ j r := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [h3]
    gcongr
    calc ∏ j, ∑ r, φ j r ≤ ∏ j, Real.exp (-(V j / (2 * (1 + B)))) * Fintype.card (R j) := by
          refine prod_le_prod₀ (fun j _ ↦ sum_nonneg fun r _ ↦ ?_) fun j _ ↦ hφ j
          simp only [φ]; split_ifs
          · exact zero_le_one
          · exact (Real.exp_pos _).le
      _ = Real.exp (-((∑ z ∈ P', wt z) / (2 * (1 + B)))) * Ω := by
          rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← sum_div, hVs, hΩ,
            Fintype.card_pi]
          push_cast; rfl
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hΩ0.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : Wt ≤ 4 * ∑ z ∈ P', wt z := by linarith
          nlinarith
  exact le_of_mul_le_mul_left hmain hΩ0

end SlaterSeq
