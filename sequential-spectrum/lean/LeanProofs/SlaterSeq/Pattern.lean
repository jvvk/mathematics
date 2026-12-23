/-
The random set behind Lemma 3.1: every integer of a long interval is chosen independently with probability
`1 / q²`, and with positive probability all counts of patterns with at most four entries are within `q ^ 11`
of their means.
-/
import LeanProofs.SlaterSeq.Random
import LeanProofs.SlaterSeq.Edges

namespace SlaterSeq

open Finset Classical

/-- The integers used for the random set. -/
noncomputable def base (N : ℤ) : Finset ℤ := Icc (-(5 * N)) (5 * N)

/-- One of `q ^ 2` colours for each integer. -/
abbrev Colour (N : ℤ) (q : ℕ) : Type := base N → Fin (q ^ 2)

/-- The chosen integers: those of colour `0`. -/
noncomputable def chosen {N : ℤ} {q : ℕ} (ω : Colour N q) : Finset ℤ :=
  (univ.filter fun i ↦ (ω i : ℕ) = 0).image (↑)

lemma mem_chosen {N : ℤ} {q : ℕ} {ω : Colour N q} {i : ℤ} (hi : i ∈ base N) :
    i ∈ chosen ω ↔ (ω ⟨i, hi⟩ : ℕ) = 0 := by
  simp [chosen, hi]

/-- The number of `i ∈ I` such that all entries `φ i` are chosen. -/
noncomputable def cnt {N : ℤ} {q : ℕ} (I : Finset ℤ) (φ : ℤ → Finset ℤ) (ω : Colour N q) : ℕ :=
  #(I.filter fun i ↦ φ i ⊆ chosen ω)

/-- The number of colourings for which `m` given integers are chosen. -/
lemma card_colour {N : ℤ} {q m : ℕ} (hq : 0 < q) (s : Finset ℤ) (hs : s ⊆ base N) (hm : #s = m) :
    (#{ω : Colour N q | s ⊆ chosen ω} : ℝ) = 1 / (q : ℝ) ^ (2 * m) * Fintype.card (Colour N q) := by
  have hz : 0 < q ^ 2 := by positivity
  have h1 : ({ω : Colour N q | s ⊆ chosen ω} : Finset (Colour N q)) =
      Fintype.piFinset fun i : base N ↦ if (i : ℤ) ∈ s then {(⟨0, hz⟩ : Fin (q ^ 2))} else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : (i : ℤ) ∈ s
      · rw [ite_eq_left hi, mem_singleton]
        exact Fin.ext ((mem_chosen i.2).1 (h hi))
      · rw [ite_eq_right hi]; exact mem_univ _
    · intro h i hi
      have h2 := h ⟨i, hs hi⟩
      rw [ite_eq_left (by exact hi), mem_singleton] at h2
      rw [mem_chosen (hs hi), h2]
  have h3 : ∀ i : base N, #(if (i : ℤ) ∈ s then {(⟨0, hz⟩ : Fin (q ^ 2))} else univ) =
      if (i : ℤ) ∈ s then 1 else q ^ 2 := fun i ↦ by split_ifs <;> simp
  have h4 : #(univ.filter fun i : base N ↦ (i : ℤ) ∈ s) = m := by
    rw [← hm, ← card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hs h, h⟩⟩
  have h5 : m ≤ Fintype.card (base N) := by
    rw [← h4]; exact card_le_univ _
  have h6 : #(univ.filter fun i : base N ↦ ¬(i : ℤ) ∈ s) = Fintype.card (base N) - m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (base N))) (fun i ↦ (i : ℤ) ∈ s)
    rw [h4, card_univ] at this
    omega
  rw [h1, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ h3 i, prod_ite, prod_const_one, one_mul,
    prod_const, h6, Fintype.card_fun, Fintype.card_fin]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← pow_mul, ← pow_mul, one_div, eq_inv_mul_iff_mul_eq₀ (by positivity), ← pow_add]
  congr 1; omega

/-- **One count.** If every `φ i` has exactly `m` entries and every integer is an entry of at most `4` of
them, the count of the pattern deviates from `|I| / q ^ (2 m)` with very small probability. -/
lemma card_cnt_dev {N : ℤ} {q m : ℕ} (hN : N = 200 * (q : ℤ) ^ 20) (hq : 1 ≤ q)
    (I : Finset ℤ) (φ : ℤ → Finset ℤ) (h1 : ∀ i ∈ I, φ i ⊆ base N) (h2 : ∀ i ∈ I, #(φ i) = m)
    (h3 : ∀ v, #(I.filter fun i ↦ v ∈ φ i) ≤ 4) :
    (#{ω : Colour N q | (q : ℝ) ^ 11 ≤ |(cnt I φ ω : ℝ) - #I / (q : ℝ) ^ (2 * m)|} : ℝ) ≤
      2 * Real.exp (-((q : ℝ) ^ 2 / 70000)) * Fintype.card (Colour N q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hz : 0 < q ^ 2 := by positivity
  haveI : ∀ _ : base N, Nonempty (Fin (q ^ 2)) := fun _ ↦ ⟨⟨0, hz⟩⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hcard : (Fintype.card (base N) : ℤ) = 10 * N + 1 := by
    rw [Fintype.card_coe, base, Int.card_Icc]; omega
  have hcard' : (Fintype.card (base N) : ℝ) = 2000 * (q : ℝ) ^ 20 + 1 := by
    have : (Fintype.card (base N) : ℤ) = 2000 * (q : ℤ) ^ 20 + 1 := by rw [hcard, hN]; ring
    exact_mod_cast this
  have hdiff : ∀ (ω : Colour N q) i a, |(cnt I φ (Function.update ω i a) : ℝ) - cnt I φ ω| ≤ 4 := by
    have key : ∀ (ω : Colour N q) i a, cnt I φ (Function.update ω i a) ≤ cnt I φ ω + 4 := by
      intro ω i a
      have hsub : (I.filter fun j ↦ φ j ⊆ chosen (Function.update ω i a)) ⊆
          (I.filter fun j ↦ φ j ⊆ chosen ω) ∪ I.filter fun j ↦ (i : ℤ) ∈ φ j := by
        intro j hj
        rw [mem_filter] at hj
        by_cases hi : (i : ℤ) ∈ φ j
        · exact mem_union_right _ (mem_filter.2 ⟨hj.1, hi⟩)
        · refine mem_union_left _ (mem_filter.2 ⟨hj.1, fun v hv ↦ ?_⟩)
          have hv' := h1 j hj.1 hv
          have h4 := (mem_chosen hv').1 (hj.2 hv)
          rw [Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact hv))] at h4
          exact (mem_chosen hv').2 h4
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (h3 _) _))
    intro ω i a
    have h4 := key ω i a
    have h5 := key (Function.update ω i a) i (ω i)
    rw [Function.update_idem, Function.update_eq_self] at h5
    have h4' : (cnt I φ (Function.update ω i a) : ℝ) ≤ cnt I φ ω + 4 := by exact_mod_cast h4
    have h5' : (cnt I φ ω : ℝ) ≤ cnt I φ (Function.update ω i a) + 4 := by exact_mod_cast h5
    rw [abs_le]; constructor <;> linarith
  have hmean : ∑ ω : Colour N q, (cnt I φ ω : ℝ) =
      #I / (q : ℝ) ^ (2 * m) * Fintype.card (Colour N q) := by
    have h4 : ∀ ω : Colour N q, (cnt I φ ω : ℝ) = ∑ i ∈ I, if φ i ⊆ chosen ω then 1 else 0 := fun ω ↦ by
      rw [cnt, card_filter]; push_cast; rfl
    rw [sum_congr rfl fun ω _ ↦ h4 ω, sum_comm]
    have h5 : ∀ i ∈ I, ∑ ω : Colour N q, (if φ i ⊆ chosen ω then (1 : ℝ) else 0) =
        1 / (q : ℝ) ^ (2 * m) * Fintype.card (Colour N q) := fun i hi ↦ by
      rw [← card_colour hq (φ i) (h1 i hi) (h2 i hi), sum_boole]
    rw [sum_congr rfl h5, sum_const, nsmul_eq_mul]
    ring
  refine (card_deviation_le (c := 4) (t := (q : ℝ) ^ 11) (by norm_num) (by positivity)
    (by have : (0 : ℤ) < Fintype.card (base N) := by rw [hcard]; omega
        exact_mod_cast this) (fun ω ↦ (cnt I φ ω : ℝ)) _ hdiff hmean).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (by norm_num)) (Nat.cast_nonneg _)
  rw [hcard', div_le_div_iff₀ (by norm_num) (by positivity)]
  have h6 : (1 : ℝ) ≤ (q : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast hq)
  nlinarith [pow_pos hq0 2, pow_pos hq0 22]

end SlaterSeq
