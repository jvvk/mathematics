import Mathlib
import LeanProofs.Staircase.QChain

/-!
# The chunking count behind Proposition `prop:tube` (CF4a)

Fix a slope `s`, a tube radius `R`, chunk end times `t 0 = 0 ≤ t 1 ≤ ⋯`, waypoint sets `Y i ⊆ ℤ` with
`|y - (t i) s| ≤ e` for `y ∈ Y i`, and a band `B` with `B + e + (t (i+1) - t i)|s| ≤ R` and `e ≤ R`. If for every
`y ∈ Y i`, `y' ∈ Y (i+1)` at least `β (i+1)` words of length `t (i+1) - t i` go from `y` to `y'` while staying within
`B` of `y`, then the words of length `t i` from `0` that end at `y ∈ Y i` and stay in the tube
`|S_k - k s| ≤ R` number at least `∏_{0<j<i} #Y j · ∏_{1≤j≤i} β j`.
-/

open Finset Staircase.Reflection Staircase.QChain

namespace Staircase.ChunkTube

/-- The word stays in the tube `|S_k - k s| ≤ R` at every time. -/
def Tube (s R : ℝ) (l : List Bool) : Prop := ∀ k ≤ l.length, |(endpt 0 (l.take k) : ℝ) - k * s| ≤ R

/-- The word, started at `y`, stays within `B` of `y`. -/
def Band (B : ℝ) (y : ℤ) (c : List Bool) : Prop := ∀ k ≤ c.length, |((endpt y (c.take k) - y : ℤ) : ℝ)| ≤ B

open Classical in
noncomputable def tubeCount (s R : ℝ) (T : ℕ) (y : ℤ) : ℕ :=
  ((words T).filter (fun l => endpt 0 l = y ∧ Tube s R l)).card

open Classical in
noncomputable def bandCount (B : ℝ) (m : ℕ) (y y' : ℤ) : ℕ :=
  ((words m).filter (fun c => endpt y c = y' ∧ Band B y c)).card

/-- Concatenation keeps the tube. -/
lemma tube_append {s R B e : ℝ} {l c : List Bool} {y : ℤ} (hl : Tube s R l) (hy : endpt 0 l = y)
    (he : |(y : ℝ) - l.length * s| ≤ e) (hc : Band B y c) (hR : B + e + c.length * |s| ≤ R) :
    Tube s R (l ++ c) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hkl : k ≤ l.length
  · rw [List.take_append_of_le_length hkl]; exact hl k hkl
  · push_neg at hkl
    obtain ⟨j, rfl⟩ : ∃ j, k = l.length + j := ⟨k - l.length, by omega⟩
    rw [List.take_append, show l.length + j - l.length = j by omega, List.take_of_length_le (by omega),
      endpt_append, hy]
    have hj : j ≤ c.length := by omega
    have h1 := hc j hj
    push_cast at h1 ⊢
    have hs : (j : ℝ) * |s| ≤ c.length * |s| := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg s)
    calc |(endpt y (c.take j) : ℝ) - ((l.length : ℝ) + j) * s|
        = |((endpt y (c.take j) : ℝ) - y) + ((y : ℝ) - l.length * s) + (-(j * s))| := by
          push_cast; ring_nf
      _ ≤ |(endpt y (c.take j) : ℝ) - y| + |(y : ℝ) - l.length * s| + |-(j * s)| := abs_add_three _ _ _
      _ ≤ B + e + c.length * |s| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)]
          linarith
      _ ≤ R := hR

/-- One chunk step: `tubeCount (T + m) y' ≥ ∑_{y ∈ Y} tubeCount T y · bandCount m y y'`. -/
lemma step {s R B e : ℝ} (T m : ℕ) (Y : Finset ℤ) (y' : ℤ)
    (he : ∀ y ∈ Y, |(y : ℝ) - T * s| ≤ e) (hR : B + e + m * |s| ≤ R) :
    ∑ y ∈ Y, tubeCount s R T y * bandCount B m y y' ≤ tubeCount s R (T + m) y' := by
  classical
  unfold tubeCount bandCount
  simp_rw [← card_product]
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => p.2.1 ++ p.2.2) ?_ ?_
  · rintro ⟨y, l, c⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter, mem_words] at hp
    obtain ⟨hy, ⟨hl1, hl2, hl3⟩, ⟨hc1, hc2, hc3⟩⟩ := hp
    simp only [mem_coe, mem_filter, mem_words, List.length_append, hl1, hc1, endpt_append, hl2, hc2,
      true_and]
    refine tube_append (e := e) (B := B) hl3 hl2 (by rw [hl1]; exact he y hy) hc3 (by rw [hc1]; exact hR)
  · rintro ⟨y₁, l₁, c₁⟩ h1 ⟨y₂, l₂, c₂⟩ h2 heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter, mem_words] at h1 h2
    simp only at heq
    obtain ⟨rfl, rfl⟩ := List.append_inj heq (by rw [h1.2.1.1, h2.2.1.1])
    have : y₁ = y₂ := by rw [← h1.2.1.2.1, ← h2.2.1.2.1]
    subst this
    rfl

/-- **The chunking count.** -/
theorem chunk_count {s R B e : ℝ} (t : ℕ → ℕ) (ht0 : t 0 = 0) (htm : ∀ i, t i ≤ t (i + 1))
    (Y : ℕ → Finset ℤ) (hY0 : Y 0 = {0}) (β : ℕ → ℕ)
    (he : ∀ i, ∀ y ∈ Y i, |(y : ℝ) - t i * s| ≤ e) (heR : e ≤ R)
    (hR : ∀ i, B + e + ((t (i + 1) - t i : ℕ) : ℝ) * |s| ≤ R)
    (hβ : ∀ i, ∀ y ∈ Y i, ∀ y' ∈ Y (i + 1), β (i + 1) ≤ bandCount B (t (i + 1) - t i) y y') :
    ∀ i, ∀ y ∈ Y (i + 1),
      (∏ j ∈ Finset.Ico 1 (i + 1), (Y j).card) * ∏ j ∈ Finset.Ico 1 (i + 2), β j ≤
        tubeCount s R (t (i + 1)) y := by
  -- the base count at time 0
  have base : tubeCount s R (t 0) 0 = 1 := by
    rw [ht0]
    unfold tubeCount
    rw [card_eq_one]
    refine ⟨[], ?_⟩
    ext l
    simp only [mem_filter, mem_words, mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
    · rintro rfl
      refine ⟨rfl, rfl, fun k hk => ?_⟩
      simp only [List.length_nil, nonpos_iff_eq_zero] at hk
      subst hk
      have : (0 : ℝ) ≤ e := (abs_nonneg _).trans (he 0 0 (by rw [hY0]; exact mem_singleton_self 0))
      simp [endpt]; linarith
  intro i
  induction i with
  | zero =>
    intro y hy
    simp only [zero_add, Finset.Ico_self, prod_empty, one_mul]
    rw [show Finset.Ico 1 2 = {1} by rfl, prod_singleton]
    have hst := step (t 0) (t 1 - t 0) (Y 0) y (he 0) (hR 0)
    rw [hY0, sum_singleton, base, one_mul, show t 0 + (t 1 - t 0) = t 1 by have := htm 0; omega] at hst
    exact (hβ 0 0 (by rw [hY0]; exact mem_singleton_self 0) y hy).trans hst
  | succ i ih =>
    intro y' hy'
    have hst := step (t (i + 1)) (t (i + 2) - t (i + 1)) (Y (i + 1)) y' (he (i + 1)) (hR (i + 1))
    rw [show t (i + 1) + (t (i + 2) - t (i + 1)) = t (i + 2) by
      have := htm (i + 1); rw [show i + 1 + 1 = i + 2 from rfl] at this; omega] at hst
    refine le_trans ?_ hst
    rw [prod_Ico_succ_top (by omega), prod_Ico_succ_top (by omega : 1 ≤ i + 2)]
    calc (∏ j ∈ Finset.Ico 1 (i + 1), (Y j).card) * (Y (i + 1)).card *
          ((∏ j ∈ Finset.Ico 1 (i + 2), β j) * β (i + 2))
        = ∑ y ∈ Y (i + 1), ((∏ j ∈ Finset.Ico 1 (i + 1), (Y j).card) *
            ∏ j ∈ Finset.Ico 1 (i + 2), β j) * β (i + 2) := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ y ∈ Y (i + 1), tubeCount s R (t (i + 1)) y * bandCount B (t (i + 2) - t (i + 1)) y y' :=
          sum_le_sum fun y hy => Nat.mul_le_mul (ih y hy) (hβ (i + 1) y hy y' hy')

end Staircase.ChunkTube
