import Mathlib

namespace Gain

open Finset

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Selected weight of `T`. -/
def selW (w : V → ℕ) (T : V → Bool) : ℕ := ∑ v, if T v = true then w v else 0

/-- Number of edges with both endpoints in `T`. -/
def internalCount (a b : E → V) (T : V → Bool) : ℕ :=
  ∑ e, if T (a e) = true ∧ T (b e) = true then 1 else 0

/-- Candidate selection: heavy vertices plus one colour class. -/
def candT (heavy : V → Bool) (col : V → Bool) (i : Bool) (v : V) : Bool :=
  heavy v || (col v == i)

theorem averaging (a b : E → V) (w : V → ℕ) (heavy col : V → Bool)
    (hheavy : ∀ v, heavy v = true → 2 ≤ w v)
    (hcol : ∑ e, (if col (a e) = col (b e) then 1 else 0)
        ≤ ∑ v, if heavy v = true then 1 else 0)
    (hdeg : ∑ e, ((if heavy (a e) = true then 1 else 0)
          + (if heavy (b e) = true then 1 else 0))
        ≤ ∑ v, if heavy v = true then 1 else 0) :
    (∑ v, w v) + (internalCount a b (candT heavy col false)
        + internalCount a b (candT heavy col true))
      ≤ selW w (candT heavy col false) + selW w (candT heavy col true) := by
  have hv : ∀ v, w v + 2 * (if heavy v = true then 1 else 0)
      ≤ (if candT heavy col false v = true then w v else 0)
        + (if candT heavy col true v = true then w v else 0) := by
    intro v
    have hh := hheavy v
    cases h : heavy v <;> cases c : col v <;> simp [candT, h, c] at hh ⊢ <;> omega
  have he : ∀ e, (if candT heavy col false (a e) = true ∧ candT heavy col false (b e) = true then 1 else 0)
      + (if candT heavy col true (a e) = true ∧ candT heavy col true (b e) = true then 1 else 0)
      ≤ (if col (a e) = col (b e) then 1 else 0)
        + ((if heavy (a e) = true then 1 else 0) + (if heavy (b e) = true then 1 else 0)) := by
    intro e
    cases ha : heavy (a e) <;> cases hb : heavy (b e) <;>
      cases ca : col (a e) <;> cases cb : col (b e) <;> simp [candT, ha, hb, ca, cb]
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun e _ => he e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 h2 hdeg
  unfold internalCount selW
  omega

/-- If total weight is `2*D`, some `T` has `D + internal ≤ selected weight`. -/
theorem exists_T (a b : E → V) (w : V → ℕ) (heavy col : V → Bool) (D : ℕ)
    (hheavy : ∀ v, heavy v = true → 2 ≤ w v)
    (hcol : ∑ e, (if col (a e) = col (b e) then 1 else 0)
        ≤ ∑ v, if heavy v = true then 1 else 0)
    (hdeg : ∑ e, ((if heavy (a e) = true then 1 else 0)
          + (if heavy (b e) = true then 1 else 0))
        ≤ ∑ v, if heavy v = true then 1 else 0)
    (hW : ∑ v, w v = 2 * D) :
    ∃ T : V → Bool, D + internalCount a b T ≤ selW w T := by
  have h := averaging a b w heavy col hheavy hcol hdeg
  by_contra hne
  push Not at hne
  have h0 := hne (candT heavy col false)
  have h1 := hne (candT heavy col true)
  omega

/-- Corollary: `τ ≤ 2ν` from the cover bound for every `T`. -/
theorem tau_le (a b : E → V) (w : V → ℕ) (heavy col : V → Bool) (D τ ν : ℕ)
    (hheavy : ∀ v, heavy v = true → 2 ≤ w v)
    (hcol : ∑ e, (if col (a e) = col (b e) then 1 else 0)
        ≤ ∑ v, if heavy v = true then 1 else 0)
    (hdeg : ∑ e, ((if heavy (a e) = true then 1 else 0)
          + (if heavy (b e) = true then 1 else 0))
        ≤ ∑ v, if heavy v = true then 1 else 0)
    (hW : ∑ v, w v = 2 * D)
    (hcover : ∀ T : V → Bool,
      τ + selW w T ≤ 2 * ν + D + internalCount a b T) :
    τ ≤ 2 * ν := by
  obtain ⟨T, hT⟩ := exists_T a b w heavy col D hheavy hcol hdeg hW
  have := hcover T
  omega

#print axioms averaging
#print axioms exists_T
#print axioms tau_le

end Gain
