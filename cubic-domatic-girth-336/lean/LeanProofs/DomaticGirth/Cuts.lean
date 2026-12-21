/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth.Statement

/-!
# The cut lemma

Layer (D) of `CycleModel.exists_colouring`. A colouring that steps by `+1` along `σ` except
at a set `C` of *cut* vertices (no two σ-adjacent), and whose two defects at each irregular
cut are repaired by their matching partners, is domatic.

At a cut `c` with `x = φ c` the step `φ (σ c) - x` is `1` (no defect), `0` or `2`. In the
last two cases `c` misses `x + 1`, and `σ c` misses `x - 1` (step `0`) or `x + 1` (step `2`).
This is the step fact of the working proof, `PROOF_largegirth.md`, Construction step 4.
-/

@[expose] public section

namespace DomaticGirth

namespace CycleModel

variable {V : Type*} (P : CycleModel V)

/-- The colour `σ c` must receive from its partner at an irregular cut. -/
def missingSucc (φ : V → ZMod 3) (c : V) : ZMod 3 :=
  if φ (P.σ c) = φ c then φ c - 1 else φ c + 1

/-- Hypotheses of the cut lemma. -/
structure CutColouring (φ : V → ZMod 3) (C : Set V) : Prop where
  step : ∀ v, v ∉ C → φ (P.σ v) = φ v + 1
  sep : ∀ c ∈ C, P.σ c ∉ C
  repair : ∀ c ∈ C, φ (P.σ c) ≠ φ c + 1 →
    φ (P.mate c) = φ c + 1 ∧ φ (P.mate (P.σ c)) = P.missingSucc φ c

/-- Three colours `a - 1, a, a + 1` cover `ZMod 3`. -/
theorem cover_consecutive (a c : ZMod 3) : a = c ∨ a + 1 = c ∨ a - 1 = c := by
  revert a c; decide

/-- At an irregular cut, `c` together with `x + 1` covers everything. -/
theorem cover_cut (x y c : ZMod 3) (hy : y ≠ x + 1) :
    x = c ∨ y = c ∨ x - 1 = c ∨ x + 1 = c := by
  revert x y c; decide

/-- At an irregular cut, `σ c` together with its required colour covers everything. -/
theorem cover_succ (x y c : ZMod 3) (hy : y ≠ x + 1) :
    y = c ∨ y + 1 = c ∨ x = c ∨ (if y = x then x - 1 else x + 1) = c := by
  revert x y c; decide

/-- **The cut lemma.** -/
theorem isDomatic_of_cutColouring {φ : V → ZMod 3} {C : Set V} (h : P.CutColouring φ C) :
    P.IsDomatic φ := by
  intro v c
  have hpred : P.σ (P.σ.symm v) = v := P.σ.apply_symm_apply v
  by_cases hv : v ∈ C
  · -- `v` is a cut: its predecessor is not.
    have hu : P.σ.symm v ∉ C := fun hu => h.sep _ hu (by rw [hpred]; exact hv)
    have hstep := h.step _ hu
    rw [hpred] at hstep
    by_cases hreg : φ (P.σ v) = φ v + 1
    · rcases cover_consecutive (φ v) c with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hreg ▸ h1))
      · exact Or.inr (Or.inr (Or.inl (by rw [← h1, hstep]; exact (add_sub_cancel_right _ _).symm)))
    · obtain ⟨hm, -⟩ := h.repair v hv hreg
      rcases cover_cut (φ v) (φ (P.σ v)) c hreg with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl (by rw [← h1, hstep]; exact (add_sub_cancel_right _ _).symm)))
      · exact Or.inr (Or.inr (Or.inr (hm ▸ h1)))
  · have hnext := h.step v hv
    by_cases hu : P.σ.symm v ∈ C
    · -- `v = σ c` for the cut `c = σ⁻¹ v`.
      set u := P.σ.symm v
      by_cases hreg : φ (P.σ u) = φ u + 1
      · rw [hpred] at hreg
        rcases cover_consecutive (φ v) c with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hnext ▸ h1))
        · exact Or.inr (Or.inr (Or.inl (by rw [← h1, hreg]; exact (add_sub_cancel_right _ _).symm)))
      · obtain ⟨-, hm⟩ := h.repair u hu hreg
        rw [hpred] at hreg hm
        rcases cover_succ (φ u) (φ v) c hreg with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hnext ▸ h1))
        · exact Or.inr (Or.inr (Or.inl h1))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rw [hm]; unfold missingSucc; rw [hpred]; exact h1
    · have hstep := h.step _ hu
      rw [hpred] at hstep
      rcases cover_consecutive (φ v) c with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hnext ▸ h1))
      · exact Or.inr (Or.inr (Or.inl (by rw [← h1, hstep]; exact (add_sub_cancel_right _ _).symm)))

end CycleModel

end DomaticGirth
