/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth336.Slots
public import LeanProofs.DomaticGirth.Cuts

/-!
# The colouring from phases, selected windows and completions

Working text: `checks/codex-round3/result.md`, Section 1, "Window test and compatibility".

Given a phase `θ s` at the start of every slot, a selected side `sel s` and a colour sequence
`comp s` for the selected window, a vertex at position `p` of slot `s` with window start `a` gets

* `θ s + p` before the window (left rule),
* `comp s (p - a + 1)` inside it,
* `θ (next s) + p - len s` after it (right rule).

`Comp` asks that `comp s` start with the left rule's two colours at positions `a - 1, a` and end
with the right rule's two colours at positions `a + W - 1, a + W`, and that every window position
see three colours from its sequence neighbours and its partner. Then the colouring is domatic
(`isDomatic_colour`): away from the windows every step along `σ` is `+1` (`colour_step`), including
across slot boundaries and at the ends of windows.

`colour_eq_rho`: a vertex outside the selected window of its slot has the colour of its half's rule
`rho`, determined by the phase at its phase index.
-/

@[expose] public section

namespace DomaticGirth336

open DomaticGirth

namespace CycleModel

namespace Slots

variable {V : Type*} {P : CycleModel V} {S : Type*} {B : ℕ} (D : Slots P S B)
  (θ : S → ZMod 3) (sel : S → Bool) (comp : S → ℕ → ZMod 3)

/-- The start of the selected window of slot `s`. -/
def wa (s : S) : ℕ := D.candStart s (sel s)

/-- The colouring. -/
def colour (u : V) : ZMod 3 :=
  if D.pos u < D.wa sel (D.slot u) then θ (D.slot u) + (D.pos u : ZMod 3)
  else if D.pos u < D.wa sel (D.slot u) + W then
    comp (D.slot u) (D.pos u - D.wa sel (D.slot u) + 1)
  else θ (D.next (D.slot u)) + (D.pos u : ZMod 3) - (D.len (D.slot u) : ZMod 3)

/-- The rule of a vertex's half. -/
def rho (u : V) : ZMod 3 :=
  if D.pos u < D.mid (D.slot u) then θ (D.slot u) + (D.pos u : ZMod 3)
  else θ (D.next (D.slot u)) + (D.pos u : ZMod 3) - (D.len (D.slot u) : ZMod 3)

/-- `u` lies in the selected window of its slot. -/
def InSel (u : V) : Prop :=
  D.wa sel (D.slot u) ≤ D.pos u ∧ D.pos u < D.wa sel (D.slot u) + W

/-- The conditions on the completions. -/
structure Comp : Prop where
  c0 : ∀ s, comp s 0 = θ s + (D.wa sel s : ZMod 3) - 1
  c1 : ∀ s, comp s 1 = θ s + (D.wa sel s : ZMod 3)
  cW : ∀ s, comp s W = θ (D.next s) + ((D.wa sel s + W : ℕ) : ZMod 3) - 1 - (D.len s : ZMod 3)
  cW1 : ∀ s, comp s (W + 1) = θ (D.next s) + ((D.wa sel s + W : ℕ) : ZMod 3) - (D.len s : ZMod 3)
  cover : ∀ s, ∀ i < W, ∀ z : ZMod 3, comp s i = z ∨ comp s (i + 1) = z ∨ comp s (i + 2) = z ∨
    D.colour θ sel comp (P.mate (D.win s (sel s) i)) = z

theorem wa_add_le (s : S) : D.wa sel s + W ≤ D.len s := D.candStart_add_le s (sel s)

/-- Outside the selected window, the colour is the half's rule. -/
theorem colour_eq_rho {u : V} (hu : ¬ D.InSel sel u) : D.colour θ sel comp u = D.rho θ u := by
  have hc := D.le_candStart (D.slot u) (sel (D.slot u))
  unfold colour rho InSel wa at *
  by_cases h1 : D.pos u < D.candStart (D.slot u) (sel (D.slot u))
  · rw [if_pos h1, if_pos (by omega)]
  · have h2 : ¬ D.pos u < D.candStart (D.slot u) (sel (D.slot u)) + W := by omega
    rw [if_neg h1, if_neg h2]
    by_cases h3 : D.pos u < D.mid (D.slot u)
    · exfalso
      unfold candStart at *
      rw [W_eq] at *
      split_ifs at h1 h2 <;> omega
    · rw [if_neg h3]

/-- **Steps.** Every step along `σ` adds `1`, except between two vertices of one window. -/
theorem colour_step (hc : D.Comp θ sel comp) {v : V}
    (hv : ¬ (D.wa sel (D.slot v) ≤ D.pos v ∧ D.pos v + 1 < D.wa sel (D.slot v) + W)) :
    D.colour θ sel comp (P.σ v) = D.colour θ sel comp v + 1 := by
  have hW := W_eq
  have hle := D.wa_add_le sel (D.slot v)
  have hlt := D.pos_lt v
  rcases Nat.lt_or_ge (D.pos v + 1) (D.len (D.slot v)) with h | h
  · obtain ⟨h1, h2⟩ := D.step_in v h
    unfold colour
    rw [h1, h2]
    by_cases ha : D.pos v + 1 < D.wa sel (D.slot v)
    · rw [if_pos ha, if_pos (by omega)]; push_cast; ring
    · by_cases ha' : D.pos v + 1 = D.wa sel (D.slot v)
      · rw [if_neg ha, if_pos (by omega), if_pos (by omega),
          show D.pos v + 1 - D.wa sel (D.slot v) + 1 = 1 by omega, hc.c1, ← ha']
        push_cast; ring
      · rw [if_neg ha, if_neg (by omega), if_neg (by omega)]
        by_cases hq : D.pos v < D.wa sel (D.slot v) + W
        · rw [if_pos hq, show D.pos v - D.wa sel (D.slot v) + 1 = W by omega, hc.cW,
            show D.pos v + 1 = D.wa sel (D.slot v) + W by omega]
          ring
        · rw [if_neg hq]; push_cast; ring
  · have he : D.pos v + 1 = D.len (D.slot v) := by omega
    obtain ⟨h1, h2⟩ := D.step_out v he
    have hv' : D.colour θ sel comp v = θ (D.next (D.slot v)) - 1 := by
      unfold colour
      rw [if_neg (by omega)]
      by_cases hq : D.pos v < D.wa sel (D.slot v) + W
      · rw [if_pos hq, show D.pos v - D.wa sel (D.slot v) + 1 = W by omega, hc.cW,
          show D.wa sel (D.slot v) + W = D.pos v + 1 by omega, he]
        ring
      · rw [if_neg hq]
        have : (D.pos v : ZMod 3) = (D.len (D.slot v) : ZMod 3) - 1 := by
          rw [← he]; push_cast; ring
        rw [this]; ring
    rw [hv']
    unfold colour
    rw [h1, h2]
    by_cases h0 : 0 < D.wa sel (D.next (D.slot v))
    · rw [if_pos h0]; push_cast; ring
    · rw [if_neg h0, if_pos (by omega),
        show 0 - D.wa sel (D.next (D.slot v)) + 1 = 1 by omega, hc.c1,
        show D.wa sel (D.next (D.slot v)) = 0 by omega]
      push_cast; ring

/-- Inside the selected window, the colour is read off the completion. -/
theorem colour_in {v : V} (h1 : D.wa sel (D.slot v) ≤ D.pos v)
    (h2 : D.pos v < D.wa sel (D.slot v) + W) :
    D.colour θ sel comp v = comp (D.slot v) (D.pos v - D.wa sel (D.slot v) + 1) := by
  unfold colour; rw [if_neg (by omega), if_pos h2]

/-- The vertex at index `i` of the selected window. -/
theorem win_of_in {v : V} (h1 : D.wa sel (D.slot v) ≤ D.pos v) :
    D.win (D.slot v) (sel (D.slot v)) (D.pos v - D.wa sel (D.slot v)) = v := by
  unfold win
  rw [show D.candStart (D.slot v) (sel (D.slot v)) + (D.pos v - D.wa sel (D.slot v)) = D.pos v by
    unfold wa at h1 ⊢; omega]
  exact D.pos_eq v

/-- The predecessor of a vertex at a positive position is in the same slot, one position back. -/
theorem pred_of_pos {u : V} (hpos : 0 < D.pos (P.σ u)) :
    D.slot u = D.slot (P.σ u) ∧ D.pos (P.σ u) = D.pos u + 1 := by
  have := D.pos_lt u
  rcases Nat.lt_or_ge (D.pos u + 1) (D.len (D.slot u)) with h | h
  · obtain ⟨h1, h2⟩ := D.step_in u h
    exact ⟨h1.symm, h2⟩
  · obtain ⟨-, h2⟩ := D.step_out u (by omega)
    omega

/-- **The colouring is domatic.** -/
theorem isDomatic_colour (hc : D.Comp θ sel comp) : P.IsDomatic (D.colour θ sel comp) := by
  have hW := W_eq
  intro v z
  have huv : P.σ (P.σ.symm v) = v := P.σ.apply_symm_apply v
  by_cases hin : D.wa sel (D.slot v) ≤ D.pos v ∧ D.pos v < D.wa sel (D.slot v) + W
  · obtain ⟨h1, h2⟩ := hin
    have hv : D.colour θ sel comp v =
        comp (D.slot v) (D.pos v - D.wa sel (D.slot v) + 1) := D.colour_in θ sel comp h1 h2
    -- the successor
    have hσ : D.colour θ sel comp (P.σ v) =
        comp (D.slot v) (D.pos v - D.wa sel (D.slot v) + 2) := by
      by_cases hi : D.pos v + 1 < D.wa sel (D.slot v) + W
      · have hl := D.wa_add_le sel (D.slot v)
        obtain ⟨e1, e2⟩ := D.step_in v (by omega)
        rw [D.colour_in θ sel comp (by rw [e1, e2]; omega) (by rw [e1, e2]; omega), e1, e2,
          show D.pos v + 1 - D.wa sel (D.slot v) + 1 = D.pos v - D.wa sel (D.slot v) + 2 by omega]
      · rw [D.colour_step θ sel comp hc (by omega), hv,
          show D.pos v - D.wa sel (D.slot v) + 1 = W by omega, hc.cW,
          show D.pos v - D.wa sel (D.slot v) + 2 = W + 1 by omega, hc.cW1]
        ring
    -- the predecessor
    have hpred : D.colour θ sel comp (P.σ.symm v) =
        comp (D.slot v) (D.pos v - D.wa sel (D.slot v)) := by
      by_cases hi : D.wa sel (D.slot v) < D.pos v
      · have hp : 0 < D.pos (P.σ (P.σ.symm v)) := by rw [huv]; omega
        obtain ⟨e1, e2⟩ := D.pred_of_pos hp
        rw [huv] at e1 e2
        rw [D.colour_in θ sel comp (by rw [e1]; omega) (by rw [e1]; omega), e1,
          show D.pos (P.σ.symm v) - D.wa sel (D.slot v) + 1 = D.pos v - D.wa sel (D.slot v) by
            omega]
      · have hstep : D.colour θ sel comp (P.σ (P.σ.symm v)) =
            D.colour θ sel comp (P.σ.symm v) + 1 := by
          refine D.colour_step θ sel comp hc fun ⟨g1, g2⟩ => ?_
          by_cases hp : 0 < D.pos (P.σ (P.σ.symm v))
          · obtain ⟨e1, e2⟩ := D.pred_of_pos hp
            rw [huv] at e1 e2
            rw [e1] at g1 g2
            omega
          · have := D.wa_add_le sel (D.slot (P.σ.symm v))
            have := D.pos_lt (P.σ.symm v)
            rcases Nat.lt_or_ge (D.pos (P.σ.symm v) + 1) (D.len (D.slot (P.σ.symm v))) with h | h
            · obtain ⟨-, e2⟩ := D.step_in _ h; omega
            · omega
        rw [huv, hv, show D.pos v - D.wa sel (D.slot v) + 1 = 1 by omega, hc.c1] at hstep
        rw [show D.pos v - D.wa sel (D.slot v) = 0 by omega, hc.c0, eq_sub_iff_add_eq, ← hstep]
    have hw := hc.cover (D.slot v) (D.pos v - D.wa sel (D.slot v)) (by omega) z
    rw [D.win_of_in sel h1] at hw
    rcases hw with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [hpred]; exact h)))
    · exact Or.inl (by rw [hv]; exact h)
    · exact Or.inr (Or.inl (by rw [hσ]; exact h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have hnext : D.colour θ sel comp (P.σ v) = D.colour θ sel comp v + 1 :=
      D.colour_step θ sel comp hc (by omega)
    have hprev : D.colour θ sel comp (P.σ (P.σ.symm v)) =
        D.colour θ sel comp (P.σ.symm v) + 1 := by
      refine D.colour_step θ sel comp hc fun ⟨g1, g2⟩ => hin ?_
      have hl := D.wa_add_le sel (D.slot (P.σ.symm v))
      obtain ⟨e1, e2⟩ := D.step_in (P.σ.symm v) (by omega)
      rw [huv] at e1 e2
      rw [e1, e2]; omega
    rw [huv] at hprev
    rcases DomaticGirth.CycleModel.cover_consecutive (D.colour θ sel comp v) z with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hnext]; exact h))
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [← h, hprev]; ring

end Slots

end CycleModel

end DomaticGirth336
