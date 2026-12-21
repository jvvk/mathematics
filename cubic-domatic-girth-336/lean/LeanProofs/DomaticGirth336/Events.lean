/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth336.Colouring
public import LeanProofs.DomaticGirth336.Window
public import LeanProofs.DomaticGirth.UniformPi

/-!
# Random choices, offers and the bad events

Working text: `checks/codex-round3/result.md`, Section 1, "Slots and independent variables" and
"Window test and compatibility".

Coordinates `S ⊕ S ⊕ V`, each uniform on `X = Fin 2 × Fin 3`: a phase at the start of every slot
(second component), a coin for every slot (first component) choosing its window, and a private coin
for every vertex.

A vertex `u` *offers help* (`offered`) if it lies in a candidate window of its slot that the slot
coin did not choose, or, outside both candidates, if its private coin says so. It then offers the
colour of its half's rule (`offer`, code `3` for no offer). The window of slot `s` on side `side`
reads the offers of its partners (`hw`); its prescribed outside pairs are `(α, α + 1)` and
`(β, β + 1)` (`alpha`, `beta`). The bad event `Bad (s, side)`: the coin of `s` chooses `side` and
the window cannot be completed.

`isDomatic_of_good`: if no bad event occurs, the completions give a domatic colouring
(`Colouring.lean`); a partner that offers lies outside every selected window, so its colour is the
colour it offered (`not_inSel_of_offered`).
-/

@[expose] public section

namespace DomaticGirth336

open DomaticGirth

/-- The values of one coordinate. -/
abbrev X : Type := Fin 2 × Fin 3

namespace CycleModel

namespace Slots

variable {V : Type*} {P : CycleModel V} {S : Type*} {B : ℕ} (D : Slots P S B)

/-- The phase at the start of slot `s`. -/
def phase (ω : S ⊕ S ⊕ V → X) (s : S) : ZMod 3 := (((ω (Sum.inl s)).2 : ℕ) : ZMod 3)

/-- The coin of slot `s`: `true` chooses the right window. -/
def coin (ω : S ⊕ S ⊕ V → X) (s : S) : Bool := decide ((ω (Sum.inr (Sum.inl s))).1 = 1)

/-- The private coin of vertex `v`. -/
def pcoin (ω : S ⊕ S ⊕ V → X) (v : V) : Bool := decide ((ω (Sum.inr (Sum.inr v))).1 = 1)

/-- `u` lies in a candidate window of its slot. -/
def InCand (u : V) : Prop := D.mid (D.slot u) ≤ D.pos u + W ∧ D.pos u < D.mid (D.slot u) + W

instance (u : V) : Decidable (D.InCand u) := by unfold InCand; infer_instance

/-- The side of the candidate window containing `u`. -/
def candSide (u : V) : Bool := decide (D.mid (D.slot u) ≤ D.pos u)

/-- `u` offers help. -/
def offered (ω : S ⊕ S ⊕ V → X) (u : V) : Bool :=
  if D.InCand u then coin ω (D.slot u) != D.candSide u else pcoin ω u

/-- The code of a colour. -/
def code (c : ZMod 3) : Fin 4 := ⟨c.val, by have := ZMod.val_lt c; omega⟩

/-- The offer of `u`: the code of its half's rule, or `3` for none. -/
def offer (ω : S ⊕ S ⊕ V → X) (u : V) : Fin 4 :=
  if D.offered ω u then code (D.rho (phase ω) u) else 3

/-- The offers read by the window of slot `s` on side `side`. -/
def hw (ω : S ⊕ S ⊕ V → X) (s : S) (side : Bool) : Fin W → Fin 4 :=
  fun i => D.offer ω (P.mate (D.win s side i))

/-- The colour before the window (left rule). -/
def alpha (ω : S ⊕ S ⊕ V → X) (s : S) (side : Bool) : ZMod 3 :=
  phase ω s + (D.candStart s side : ZMod 3) - 1

/-- The colour of the last window vertex (right rule). -/
def beta (ω : S ⊕ S ⊕ V → X) (s : S) (side : Bool) : ZMod 3 :=
  phase ω (D.next s) + ((D.candStart s side + W : ℕ) : ZMod 3) - 1 - (D.len s : ZMod 3)

/-- The window of slot `s` on side `side` can be completed. -/
def Completable (ω : S ⊕ S ⊕ V → X) (s : S) (side : Bool) : Prop :=
  (Window.reachB (Window.single (D.alpha ω s side).val (D.alpha ω s side + 1).val) W
    (D.hw ω s side)).testBit (Window.tgt (D.beta ω s side).val) = true

/-- The bad event of window `(s, side)`. -/
def Bad (k : S × Bool) : Set (S ⊕ S ⊕ V → X) :=
  {ω | coin ω k.1 = k.2 ∧ ¬ D.Completable ω k.1 k.2}

theorem val_add_one (z : ZMod 3) : (z + 1).val = (z.val + 1) % 3 := by
  rw [ZMod.val_add]; rfl

/-- A vertex that offers lies outside the selected window of its slot. -/
theorem not_inSel_of_offered {ω : S ⊕ S ⊕ V → X} {u : V} (h : D.offered ω u = true) :
    ¬ D.InSel (coin ω) u := by
  have hl := D.len_ge (D.slot u)
  have hm : W ≤ D.mid (D.slot u) := by unfold mid; omega
  intro ⟨h1, h2⟩
  unfold InSel wa candStart at *
  unfold offered at h
  by_cases hc : D.InCand u
  · rw [if_pos hc, bne_iff_ne, ne_eq] at h
    apply h
    unfold InCand at hc
    unfold candSide
    cases hcs : coin ω (D.slot u) <;> rw [hcs] at h1 h2 <;> simp at h1 h2 ⊢ <;> omega
  · apply hc
    unfold InCand mid at *
    rw [W_eq] at *
    cases hcs : coin ω (D.slot u) <;> rw [hcs] at h1 h2 <;> simp at h1 h2 <;> omega

/-- **No bad event gives a domatic colouring.** -/
theorem isDomatic_of_good {ω : S ⊕ S ⊕ V → X} (hω : ∀ k, ω ∉ D.Bad k) :
    ∃ φ : V → ZMod 3, P.IsDomatic φ := by
  have hcomp : ∀ s, D.Completable ω s (coin ω s) := fun s => by
    have := hω (s, coin ω s)
    simp only [Bad, Set.mem_setOf_eq, true_and, not_not] at this
    exact this
  have hseq : ∀ s, ∃ c : ℕ → ℕ, (∀ i, c i < 3) ∧ c 0 = (D.alpha ω s (coin ω s)).val ∧
      c 1 = (D.alpha ω s (coin ω s) + 1).val ∧ c W = (D.beta ω s (coin ω s)).val ∧
      c (W + 1) = (D.beta ω s (coin ω s) + 1).val ∧
      ∀ i : Fin W, Window.cov (c i) (c (i + 1)) (c (i + 2)) (D.hw ω s (coin ω s) i) = true := by
    intro s
    have h := hcomp s
    unfold Completable Window.tgt at h
    rw [← val_add_one] at h
    exact Window.exists_seq_of_testBit_reachB (ZMod.val_lt _) (ZMod.val_lt _) W _
      (ZMod.val_lt _) (ZMod.val_lt _) h
  choose c hc3 h0 h1 hW hW1 hcov using hseq
  set sel := coin ω
  set θ := phase ω
  let comp : S → ℕ → ZMod 3 := fun s i => (c s i : ZMod 3)
  have hval : ∀ z : ZMod 3, ((z.val : ℕ) : ZMod 3) = z := ZMod.natCast_zmod_val
  refine ⟨D.colour θ sel comp, D.isDomatic_colour θ sel comp ⟨fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => ?_, fun s i hi z => ?_⟩⟩
  · simp only [comp, h0, hval, alpha, wa, θ, sel]
  · simp only [comp, h1, hval, alpha, wa, θ, sel]; ring
  · simp only [comp, hW, hval, beta, wa, θ, sel]
  · simp only [comp, hW1, hval, beta, wa, θ, sel]; ring
  · have hcv := hcov s ⟨i, hi⟩
    simp only at hcv
    rcases Window.cover_of_cov (hc3 s i) (hc3 s _) (hc3 s _) (D.hw ω s (sel s) ⟨i, hi⟩).isLt hcv
      (ZMod.val_lt z) with e | e | e | e
    · exact Or.inl (by simp only [comp, e, hval])
    · exact Or.inr (Or.inl (by simp only [comp, e, hval]))
    · exact Or.inr (Or.inr (Or.inl (by simp only [comp, e, hval])))
    · refine Or.inr (Or.inr (Or.inr ?_))
      set u := P.mate (D.win s (sel s) i)
      have ho : D.offered ω u = true := by
        by_contra hn
        have : D.hw ω s (sel s) ⟨i, hi⟩ = 3 := by
          simp only [hw, offer, u, Bool.not_eq_true] at hn ⊢; simp [hn]
        rw [this] at e
        have := ZMod.val_lt z
        simp at e; omega
      have hr : (D.rho θ u).val = z.val := by
        have : D.hw ω s (sel s) ⟨i, hi⟩ = code (D.rho θ u) := by
          simp only [hw, offer, u, ho, ↓reduceIte, θ]
        rw [this] at e
        exact e
      rw [D.colour_eq_rho θ sel comp (D.not_inSel_of_offered ho)]
      exact ZMod.val_injective 3 hr

end Slots

end CycleModel

end DomaticGirth336
