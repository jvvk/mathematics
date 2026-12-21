/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth.Cuts
public import Mathlib.Tactic.Ring

/-!
# The construction, given a slot system

Layer (E) of `CycleModel.exists_colouring`, construction half (`PROOF_largegirth.md`,
Construction steps 1-4).

A *slot system* (`Slots`) cuts every `σ`-cycle into consecutive arcs (slots) of lengths in
`[R, Lmax]`, recorded by coordinates `slot u` and `pos u`. Given window offsets `o`, phases `θ` and
cut choices `t`:

* segment `s` runs from the window start `σ^(o s) (base s)` to the next window start; `seg u` and
  `segIdx u` are a vertex's segment and its index there;
* `colour` uses the left rule (the previous segment's rule, continued) at window indices `≤ t s`
  and the right rule `θ s + i` after;
* the only possible irregular steps are at the cuts, index `t s` of each window.

`cutColouring` reduces the cut lemma's hypotheses to the per-cut repair condition: the step and
separation conditions hold by construction (`colour_step`, `sep`).

Deviation from the working text: instead of colouring by segment rules and then patching each
window, the colour is defined in one formula (`colour`) from the segment coordinates; the two
coincide. The window membership test `segIdx u < w` is `o (slot u) ≤ pos u < o (slot u) + w`
(`segIdx_lt_w_iff`), so it depends on one offset only.
-/

@[expose] public section

namespace DomaticGirth

namespace CycleModel

variable {V : Type*} {P : CycleModel V} {S : Type*}

/-- A slot system: the `σ`-cycles cut into consecutive arcs (slots) of lengths in `[R, Lmax]`.
Vertex `u` is position `pos u` of slot `slot u`; slots follow each other by `next`. -/
structure Slots (P : CycleModel V) (S : Type*) where
  base : S → V
  len : S → ℕ
  next : Equiv.Perm S
  slot : V → S
  pos : V → ℕ
  pos_lt : ∀ u, pos u < len (slot u)
  step_in : ∀ u, pos u + 1 < len (slot u) → slot (P.σ u) = slot u ∧ pos (P.σ u) = pos u + 1
  step_out : ∀ u, pos u + 1 = len (slot u) → slot (P.σ u) = next (slot u) ∧ pos (P.σ u) = 0
  slot_base : ∀ s, slot (base s) = s
  pos_base : ∀ s, pos (base s) = 0
  pos_eq : ∀ u, (P.σ ^ pos u) (base (slot u)) = u
  base_next : ∀ s, (P.σ ^ len s) (base s) = base (next s)
  len_ge : ∀ s, R ≤ len s
  len_le : ∀ s, len s ≤ Lmax

namespace Slots

variable (D : P.Slots S) (o : S → ℕ) (θ : S → ZMod 3) (t : S → ℕ)

/-- The slot before `s` on its cycle. -/
def prev (s : S) : S := D.next.symm s

@[simp] theorem next_prev (s : S) : D.next (D.prev s) = s := D.next.apply_symm_apply s

@[simp] theorem prev_next (s : S) : D.prev (D.next s) = s := D.next.symm_apply_apply s

/-- Offsets are admissible if every window `[o s, o s + w)` ends strictly inside its slot. -/
def Admissible : Prop := ∀ s, o s + w + 1 ≤ D.len s

/-- The segment of `u`: the slot whose window start is the last one at or before `u`. -/
def seg (u : V) : S := if o (D.slot u) ≤ D.pos u then D.slot u else D.prev (D.slot u)

/-- The index of `u` in its segment, counted from the window start. -/
def segIdx (u : V) : ℕ :=
  if o (D.slot u) ≤ D.pos u then D.pos u - o (D.slot u)
  else D.len (D.prev (D.slot u)) - o (D.prev (D.slot u)) + D.pos u

/-- The length of segment `s`. -/
def segLen (s : S) : ℕ := D.len s - o s + o (D.next s)

variable {D o} in
theorem segLen_gt (ho : D.Admissible o) (s : S) : w + 1 ≤ D.segLen o s := by
  unfold segLen; have := ho s; omega

variable {o} in
/-- Moving one step along `σ`: either the next index of the same segment, or index `0` of the
next segment. -/
theorem seg_step (ho : D.Admissible o) (u : V) :
    (D.segIdx o u + 1 < D.segLen o (D.seg o u) ∧ D.seg o (P.σ u) = D.seg o u ∧
      D.segIdx o (P.σ u) = D.segIdx o u + 1) ∨
    (D.segIdx o u + 1 = D.segLen o (D.seg o u) ∧ D.seg o (P.σ u) = D.next (D.seg o u) ∧
      D.segIdx o (P.σ u) = 0) := by
  have hlt := D.pos_lt u
  rcases Nat.lt_or_ge (D.pos u + 1) (D.len (D.slot u)) with h | h
  · obtain ⟨h1, h2⟩ := D.step_in u h
    by_cases ha : o (D.slot u) ≤ D.pos u
    · have hb : o (D.slot u) ≤ D.pos u + 1 := by omega
      left
      simp only [seg, segIdx, segLen, h1, h2, ha, hb, ↓reduceIte]
      exact ⟨by omega, trivial, by omega⟩
    · by_cases hb : o (D.slot u) ≤ D.pos u + 1
      · right
        simp only [seg, segIdx, segLen, h1, h2, ha, hb, ↓reduceIte, next_prev]
        exact ⟨by omega, trivial, by omega⟩
      · left
        simp only [seg, segIdx, segLen, h1, h2, ha, hb, ↓reduceIte, next_prev]
        exact ⟨by omega, trivial, by omega⟩
  · have he : D.pos u + 1 = D.len (D.slot u) := by omega
    obtain ⟨h1, h2⟩ := D.step_out u he
    have ha : o (D.slot u) ≤ D.pos u := by have := ho (D.slot u); omega
    by_cases hb : o (D.next (D.slot u)) ≤ 0
    · right
      simp only [seg, segIdx, segLen, h1, h2, ha, hb, ↓reduceIte]
      exact ⟨by omega, trivial, by omega⟩
    · left
      simp only [seg, segIdx, segLen, h1, h2, ha, hb, ↓reduceIte, prev_next]
      exact ⟨by omega, trivial, by omega⟩

/-- A vertex lies in a window iff its segment index is below `w`; in slot coordinates this
depends on its own slot's offset only. -/
theorem segIdx_lt_w_iff (ho : D.Admissible o) (u : V) :
    D.segIdx o u < w ↔ o (D.slot u) ≤ D.pos u ∧ D.pos u < o (D.slot u) + w := by
  have := ho (D.prev (D.slot u))
  unfold segIdx
  split_ifs with h <;> omega

/-- The colouring: the left rule up to the cut `t s` of each window, the right rule after it. -/
def colour (u : V) : ZMod 3 :=
  if D.segIdx o u ≤ t (D.seg o u) then
    θ (D.prev (D.seg o u)) + (D.segLen o (D.prev (D.seg o u)) : ZMod 3) + (D.segIdx o u : ZMod 3)
  else θ (D.seg o u) + (D.segIdx o u : ZMod 3)

/-- The cuts: index `t s` of each window. -/
def cuts : Set V := {u | D.segIdx o u = t (D.seg o u)}

/-- After the cut, the colour is the segment rule. -/
theorem colour_of_lt {u : V} (h : t (D.seg o u) < D.segIdx o u) :
    D.colour o θ t u = θ (D.seg o u) + (D.segIdx o u : ZMod 3) := by
  simp only [colour, show ¬ D.segIdx o u ≤ t (D.seg o u) by omega, ↓reduceIte]

/-- Up to the cut, the colour is the previous segment's rule, continued. -/
theorem colour_of_le {u : V} (h : D.segIdx o u ≤ t (D.seg o u)) :
    D.colour o θ t u =
      θ (D.prev (D.seg o u)) + (D.segLen o (D.prev (D.seg o u)) : ZMod 3) +
        (D.segIdx o u : ZMod 3) := by
  simp only [colour, h, ↓reduceIte]

variable {D o} in
/-- Off the cuts, every step is `+1`. -/
theorem colour_step (ho : D.Admissible o) (ht : ∀ s, t s < w) (u : V)
    (hu : u ∉ D.cuts o t) : D.colour o θ t (P.σ u) = D.colour o θ t u + 1 := by
  simp only [cuts, Set.mem_ofPred_eq] at hu
  rcases D.seg_step ho u with ⟨-, h1, h2⟩ | ⟨h0, h1, h2⟩
  · unfold colour
    rw [h1, h2]
    by_cases hle : D.segIdx o u < t (D.seg o u)
    · simp only [show D.segIdx o u + 1 ≤ t (D.seg o u) by omega, hle.le, ↓reduceIte]
      push_cast; ring
    · simp only [show ¬ D.segIdx o u + 1 ≤ t (D.seg o u) by omega,
        show ¬ D.segIdx o u ≤ t (D.seg o u) by omega, ↓reduceIte]
      push_cast; ring
  · have := ht (D.seg o u)
    have := segLen_gt ho (D.seg o u)
    unfold colour
    rw [h1, h2, prev_next]
    simp only [Nat.zero_le, show ¬ D.segIdx o u ≤ t (D.seg o u) by omega, ↓reduceIte]
    rw [← h0]; push_cast; ring

variable {D o} in
/-- No two cuts are `σ`-adjacent. -/
theorem sep (ho : D.Admissible o) (ht : ∀ s, t s < w) (c : V) (hc : c ∈ D.cuts o t) :
    P.σ c ∉ D.cuts o t := by
  simp only [cuts, Set.mem_ofPred_eq] at hc ⊢
  have := ht (D.seg o c)
  have := segLen_gt ho (D.seg o c)
  rcases D.seg_step ho c with ⟨-, h1, h2⟩ | ⟨h0, -, -⟩
  · rw [h1, h2]; omega
  · omega

variable {D o} in
/-- **Construction.** With admissible offsets and cuts inside the windows, the cut lemma's
hypotheses reduce to the repair condition at each cut. -/
theorem cutColouring (ho : D.Admissible o) (ht : ∀ s, t s < w)
    (hrep : ∀ c ∈ D.cuts o t, D.colour o θ t (P.σ c) ≠ D.colour o θ t c + 1 →
      D.colour o θ t (P.mate c) = D.colour o θ t c + 1 ∧
      D.colour o θ t (P.mate (P.σ c)) = P.missingSucc (D.colour o θ t) c) :
    P.CutColouring (D.colour o θ t) (D.cuts o t) :=
  ⟨fun v hv => colour_step θ t ho ht v hv, fun c hc => sep t ho ht c hc, hrep⟩

variable {D o} in
/-- The colouring is domatic once every cut is repaired. -/
theorem isDomatic_colour (ho : D.Admissible o) (ht : ∀ s, t s < w)
    (hrep : ∀ c ∈ D.cuts o t, D.colour o θ t (P.σ c) ≠ D.colour o θ t c + 1 →
      D.colour o θ t (P.mate c) = D.colour o θ t c + 1 ∧
      D.colour o θ t (P.mate (P.σ c)) = P.missingSucc (D.colour o θ t) c) :
    P.IsDomatic (D.colour o θ t) :=
  P.isDomatic_of_cutColouring (cutColouring θ t ho ht hrep)

/-- The goal of the probability layer: admissible offsets, cuts inside the windows, and every cut
repaired by its partners. -/
def Good : Prop :=
  D.Admissible o ∧ (∀ s, t s < w) ∧
    ∀ c ∈ D.cuts o t, D.colour o θ t (P.σ c) ≠ D.colour o θ t c + 1 →
      D.colour o θ t (P.mate c) = D.colour o θ t c + 1 ∧
      D.colour o θ t (P.mate (P.σ c)) = P.missingSucc (D.colour o θ t) c

variable {D o θ t} in
theorem isDomatic_of_good (h : D.Good o θ t) : P.IsDomatic (D.colour o θ t) :=
  isDomatic_colour θ t h.1 h.2.1 h.2.2

end Slots

end CycleModel

end DomaticGirth
