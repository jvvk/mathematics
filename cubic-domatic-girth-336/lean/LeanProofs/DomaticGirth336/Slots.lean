/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth.Slotting

/-!
# Slots, halves, candidate windows and girth separation

Working text: `gtfoc1-gera/domatic3/checks/codex-round3/result.md`, Section 1, "Slots and
independent variables" and "Separation" (Codex round 3; cold-checked in `STATUS.md`).

A slot system (`Slots P S B`) cuts every `σ`-cycle into consecutive slots of lengths in
`[2 W, B]` (`W = 84`), at least two per cycle. Slot `s` has left half `[0, mid s)` and right half
`[mid s, len s)`, `mid s = len s / 2`; its two candidate windows are the last `W` positions of the
left half and the first `W` of the right half (`candStart`). The *phase index* of a vertex is the
slot boundary its colour rule is anchored at: its own slot's start (left half) or the next slot's
start (right half). The *block* of a boundary is the set of vertices with that phase index.

`slots`: every `σ`-cycle of length `L ≥ 4 W` splits into `L / (2 W)` slots, all of length `2 W`
except the last two, which share the rest; their lengths are at most `3 W`, and at most `3 W - 1`
when `L` is even.

Separation under `Far (W + B + 1)`: a partner of a window vertex lies outside the window's slot and
outside the two blocks touching it (`slot_mate_win_ne`, `phaseIdx_mate_win_ne`); partners of two
window vertices of one window lie in different slots and different blocks (`mate_win_sep`).
-/

@[expose] public section

namespace DomaticGirth336

open DomaticGirth

/-- The window length. -/
def W : ℕ := 84

theorem W_eq : W = 84 := rfl

/-! ### Arithmetic of the cut of `[0, L)` into slots -/

/-- The number of slots on a cycle of length `L`. -/
def slotQ (L : ℕ) : ℕ := L / (2 * W)

/-- Where the last two slots begin. -/
def slotA (L : ℕ) : ℕ := (slotQ L - 2) * (2 * W)

/-- The start of slot `j` on a cycle of length `L`. -/
def slotStart (L j : ℕ) : ℕ :=
  if j + 2 ≤ slotQ L then j * (2 * W)
  else if j + 1 = slotQ L then slotA L + (L - slotA L) / 2
  else L

/-- The length of slot `j`. -/
def slotLen (L j : ℕ) : ℕ := slotStart L (j + 1) - slotStart L j

/-- The slot of position `x`. -/
def slotJ (L x : ℕ) : ℕ :=
  if x < slotA L then x / (2 * W)
  else if x < slotA L + (L - slotA L) / 2 then slotQ L - 2
  else slotQ L - 1

theorem slotStart_zero {L : ℕ} (hL : 4 * W ≤ L) : slotStart L 0 = 0 := by
  unfold slotStart slotQ slotA; rw [W_eq] at *; split_ifs <;> omega

theorem two_le_slotQ {L : ℕ} (hL : 4 * W ≤ L) : 2 ≤ slotQ L := by
  unfold slotQ; rw [W_eq] at *; omega

/-- Every slot has length in `[2 W, 3 W]` (at most `3 W - 1` if `L` is even); the slots tile
`[0, L)` in order. -/
theorem slotLen_bounds {L j : ℕ} (hL : 4 * W ≤ L) (hj : j < slotQ L) :
    2 * W ≤ slotLen L j ∧ slotLen L j ≤ 3 * W ∧ (L % 2 = 0 → slotLen L j + 1 ≤ 3 * W) ∧
      slotStart L j + slotLen L j ≤ L ∧
      (slotStart L j + slotLen L j = L ↔ j + 1 = slotQ L) ∧
      slotStart L (j + 1) = slotStart L j + slotLen L j := by
  unfold slotLen slotStart slotA slotQ at *
  rw [W_eq] at *
  split_ifs <;> omega

theorem slotJ_spec {L x : ℕ} (hL : 4 * W ≤ L) (hx : x < L) :
    slotJ L x < slotQ L ∧ slotStart L (slotJ L x) ≤ x ∧
      x < slotStart L (slotJ L x) + slotLen L (slotJ L x) := by
  unfold slotLen slotJ slotStart slotA slotQ at *
  rw [W_eq] at *
  split_ifs <;> omega

theorem slotJ_unique {L x j : ℕ} (hL : 4 * W ≤ L) (hj : j < slotQ L) (h1 : slotStart L j ≤ x)
    (h2 : x < slotStart L j + slotLen L j) : slotJ L x = j := by
  unfold slotLen slotJ slotStart slotA slotQ at *
  rw [W_eq] at *
  split_ifs at h1 h2 ⊢ <;> omega

namespace CycleModel

open DomaticGirth.CycleModel

variable {V : Type*}

/-- A slot system: the `σ`-cycles cut into consecutive slots of lengths in `[2 W, B]`, at least
two per cycle. -/
structure Slots (P : CycleModel V) (S : Type*) (B : ℕ) where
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
  len_ge : ∀ s, 2 * W ≤ len s
  len_le : ∀ s, len s ≤ B
  next_ne : ∀ s, next s ≠ s

section Slotting

variable [Finite V] (P : CycleModel V)

/-- Slots: a representative `r` and a slot number `j < per r / (2 W)`. -/
def Idx : Type _ := {p : V × ℕ // P.rep p.1 = p.1 ∧ p.2 < slotQ (P.per p.1)}

variable {P}

theorem Idx.ext' {s t : Idx P} (h1 : s.1.1 = t.1.1) (h2 : s.1.2 = t.1.2) : s = t :=
  Subtype.ext (Prod.ext h1 h2)

/-- The successor permutation on slots. -/
noncomputable def Idx.next : Equiv.Perm (Idx P) where
  toFun s := ⟨(s.1.1, succMod (slotQ (P.per s.1.1)) s.1.2), s.2.1, succMod_lt s.2.2⟩
  invFun s := ⟨(s.1.1, predMod (slotQ (P.per s.1.1)) s.1.2), s.2.1, predMod_lt s.2.2⟩
  left_inv s := Idx.ext' rfl (predMod_succMod s.2.2)
  right_inv s := Idx.ext' rfl (succMod_predMod s.2.2)

variable (P)

/-- The slot of `v`. -/
noncomputable def slotOf (hL : ∀ v, 4 * W ≤ P.per v) (v : V) : Idx P :=
  ⟨(P.rep v, slotJ (P.per (P.rep v)) (P.pos0 v)), P.rep_rep v,
    (slotJ_spec (hL _) (P.pos0_lt v)).1⟩

/-- **Slotting.** If every `σ`-cycle has length at least `4 W`, the cycles split into slots of
lengths in `[2 W, B]`, provided `B ≥ 3 W`, or `B ≥ 3 W - 1` and every cycle has even length. -/
noncomputable def slots (B : ℕ) (hL : ∀ v, 4 * W ≤ P.per v)
    (hB : ∀ v, 3 * W ≤ B ∨ (P.per v % 2 = 0 ∧ 3 * W ≤ B + 1)) : Slots P (Idx P) B where
  base s := (P.σ ^ slotStart (P.per s.1.1) s.1.2) s.1.1
  len s := slotLen (P.per s.1.1) s.1.2
  next := Idx.next
  slot := slotOf P hL
  pos v := P.pos0 v - slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))
  pos_lt v := by
    have := slotJ_spec (hL _) (P.pos0_lt v)
    simp only [slotOf]; omega
  step_in v h := by
    simp only [slotOf] at h ⊢
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    have hb := slotLen_bounds (hL _) hs.1
    rcases P.pos0_sigma v with ⟨-, h2⟩ | ⟨h1, -⟩
    · have hj : slotJ (P.per (P.rep v)) (P.pos0 v + 1) = slotJ (P.per (P.rep v)) (P.pos0 v) :=
        slotJ_unique (hL _) hs.1 (by omega) (by omega)
      refine ⟨Idx.ext' (P.rep_sigma v) ?_, ?_⟩
      · simp only [rep_sigma, h2, hj]
      · simp only [rep_sigma, h2, hj]; omega
    · omega
  step_out v h := by
    simp only [slotOf] at h ⊢
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    have hb := slotLen_bounds (hL _) hs.1
    rcases P.pos0_sigma v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk : slotJ (P.per (P.rep v)) (P.pos0 v) + 1 < slotQ (P.per (P.rep v)) := by
        by_contra hk
        have := hb.2.2.2.2.1.2 (by omega); omega
      have hb' := slotLen_bounds (hL _) hk
      have hj : slotJ (P.per (P.rep v)) (P.pos0 v + 1) =
          slotJ (P.per (P.rep v)) (P.pos0 v) + 1 :=
        slotJ_unique (hL _) hk (by omega) (by omega)
      refine ⟨Idx.ext' (P.rep_sigma v) ?_, ?_⟩
      · change slotJ (P.per (P.rep (P.σ v))) (P.pos0 (P.σ v)) =
          succMod (slotQ (P.per (P.rep v))) (slotJ (P.per (P.rep v)) (P.pos0 v))
        simp only [rep_sigma, h2, hj, succMod, hk, ↓reduceIte]
      · simp only [rep_sigma, h2, hj]; omega
    · have hk : ¬ slotJ (P.per (P.rep v)) (P.pos0 v) + 1 < slotQ (P.per (P.rep v)) := by
        intro hk
        have := hb.2.2.2.2.1.1 (by omega); omega
      have h0 : 0 < slotQ (P.per (P.rep v)) := by have := hs.1; omega
      have hz := slotStart_zero (hL (P.rep v))
      have hj : slotJ (P.per (P.rep v)) 0 = 0 :=
        slotJ_unique (hL _) h0 (by omega) (by have := (slotLen_bounds (hL _) h0).1; omega)
      refine ⟨Idx.ext' (P.rep_sigma v) ?_, ?_⟩
      · change slotJ (P.per (P.rep (P.σ v))) (P.pos0 (P.σ v)) =
          succMod (slotQ (P.per (P.rep v))) (slotJ (P.per (P.rep v)) (P.pos0 v))
        simp only [rep_sigma, h2, hj, succMod, hk, ↓reduceIte]
      · simp only [rep_sigma, h2, hj, hz]
  slot_base s := by
    have hb := slotLen_bounds (hL _) s.2.2
    have hlt : slotStart (P.per s.1.1) s.1.2 < P.per s.1.1 := by have := len_pos_aux hb; omega
    refine Idx.ext' ?_ ?_
    · simp only [slotOf, rep_pow, s.2.1]
    · simp only [slotOf, rep_pow, s.2.1, P.pos0_pow s.2.1 hlt]
      exact slotJ_unique (hL _) s.2.2 le_rfl (by have := len_pos_aux hb; omega)
  pos_base s := by
    have hb := slotLen_bounds (hL _) s.2.2
    have hlt : slotStart (P.per s.1.1) s.1.2 < P.per s.1.1 := by have := len_pos_aux hb; omega
    simp only [slotOf, rep_pow, s.2.1, P.pos0_pow s.2.1 hlt,
      slotJ_unique (hL _) s.2.2 le_rfl (by have := len_pos_aux hb; omega), Nat.sub_self]
  pos_eq v := by
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    change (P.σ ^ (P.pos0 v - slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))))
      ((P.σ ^ slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))) (P.rep v)) = v
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hs.2.1, pow_pos0]
  base_next s := by
    change (P.σ ^ slotLen (P.per s.1.1) s.1.2) ((P.σ ^ slotStart (P.per s.1.1) s.1.2) s.1.1) =
      (P.σ ^ slotStart (P.per s.1.1) (succMod (slotQ (P.per s.1.1)) s.1.2)) s.1.1
    have hb := slotLen_bounds (hL _) s.2.2
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    by_cases h : s.1.2 + 1 < slotQ (P.per s.1.1)
    · simp only [succMod, h, ↓reduceIte, hb.2.2.2.2.2, Nat.add_comm]
    · have hl : slotStart (P.per s.1.1) s.1.2 + slotLen (P.per s.1.1) s.1.2 = P.per s.1.1 :=
        hb.2.2.2.2.1.2 (by have := s.2.2; omega)
      simp only [succMod, h, ↓reduceIte, slotStart_zero (hL _), pow_zero, Equiv.Perm.one_apply]
      rw [Nat.add_comm, hl, pow_per]
  len_ge s := (slotLen_bounds (hL _) s.2.2).1
  len_le s := by
    have hb := slotLen_bounds (hL _) s.2.2
    rcases hB s.1.1 with h | ⟨he, h⟩
    · exact hb.2.1.trans h
    · have := hb.2.2.1 he; omega
  next_ne s := by
    intro h
    have h2 : succMod (slotQ (P.per s.1.1)) s.1.2 = s.1.2 := congrArg (fun t : Idx P => t.1.2) h
    have hq := two_le_slotQ (hL s.1.1)
    have := s.2.2
    unfold succMod at h2; split_ifs at h2 <;> omega
where
  len_pos_aux {L j : ℕ} (hb : 2 * W ≤ slotLen L j ∧ slotLen L j ≤ 3 * W ∧
      (L % 2 = 0 → slotLen L j + 1 ≤ 3 * W) ∧ slotStart L j + slotLen L j ≤ L ∧
      (slotStart L j + slotLen L j = L ↔ j + 1 = slotQ L) ∧
      slotStart L (j + 1) = slotStart L j + slotLen L j) : 0 < slotLen L j := by
    have := hb.1; rw [W_eq] at this; omega

end Slotting

namespace Slots

variable {P : CycleModel V} {S : Type*} {B : ℕ} (D : Slots P S B)

/-- The slot before `s`. -/
def prev (s : S) : S := D.next.symm s

@[simp] theorem next_prev (s : S) : D.next (D.prev s) = s := D.next.apply_symm_apply s

@[simp] theorem prev_next (s : S) : D.prev (D.next s) = s := D.next.symm_apply_apply s

/-- The end of the left half. -/
def mid (s : S) : ℕ := D.len s / 2

/-- The start of a candidate window: `side = false` is the left one, `true` the right one. -/
def candStart (s : S) (side : Bool) : ℕ := if side then D.mid s else D.mid s - W

theorem candStart_add_le (s : S) (side : Bool) : D.candStart s side + W ≤ D.len s := by
  have := D.len_ge s
  unfold candStart mid; rw [W_eq] at *; split_ifs <;> omega

theorem le_candStart (s : S) (side : Bool) :
    D.mid s ≤ D.candStart s side + W ∧ D.candStart s side ≤ D.mid s := by
  have := D.len_ge s
  unfold candStart mid; rw [W_eq] at *; split_ifs <;> omega

/-- Vertex `i` of a candidate window. -/
def win (s : S) (side : Bool) (i : ℕ) : V := (P.σ ^ (D.candStart s side + i)) (D.base s)

/-- The phase index of `u`: the slot whose start anchors its colour rule. -/
def phaseIdx (u : V) : S := if D.pos u < D.mid (D.slot u) then D.slot u else D.next (D.slot u)

/-- The offset of `u` from the base of its phase index. -/
def bc (u : V) : ℤ :=
  if D.pos u < D.mid (D.slot u) then (D.pos u : ℤ) else (D.pos u : ℤ) - D.len (D.slot u)

theorem zpow_pos_base (u : V) : (P.σ ^ (D.pos u : ℤ)) (D.base (D.slot u)) = u := by
  rw [zpow_natCast]; exact D.pos_eq u

theorem base_next_zpow (s : S) : (P.σ ^ (D.len s : ℤ)) (D.base s) = D.base (D.next s) := by
  rw [zpow_natCast]; exact D.base_next s

theorem zpow_zpow (i j : ℤ) (x : V) : (P.σ ^ i) ((P.σ ^ j) x) = (P.σ ^ (i + j)) x := by
  rw [← Equiv.Perm.mul_apply, ← zpow_add]

/-- Every vertex is `σ ^ bc` of the base of its phase index. -/
theorem zpow_bc (u : V) : (P.σ ^ D.bc u) (D.base (D.phaseIdx u)) = u := by
  unfold bc phaseIdx
  split_ifs with h
  · exact D.zpow_pos_base u
  · rw [← D.base_next_zpow, zpow_zpow, sub_add_cancel, D.zpow_pos_base]

theorem bc_bounds (u : V) :
    (D.pos u < D.mid (D.slot u) ∧ D.phaseIdx u = D.slot u ∧ 0 ≤ D.bc u ∧
        D.bc u < D.mid (D.slot u)) ∨
      (D.mid (D.slot u) ≤ D.pos u ∧ D.phaseIdx u = D.next (D.slot u) ∧
        (D.mid (D.slot u) : ℤ) - D.len (D.slot u) ≤ D.bc u ∧ D.bc u < 0) := by
  have := D.pos_lt u
  unfold bc phaseIdx
  split_ifs with h
  · left; exact ⟨h, rfl, by omega, by exact_mod_cast h⟩
  · right; refine ⟨by omega, rfl, by push_cast; omega, by push_cast; omega⟩

/-- The span of a block: the right half of the previous slot and the left half of this one. -/
theorem bc_range (u : V) :
    (D.mid (D.prev (D.phaseIdx u)) : ℤ) - D.len (D.prev (D.phaseIdx u)) ≤ D.bc u ∧
      D.bc u < D.mid (D.phaseIdx u) := by
  rcases D.bc_bounds u with ⟨-, he, h1, h2⟩ | ⟨-, he, h1, h2⟩
  · rw [he]
    have := D.len_ge (D.prev (D.slot u))
    unfold mid at *; constructor <;> omega
  · rw [he, prev_next]
    constructor
    · exact h1
    · have : (0 : ℤ) ≤ D.mid (D.next (D.slot u)) := by omega
      omega

/-- Two vertices with the same phase index are fewer than `B` steps apart. -/
theorem exists_zpow_of_phaseIdx {x y : V} (h : D.phaseIdx x = D.phaseIdx y) :
    ∃ j : ℤ, |j| + 1 ≤ B ∧ y = (P.σ ^ j) x := by
  refine ⟨D.bc y - D.bc x, ?_, ?_⟩
  · have hx := D.bc_range x
    have hy := D.bc_range y
    rw [h] at hx
    have l1 := D.len_le (D.phaseIdx y)
    have l2 := D.len_le (D.prev (D.phaseIdx y))
    unfold mid at *
    have : |D.bc y - D.bc x| ≤ (B : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    omega
  · calc y = (P.σ ^ D.bc y) (D.base (D.phaseIdx y)) := (D.zpow_bc y).symm
      _ = (P.σ ^ (D.bc y - D.bc x)) ((P.σ ^ D.bc x) (D.base (D.phaseIdx x))) := by
          rw [zpow_zpow, sub_add_cancel, h]
      _ = _ := by rw [D.zpow_bc x]

/-- Two vertices of one slot are fewer than `B` steps apart. -/
theorem exists_zpow_of_slot {x y : V} (h : D.slot x = D.slot y) :
    ∃ j : ℤ, |j| + 1 ≤ B ∧ y = (P.σ ^ j) x := by
  refine ⟨(D.pos y : ℤ) - D.pos x, ?_, ?_⟩
  · have hx := D.pos_lt x
    have hy := D.pos_lt y
    have hl := D.len_le (D.slot y)
    rw [h] at hx
    have : |(D.pos y : ℤ) - D.pos x| ≤ (B : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    omega
  · calc y = (P.σ ^ (D.pos y : ℤ)) (D.base (D.slot y)) := (D.zpow_pos_base y).symm
      _ = (P.σ ^ ((D.pos y : ℤ) - D.pos x)) ((P.σ ^ (D.pos x : ℤ)) (D.base (D.slot x))) := by
          rw [zpow_zpow, sub_add_cancel, h]
      _ = _ := by rw [D.zpow_pos_base x]

theorem win_eq (s : S) (side : Bool) (i : ℕ) :
    D.win s side i = (P.σ ^ ((D.candStart s side + i : ℕ) : ℤ)) (D.base s) := by
  rw [win, zpow_natCast]

/-- Window vertices: slot and position. -/
theorem slot_pos_win (s : S) (side : Bool) {i : ℕ} (hi : i < W) :
    D.slot (D.win s side i) = s ∧ D.pos (D.win s side i) = D.candStart s side + i := by
  have h := D.candStart_add_le s side
  suffices ∀ n, n < D.len s → D.slot ((P.σ ^ n) (D.base s)) = s ∧
      D.pos ((P.σ ^ n) (D.base s)) = n from this _ (by omega)
  intro n hn
  induction n with
  | zero => simp [D.slot_base, D.pos_base]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have := D.step_in ((P.σ ^ n) (D.base s)) (by rw [h1, h2]; omega)
    rw [pow_succ', Equiv.Perm.mul_apply, this.1, this.2, h1, h2]
    exact ⟨rfl, rfl⟩

/-! ### Separation under `Far (W + B + 1)` -/

variable (hP : P.Far (W + B + 1))
include hP

/-- A partner of a window vertex is not in the window's slot. -/
theorem slot_mate_win_ne (s : S) (side : Bool) {i : ℕ} (hi : i < W) :
    D.slot (P.mate (D.win s side i)) ≠ s := by
  intro h
  obtain ⟨h1, -⟩ := D.slot_pos_win s side hi
  obtain ⟨j, hj, he⟩ := D.exists_zpow_of_slot (h1.trans h.symm)
  exact hP.mate_far _ j (by push_cast; omega) he.symm

/-- A partner of a window vertex is in neither block touching the window's slot. -/
theorem phaseIdx_mate_win_ne (s : S) (side : Bool) {i : ℕ} (hi : i < W) :
    D.phaseIdx (P.mate (D.win s side i)) ≠ s ∧
      D.phaseIdx (P.mate (D.win s side i)) ≠ D.next s := by
  set u := P.mate (D.win s side i)
  have hc := D.le_candStart s side
  have hr := D.bc_range u
  have hv := D.win_eq s side i
  have ls := D.len_le s
  have ls' := D.len_ge s
  constructor
  · intro h
    rw [h] at hr
    have lp := D.len_le (D.prev s)
    have hu : u = (P.σ ^ (D.bc u - ((D.candStart s side + i : ℕ) : ℤ))) (D.win s side i) := by
      rw [hv, zpow_zpow, sub_add_cancel, ← h, D.zpow_bc]
    refine hP.mate_far _ _ ?_ hu.symm
    unfold mid at *
    have : |D.bc u - ((D.candStart s side + i : ℕ) : ℤ)| ≤ (W : ℤ) + B - 1 := by
      rw [abs_le]; push_cast; rw [W_eq] at *; constructor <;> omega
    push_cast at this ⊢; omega
  · intro h
    rw [h, prev_next] at hr
    have ln := D.len_le (D.next s)
    have hu : u = (P.σ ^ (D.bc u + D.len s - ((D.candStart s side + i : ℕ) : ℤ)))
        (D.win s side i) := by
      rw [hv, zpow_zpow, sub_add_cancel, ← zpow_zpow, D.base_next_zpow, ← h, D.zpow_bc]
    refine hP.mate_far _ _ ?_ hu.symm
    unfold mid at *
    have : |D.bc u + D.len s - ((D.candStart s side + i : ℕ) : ℤ)| ≤ (W : ℤ) + B - 1 := by
      rw [abs_le]; push_cast; rw [W_eq] at *; constructor <;> omega
    push_cast at this ⊢; omega

/-- Partners of two vertices of one window lie in different slots and different blocks. -/
theorem mate_win_sep (s : S) (side : Bool) {i j : ℕ} (hi : i < W) (hj : j < W) (hij : i ≠ j) :
    D.slot (P.mate (D.win s side i)) ≠ D.slot (P.mate (D.win s side j)) ∧
      D.phaseIdx (P.mate (D.win s side i)) ≠ D.phaseIdx (P.mate (D.win s side j)) := by
  have hvj : D.win s side j = (P.σ ^ ((j : ℤ) - i)) (D.win s side i) := by
    rw [D.win_eq, D.win_eq, zpow_zpow]; congr 2; push_cast; ring
  have key : ∀ d : ℤ, |d| + 1 ≤ B →
      P.mate (D.win s side j) ≠ (P.σ ^ d) (P.mate (D.win s side i)) := by
    intro d hd he
    rw [hvj] at he
    refine hP.two_mates_far _ ((j : ℤ) - i) d (Or.inl (by omega)) ?_ he
    have : |(j : ℤ) - i| ≤ (W : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    push_cast; omega
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := D.exists_zpow_of_slot h
    exact key d hd he
  · intro h
    obtain ⟨d, hd, he⟩ := D.exists_zpow_of_phaseIdx h
    exact key d hd he

end Slots

end CycleModel

end DomaticGirth336
