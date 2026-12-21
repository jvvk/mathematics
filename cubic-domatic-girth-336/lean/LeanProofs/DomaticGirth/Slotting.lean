/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth.Construction
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Every long-cycle model has a slot system

Layer (E) of `CycleModel.exists_colouring`, slotting half (`PROOF_largegirth.md`, Construction
step 1). Choose a representative `rep v` of each `σ`-cycle and its period `per`; vertex `v` is
`σ ^ pos0 v` of its representative. A cycle of length `L = k R + r ≥ 3 R` (`r < R`) is cut into
`k` arcs: `k - 3` of length `R`, then three that share the remaining `3 R + r` in thirds, each of
length in `[R, Lmax]` with `Lmax = R + ⌊(R + 1) / 3⌋` (`slotStart`, `slotLen_bounds`).

`slots`, `nonempty_slots`: if every `σ`-cycle has length at least `3 R` (in particular under
`Far K`, `K = 3 R`), a slot system exists.

Deviation from the working text: the text cuts a cycle into slots of length `R` and one last slot
of length in `[R, 2R)`; spreading the remainder over the last three slots caps every slot at
`Lmax ≈ 4R/3`, which lowers the girth scale from `4 R + w + 3` to `3 R`.
-/

@[expose] public section

namespace DomaticGirth

/-! ### Arithmetic of the cut of `[0, L)` into slots -/

/-- Where the last three slots begin on a cycle of length `L`: after `L / R - 3` slots of
length `R`. -/
def slotA (L : ℕ) : ℕ := (L / R - 3) * R

/-- The start of slot `j` on a cycle of length `L`: `j R` for the first `L / R - 3` slots; the
last three share the rest `[slotA L, L)` in thirds. Slot `L / R` starts at `L`. -/
def slotStart (L j : ℕ) : ℕ :=
  if j + 3 ≤ L / R then j * R
  else if j + 2 = L / R then slotA L + (L - slotA L) / 3
  else if j + 1 = L / R then slotA L + 2 * (L - slotA L) / 3
  else L

/-- The length of slot `j` on a cycle of length `L`. -/
def slotLen (L j : ℕ) : ℕ := slotStart L (j + 1) - slotStart L j

/-- The slot of position `x` on a cycle of length `L`. -/
def slotJ (L x : ℕ) : ℕ :=
  if x < slotA L then x / R
  else if x < slotA L + (L - slotA L) / 3 then L / R - 3
  else if x < slotA L + 2 * (L - slotA L) / 3 then L / R - 2
  else L / R - 1

theorem R_eq : R = 2950 := rfl

theorem Lmax_eq : Lmax = 3933 := rfl

theorem slotStart_zero {L : ℕ} (hL : 3 * R ≤ L) : slotStart L 0 = 0 := by
  unfold slotStart; rw [R_eq] at *; split_ifs <;> omega

/-- Every slot has length in `[R, Lmax]`; the slots tile `[0, L)` in order. -/
theorem slotLen_bounds {L j : ℕ} (hL : 3 * R ≤ L) (hj : j < L / R) :
    R ≤ slotLen L j ∧ slotLen L j ≤ Lmax ∧ slotStart L j + slotLen L j ≤ L ∧
      (slotStart L j + slotLen L j = L ↔ j + 1 = L / R) ∧
      slotStart L (j + 1) = slotStart L j + slotLen L j := by
  unfold slotLen slotStart slotA
  rw [R_eq, Lmax_eq] at *
  split_ifs <;> omega

theorem slotJ_spec {L x : ℕ} (hL : 3 * R ≤ L) (hx : x < L) :
    slotJ L x < L / R ∧ slotStart L (slotJ L x) ≤ x ∧
      x < slotStart L (slotJ L x) + slotLen L (slotJ L x) := by
  unfold slotLen slotJ slotStart slotA
  rw [R_eq] at *
  split_ifs <;> omega

theorem slotJ_unique {L x j : ℕ} (hL : 3 * R ≤ L) (hj : j < L / R) (h1 : slotStart L j ≤ x)
    (h2 : x < slotStart L j + slotLen L j) : slotJ L x = j := by
  unfold slotLen slotJ slotStart slotA at *
  rw [R_eq] at *
  split_ifs at h1 h2 ⊢ <;> omega

namespace CycleModel

variable {V : Type*} (P : CycleModel V)

/-! ### Representatives, periods, positions -/

/-- A chosen representative of the `σ`-cycle of `v`. -/
noncomputable def rep (v : V) : V := (Quot.mk P.σ.SameCycle v).out

theorem rep_eq_of_sameCycle {u v : V} (h : P.σ.SameCycle u v) : P.rep u = P.rep v := by
  unfold rep; rw [Quot.sound h]

theorem sameCycle_rep (v : V) : P.σ.SameCycle (P.rep v) v :=
  (Equiv.Perm.SameCycle.equivalence P.σ).eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _))

theorem rep_rep (v : V) : P.rep (P.rep v) = P.rep v :=
  P.rep_eq_of_sameCycle (P.sameCycle_rep v)

theorem rep_pow (v : V) (n : ℕ) : P.rep ((P.σ ^ n) v) = P.rep v :=
  P.rep_eq_of_sameCycle (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

variable [Finite V]

theorem exists_per (r : V) : ∃ n, 0 < n ∧ (P.σ ^ n) r = r :=
  ⟨orderOf P.σ, orderOf_pos P.σ, by rw [pow_orderOf_eq_one]; rfl⟩

open Classical in
/-- The length of the `σ`-cycle through `r`. -/
noncomputable def per (r : V) : ℕ := Nat.find (P.exists_per r)

theorem per_pos (r : V) : 0 < P.per r := by
  classical exact (Nat.find_spec (P.exists_per r)).1

theorem pow_per (r : V) : (P.σ ^ P.per r) r = r := by
  classical exact (Nat.find_spec (P.exists_per r)).2

theorem pow_mul_per (r : V) (q : ℕ) : (P.σ ^ (P.per r * q)) r = r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_per, ih]

theorem pow_mod_per (r : V) (n : ℕ) : (P.σ ^ n) r = (P.σ ^ (n % P.per r)) r := by
  conv_lhs => rw [← Nat.mod_add_div n (P.per r), pow_add, Equiv.Perm.mul_apply, pow_mul_per]

theorem pow_inj {r : V} {a b : ℕ} (ha : a < P.per r) (hb : b < P.per r)
    (h : (P.σ ^ a) r = (P.σ ^ b) r) : a = b := by
  classical
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_ge b a with h' | h'
    · exact (this hb ha h.symm h').symm
    · omega
  have hc : (P.σ ^ (b - a)) r = r := by
    apply (P.σ ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]
  exact absurd ⟨by omega, hc⟩ (Nat.find_min (P.exists_per r) (show b - a < P.per r by omega))

theorem exists_pos0 (v : V) : ∃ n, (P.σ ^ n) (P.rep v) = v :=
  (P.sameCycle_rep v).exists_nat_pow_eq

open Classical in
/-- The position of `v` on its cycle, counted from the representative. -/
noncomputable def pos0 (v : V) : ℕ := Nat.find (P.exists_pos0 v)

theorem pow_pos0 (v : V) : (P.σ ^ P.pos0 v) (P.rep v) = v := by
  classical exact Nat.find_spec (P.exists_pos0 v)

theorem pos0_lt (v : V) : P.pos0 v < P.per (P.rep v) := by
  classical
  have h := P.pow_pos0 v
  rw [pow_mod_per] at h
  exact lt_of_le_of_lt (Nat.find_min' (P.exists_pos0 v) h) (Nat.mod_lt _ (P.per_pos _))

theorem pos0_eq {v : V} {n : ℕ} (hn : n < P.per (P.rep v)) (h : (P.σ ^ n) (P.rep v) = v) :
    P.pos0 v = n :=
  P.pow_inj (P.pos0_lt v) hn ((P.pow_pos0 v).trans h.symm)

omit [Finite V] in
theorem rep_sigma (v : V) : P.rep (P.σ v) = P.rep v := by
  simpa using P.rep_pow v 1

/-- One step along `σ` advances the position by one, wrapping at the period. -/
theorem pos0_sigma (v : V) :
    (P.pos0 v + 1 < P.per (P.rep v) ∧ P.pos0 (P.σ v) = P.pos0 v + 1) ∨
    (P.pos0 v + 1 = P.per (P.rep v) ∧ P.pos0 (P.σ v) = 0) := by
  have hlt := P.pos0_lt v
  have hσ : (P.σ ^ (P.pos0 v + 1)) (P.rep v) = P.σ v := by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_pos0]
  rcases Nat.lt_or_ge (P.pos0 v + 1) (P.per (P.rep v)) with h | h
  · refine Or.inl ⟨h, P.pos0_eq (by rwa [rep_sigma]) ?_⟩
    rw [rep_sigma]; exact hσ
  · have he : P.pos0 v + 1 = P.per (P.rep v) := by omega
    refine Or.inr ⟨he, P.pos0_eq (by rw [rep_sigma]; exact P.per_pos _) ?_⟩
    rw [rep_sigma, pow_zero, Equiv.Perm.one_apply, ← hσ, he, pow_per]

/-- The position of `(σ ^ n) r` on the cycle of a representative `r`. -/
theorem pos0_pow {r : V} (hr : P.rep r = r) {n : ℕ} (hn : n < P.per r) :
    P.pos0 ((P.σ ^ n) r) = n := by
  apply P.pos0_eq
  · rwa [rep_pow, hr]
  · rw [rep_pow, hr]

/-! ### The slot system -/

/-- Slots: a representative `r` and a slot number `j < per r / R`. -/
def SlotIdx : Type _ := {p : V × ℕ // P.rep p.1 = p.1 ∧ p.2 < P.per p.1 / R}

variable {P}

theorem SlotIdx.ext' {s t : P.SlotIdx} (h1 : s.1.1 = t.1.1) (h2 : s.1.2 = t.1.2) : s = t :=
  Subtype.ext (Prod.ext h1 h2)

/-- The slot number following `j` on a cycle with `k` slots. -/
def succMod (k j : ℕ) : ℕ := if j + 1 < k then j + 1 else 0

/-- The slot number preceding `j` on a cycle with `k` slots. -/
def predMod (k j : ℕ) : ℕ := if j = 0 then k - 1 else j - 1

theorem succMod_lt {k j : ℕ} (h : j < k) : succMod k j < k := by
  unfold succMod; split_ifs <;> omega

theorem predMod_lt {k j : ℕ} (h : j < k) : predMod k j < k := by
  unfold predMod; split_ifs <;> omega

theorem predMod_succMod {k j : ℕ} (h : j < k) : predMod k (succMod k j) = j := by
  by_cases h1 : j + 1 < k
  · simp only [succMod, predMod, h1, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  · simp only [succMod, predMod, h1, ↓reduceIte]; omega

theorem succMod_predMod {k j : ℕ} (h : j < k) : succMod k (predMod k j) = j := by
  by_cases h1 : j = 0
  · simp only [predMod, succMod, h1, ↓reduceIte]; split_ifs <;> omega
  · simp only [predMod, succMod, h1, ↓reduceIte]; split_ifs <;> omega

/-- The slot following `s` on its cycle. -/
noncomputable def SlotIdx.nextFun (s : P.SlotIdx) : P.SlotIdx :=
  ⟨(s.1.1, succMod (P.per s.1.1 / R) s.1.2), s.2.1, succMod_lt s.2.2⟩

/-- The slot preceding `s` on its cycle. -/
noncomputable def SlotIdx.prevFun (s : P.SlotIdx) : P.SlotIdx :=
  ⟨(s.1.1, predMod (P.per s.1.1 / R) s.1.2), s.2.1, predMod_lt s.2.2⟩

/-- The successor permutation on slots. -/
noncomputable def SlotIdx.next : Equiv.Perm P.SlotIdx where
  toFun := SlotIdx.nextFun
  invFun := SlotIdx.prevFun
  left_inv s := SlotIdx.ext' rfl (predMod_succMod s.2.2)
  right_inv s := SlotIdx.ext' rfl (succMod_predMod s.2.2)

theorem SlotIdx.next_fst (s : P.SlotIdx) : (SlotIdx.next s).1.1 = s.1.1 := rfl

theorem SlotIdx.next_snd (s : P.SlotIdx) :
    (SlotIdx.next s).1.2 = succMod (P.per s.1.1 / R) s.1.2 := rfl

variable (P)

/-- The slot of `v`. -/
noncomputable def slotOf (hL : ∀ v, 3 * R ≤ P.per v) (v : V) : P.SlotIdx :=
  ⟨(P.rep v, slotJ (P.per (P.rep v)) (P.pos0 v)), P.rep_rep v,
    (slotJ_spec (hL _) (P.pos0_lt v)).1⟩

/-- **Slotting.** If every `σ`-cycle has length at least `3 R`, the cycles split into slots. -/
noncomputable def slots (hL : ∀ v, 3 * R ≤ P.per v) : P.Slots P.SlotIdx where
  base s := (P.σ ^ slotStart (P.per s.1.1) s.1.2) s.1.1
  len s := slotLen (P.per s.1.1) s.1.2
  next := SlotIdx.next
  slot := P.slotOf hL
  pos v := P.pos0 v - slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))
  pos_lt v := by
    have := slotJ_spec (hL _) (P.pos0_lt v)
    simp only [slotOf]; omega
  step_in v h := by
    have hR := R_eq
    simp only [slotOf] at h ⊢
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    have hb := slotLen_bounds (hL _) hs.1
    rcases P.pos0_sigma v with ⟨-, h2⟩ | ⟨h1, -⟩
    · have hj : slotJ (P.per (P.rep v)) (P.pos0 v + 1) = slotJ (P.per (P.rep v)) (P.pos0 v) :=
        slotJ_unique (hL _) hs.1 (by omega) (by omega)
      refine ⟨SlotIdx.ext' (P.rep_sigma v) ?_, ?_⟩
      · simp only [rep_sigma, h2, hj]
      · simp only [rep_sigma, h2, hj]; omega
    · omega
  step_out v h := by
    have hR := R_eq
    simp only [slotOf] at h ⊢
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    have hb := slotLen_bounds (hL _) hs.1
    rcases P.pos0_sigma v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- the next slot of the same lap
      have hk : slotJ (P.per (P.rep v)) (P.pos0 v) + 1 < P.per (P.rep v) / R := by
        by_contra hk
        have := hb.2.2.2.1.2 (by omega); omega
      have hb' := slotLen_bounds (hL _) hk
      have hj : slotJ (P.per (P.rep v)) (P.pos0 v + 1) =
          slotJ (P.per (P.rep v)) (P.pos0 v) + 1 :=
        slotJ_unique (hL _) hk (by omega) (by omega)
      refine ⟨SlotIdx.ext' (P.rep_sigma v) ?_, ?_⟩
      · change slotJ (P.per (P.rep (P.σ v))) (P.pos0 (P.σ v)) =
          succMod (P.per (P.rep v) / R) (slotJ (P.per (P.rep v)) (P.pos0 v))
        simp only [rep_sigma, h2, hj, succMod, hk, ↓reduceIte]
      · simp only [rep_sigma, h2, hj]; omega
    · -- wrapping to slot 0
      have hk : ¬ slotJ (P.per (P.rep v)) (P.pos0 v) + 1 < P.per (P.rep v) / R := by
        intro hk
        have := hb.2.2.2.1.1 (by omega); omega
      have h0 : 0 < P.per (P.rep v) / R := by have := hs.1; omega
      have hz := slotStart_zero (hL (P.rep v))
      have hj : slotJ (P.per (P.rep v)) 0 = 0 :=
        slotJ_unique (hL _) h0 (by omega) (by have := (slotLen_bounds (hL _) h0).1; omega)
      refine ⟨SlotIdx.ext' (P.rep_sigma v) ?_, ?_⟩
      · change slotJ (P.per (P.rep (P.σ v))) (P.pos0 (P.σ v)) =
          succMod (P.per (P.rep v) / R) (slotJ (P.per (P.rep v)) (P.pos0 v))
        simp only [rep_sigma, h2, hj, succMod, hk, ↓reduceIte]
      · simp only [rep_sigma, h2, hj, hz]
  slot_base s := by
    have hR := R_eq
    have hb := slotLen_bounds (hL _) s.2.2
    have hlt : slotStart (P.per s.1.1) s.1.2 < P.per s.1.1 := by omega
    refine SlotIdx.ext' ?_ ?_
    · simp only [slotOf, rep_pow, s.2.1]
    · simp only [slotOf, rep_pow, s.2.1, P.pos0_pow s.2.1 hlt]
      exact slotJ_unique (hL _) s.2.2 le_rfl (by omega)
  pos_base s := by
    have hR := R_eq
    have hb := slotLen_bounds (hL _) s.2.2
    have hlt : slotStart (P.per s.1.1) s.1.2 < P.per s.1.1 := by omega
    simp only [rep_pow, s.2.1, P.pos0_pow s.2.1 hlt,
      slotJ_unique (hL _) s.2.2 le_rfl (by omega), Nat.sub_self]
  pos_eq v := by
    have hs := slotJ_spec (hL _) (P.pos0_lt v)
    change (P.σ ^ (P.pos0 v - slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))))
      ((P.σ ^ slotStart (P.per (P.rep v)) (slotJ (P.per (P.rep v)) (P.pos0 v))) (P.rep v)) = v
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hs.2.1, pow_pos0]
  base_next s := by
    change (P.σ ^ slotLen (P.per s.1.1) s.1.2) ((P.σ ^ slotStart (P.per s.1.1) s.1.2) s.1.1) =
      (P.σ ^ slotStart (P.per s.1.1) (succMod (P.per s.1.1 / R) s.1.2)) s.1.1
    have hb := slotLen_bounds (hL _) s.2.2
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    by_cases h : s.1.2 + 1 < P.per s.1.1 / R
    · simp only [succMod, h, ↓reduceIte, hb.2.2.2.2, Nat.add_comm]
    · have hl : slotStart (P.per s.1.1) s.1.2 + slotLen (P.per s.1.1) s.1.2 = P.per s.1.1 :=
        hb.2.2.2.1.2 (by have := s.2.2; omega)
      simp only [succMod, h, ↓reduceIte, slotStart_zero (hL _), pow_zero, Equiv.Perm.one_apply]
      rw [Nat.add_comm, hl, pow_per]
  len_ge s := (slotLen_bounds (hL _) s.2.2).1
  len_le s := (slotLen_bounds (hL _) s.2.2).2.1

/-- Under `Far K`, every `σ`-cycle has length at least `K = 3 R`. -/
theorem per_ge_of_far (hP : P.Far K) (v : V) : 3 * R ≤ P.per v := by
  by_contra h
  have hK : P.per v < K := by simp only [K] at *; omega
  apply hP.cycle_long v (P.per v) (by have := P.per_pos v; omega)
    (by rw [Nat.abs_cast]; exact_mod_cast hK)
  rw [zpow_natCast, pow_per]

/-- **Slotting under `Far K`.** -/
theorem nonempty_slots (hP : P.Far K) : Nonempty (P.Slots P.SlotIdx) :=
  ⟨P.slots (P.per_ge_of_far hP)⟩

end CycleModel

end DomaticGirth
