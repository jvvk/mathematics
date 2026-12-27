import LeanProofs.CubeTiling.Supply

/-!
# Positions and slots

Outside labels are chosen in `ZMod N` and doubled, which gives even labels in `ZMod (2 N)`. Every slot
of `ZMod (2 N)` contains exactly one even label `2 j`; `posn z` is this `j`.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {N : ℕ} [NeZero N]

/-- Doubling, from `ZMod N` to `ZMod (2 N)`. -/
def dbl (N : ℕ) : ZMod N →+ ZMod (2 * N) :=
  ZMod.lift N ⟨(Int.castAddHom (ZMod (2 * N))).comp (AddMonoidHom.mulLeft 2), by
    have h : (2 : ZMod (2 * N)) * N = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
    simpa using h⟩

theorem dbl_int (k : ℤ) : dbl N (k : ZMod N) = 2 * (k : ZMod (2 * N)) := by
  simp [dbl, ZMod.lift_coe]

theorem dbl_injective : Function.Injective (dbl N) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective u
  rw [dbl_int] at hu
  have h1 : ((2 * k : ℤ) : ZMod (2 * N)) = 0 := by push_cast; exact hu
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 ⊢
  push_cast at h1
  exact (mul_dvd_mul_iff_left two_ne_zero).1 h1

theorem even_or (z : ZMod (2 * N)) : ∃ j : ZMod N, dbl N j = z ∨ dbl N j = -1 - z := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
  · exact ⟨a, Or.inl (by rw [dbl_int]; push_cast; ring)⟩
  · exact ⟨(-1 - a : ℤ), Or.inr (by rw [dbl_int]; push_cast; ring)⟩

theorem dbl_ne (i j : ZMod N) : dbl N i ≠ -1 - dbl N j := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
  rw [dbl_int, dbl_int]
  intro h
  have h1 : ((2 * a + 2 * b + 1 : ℤ) : ZMod (2 * N)) = 0 := by
    push_cast; linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  push_cast at h1
  have : (2 : ℤ) ∣ 2 * a + 2 * b + 1 := (Dvd.intro _ rfl).trans h1
  omega

/-- The `j` for which `2 j` lies in the slot of `z`. -/
noncomputable def posn (z : ZMod (2 * N)) : ZMod N := (even_or z).choose

theorem posn_spec (z : ZMod (2 * N)) : Same (dbl N (posn z)) z := (even_or z).choose_spec

theorem posn_eq {z : ZMod (2 * N)} {j : ZMod N} : posn z = j ↔ Same (dbl N j) z := by
  constructor
  · rintro rfl; exact posn_spec z
  · intro h
    apply dbl_injective
    rcases posn_spec z with a | a <;> rcases h with b | b
    · rw [a, b]
    · exact absurd (by rw [a, b]; ring) (dbl_ne (posn z) j)
    · exact absurd (by rw [a, b]) (dbl_ne (posn z) j)
    · rw [a, b]

theorem posn_dbl (j : ZMod N) : posn (dbl N j) = j := posn_eq.2 (Or.inl rfl)

theorem posn_same {z w : ZMod (2 * N)} : posn z = posn w ↔ Same z w := by
  rw [posn_eq]
  constructor
  · intro h
    rcases posn_spec w with a | a <;> rcases h with b | b
    · left; rw [← a, b]
    · right; rw [← a, b]; ring
    · right; rw [← b, a]
    · left; linear_combination b - a
  · rintro (rfl | rfl)
    · exact posn_spec _
    · rcases posn_spec w with a | a
      · right; rw [a]; ring
      · left; exact a

theorem posn_reflect (z : ZMod (2 * N)) : posn (-1 - z) = posn z := posn_same.2 (Or.inr rfl)

/-- Two different expressions `a z + b` are in the same slot for at most five `z`. -/
theorem same_card {M : ℕ} [NeZero M] {a a' : ℕ} {b b' : ZMod M} (ha : a = 1 ∨ a = 2)
    (ha' : a' = 1 ∨ a' = 2) (hne : (a, b) ≠ (a', b')) :
    #(univ.filter fun z : ZMod M => Same ((a : ZMod M) * z + b) (a' * z + b')) ≤ 5 := by
  classical
  have : (univ.filter fun z : ZMod M => Same ((a : ZMod M) * z + b) (a' * z + b')) ⊆
      (univ.filter fun z : ZMod M => (a : ZMod M) * z + b = a' * z + b') ∪
      univ.filter fun z : ZMod M => ((a + a' : ℕ) : ZMod M) * z = -1 - b - b' := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
    rcases hz with h | h
    · left; exact h
    · right; push_cast; linear_combination h
  have c1 : #(univ.filter fun z : ZMod M => (a : ZMod M) * z + b = a' * z + b') ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hz hw
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> push_cast at hz hw
    · exact absurd (by rw [add_left_cancel hz]) hne
    · linear_combination hw - hz
    · linear_combination hz - hw
    · exact absurd (by rw [add_left_cancel hz]) hne
  have c2 := card_mul_eq (a + a') (by omega) (-1 - b - b')
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  omega

/-- An expression `a z + b` meets a given slot for at most four `z`. -/
theorem posn_card {a : ℕ} {b : ZMod (2 * N)} (ha : a = 1 ∨ a = 2) (q : ZMod N) :
    #(univ.filter fun z : ZMod (2 * N) => posn ((a : ZMod (2 * N)) * z + b) = q) ≤ 4 := by
  classical
  have : (univ.filter fun z : ZMod (2 * N) => posn ((a : ZMod (2 * N)) * z + b) = q) ⊆
      (univ.filter fun z : ZMod (2 * N) => (a : ZMod (2 * N)) * z = dbl N q - b) ∪
      univ.filter fun z : ZMod (2 * N) => (a : ZMod (2 * N)) * z = -1 - dbl N q - b := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union, posn_eq] at hz ⊢
    rcases hz with h | h
    · left; linear_combination -h
    · right; linear_combination h
  have c1 := card_mul_eq a (by omega) (dbl N q - b)
  have c2 := card_mul_eq a (by omega) (-1 - dbl N q - b)
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  omega

end CubeTiling
