import LeanProofs.QMiddleLevels.Data

/-!
# From sets of exponents to subspaces of `𝔽₂⁷`

`V = Fin 7 → ZMod 2`. A 7-bit number `n` is the vector `vec n` (bit `i` gives coordinate `i`), so XOR is addition
(`vec_xor`). `e j = vec (pw j)` is the vector of `α^j`. A set `S` of exponents gives the subspace
`W S = span {e j : j ∈ S}`; when the bit patterns `pw '' S` are closed under XOR of distinct elements, `W S` is exactly
`{0} ∪ {e j : j ∈ S}` (`mem_W_iff`), so it has `|S| + 1` elements and containment of subspaces is containment of
exponent sets.
-/

namespace QMiddleLevels

open Module Submodule

/-- The ambient space `𝔽₂⁷`. -/
abbrev V := Fin 7 → ZMod 2

/-- `α^j` as a 7-bit number. -/
def pw (j : Fin 127) : ℕ := pwTable.getD j 0

/-- Multiplication by `α` on 7-bit numbers: shift left, and reduce `x^7 = x + 1`. -/
def mulA (n : ℕ) : ℕ := if n < 64 then 2 * n else (2 * n - 128) ^^^ 3

theorem pw_pos_lt : ∀ j : Fin 127, 0 < pw j ∧ pw j < 128 := by decide +kernel

theorem pw_injective : Function.Injective pw := by
  intro a b h; revert a b; decide +kernel

theorem pw_succ : ∀ j : Fin 127, pw (j + 1) = mulA (pw j) := by decide +kernel

theorem mulA_xor : ∀ x y : Fin 128, mulA ((x : ℕ) ^^^ y) = mulA x ^^^ mulA y := by decide +kernel

/-- The vector with coordinates the first seven bits of `n`. -/
def vec (n : ℕ) : V := fun i => if n.testBit i then 1 else 0

theorem vec_xor (a b : ℕ) : vec (a ^^^ b) = vec a + vec b := by
  funext i
  simp only [vec, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem vec_inj {a b : ℕ} (ha : a < 128) (hb : b < 128) (h : vec a = vec b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have := congrFun h ⟨i, hi⟩
    simp only [vec] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · have h7 : 128 ≤ 2 ^ i := by
      calc 128 = 2 ^ 7 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- The vector of `α^j`. -/
def e (j : Fin 127) : V := vec (pw j)

theorem e_injective : Function.Injective e := fun a b h =>
  pw_injective (vec_inj (pw_pos_lt a).2 (pw_pos_lt b).2 h)

theorem vec_zero : vec 0 = 0 := by funext i; simp [vec]

theorem e_ne_zero (j : Fin 127) : e j ≠ 0 := by
  intro h
  have : pw j = 0 := vec_inj (pw_pos_lt j).2 (by norm_num) (by rw [vec_zero]; exact h)
  exact (pw_pos_lt j).1.ne' this

/-- Bit patterns of the elements of `S`. -/
def vs (S : Finset (Fin 127)) : Finset ℕ := S.image pw

/-- XOR-closure of a set of bit patterns (distinct pairs). -/
def ClosedV (T : Finset ℕ) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ^^^ y ∈ T

instance (T : Finset ℕ) : Decidable (ClosedV T) := by unfold ClosedV; infer_instance

/-- The subspace spanned by `{e j : j ∈ S}`. -/
def W (S : Finset (Fin 127)) : Submodule (ZMod 2) V := span (ZMod 2) (e '' S)

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

/-- For a closed `S`, the set `{0} ∪ e '' S` is already a subspace. -/
def Wc (S : Finset (Fin 127)) (hS : ClosedV (vs S)) : Submodule (ZMod 2) V where
  carrier := {v | v = 0 ∨ ∃ j ∈ S, e j = v}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro v w (rfl | ⟨a, ha, rfl⟩) (rfl | ⟨b, hb, rfl⟩)
    · exact Or.inl (add_zero 0)
    · exact Or.inr ⟨b, hb, (zero_add _).symm⟩
    · exact Or.inr ⟨a, ha, (add_zero _).symm⟩
    · by_cases hab : a = b
      · subst hab; left; funext i; exact zmod2_add_self _
      · have hx := hS (pw a) (Finset.mem_image_of_mem _ ha) (pw b) (Finset.mem_image_of_mem _ hb)
          (fun h => hab (pw_injective h))
        obtain ⟨c, hc, hc'⟩ := Finset.mem_image.mp hx
        exact Or.inr ⟨c, hc, by simp only [e, hc', vec_xor]⟩
  smul_mem' := by
    intro c v hv
    fin_cases c
    · exact Or.inl (zero_smul _ _)
    · change (1 : ZMod 2) • v ∈ _
      rwa [one_smul]

theorem W_eq_Wc (S : Finset (Fin 127)) (hS : ClosedV (vs S)) : W S = Wc S hS := by
  apply le_antisymm
  · exact span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact Or.inr ⟨j, hj, rfl⟩)
  · rintro v (rfl | ⟨j, hj, rfl⟩)
    · exact zero_mem _
    · exact subset_span ⟨j, hj, rfl⟩

theorem mem_W_iff {S : Finset (Fin 127)} (hS : ClosedV (vs S)) (v : V) :
    v ∈ W S ↔ v = 0 ∨ ∃ j ∈ S, e j = v := by
  rw [W_eq_Wc S hS]; rfl

theorem W_le_iff {S T : Finset (Fin 127)} (hS : ClosedV (vs S)) (hT : ClosedV (vs T)) :
    W S ≤ W T ↔ S ⊆ T := by
  constructor
  · intro h j hj
    rcases (mem_W_iff hT _).mp (h ((mem_W_iff hS _).mpr (Or.inr ⟨j, hj, rfl⟩))) with h0 | ⟨k, hk, hk'⟩
    · exact absurd h0 (e_ne_zero j)
    · rwa [← e_injective hk']
  · intro h; exact span_mono (Set.image_mono (by exact_mod_cast h))

theorem W_inj {S T : Finset (Fin 127)} (hS : ClosedV (vs S)) (hT : ClosedV (vs T)) (h : W S = W T) : S = T :=
  le_antisymm ((W_le_iff hS hT).mp h.le) ((W_le_iff hT hS).mp h.ge)

theorem card_W {S : Finset (Fin 127)} (hS : ClosedV (vs S)) : Nat.card (W S) = S.card + 1 := by
  classical
  have hset : ((W S : Set V)) = ↑(insert 0 (S.image e)) := by
    ext v; simp only [SetLike.mem_coe, mem_W_iff hS, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image]
  rw [← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [e_ne_zero]), Finset.card_image_of_injective _ e_injective]

theorem finrank_W {S : Finset (Fin 127)} (hS : ClosedV (vs S)) {r : ℕ} (h : S.card + 1 = 2 ^ r) :
    finrank (ZMod 2) (W S) = r := by
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W S)
  rw [card_W hS, h, Nat.card_zmod] at this
  exact (Nat.pow_right_injective (le_refl 2) this).symm

end QMiddleLevels
