import LeanProofs.Slit236.Pieces

/-!
# Stanley's Problems 236–237: balanced rotations of a word of increment `0` (for Lemma 4: each labelled cycle has
one canonical reading)

Write `s i` for the increment of the first `i` atoms of a word `l` of `k` atoms and increment `0`. The rotation
starting after `r` atoms is balanced exactly when `s r` is the least of `s 0, …, s (k-1)` (`bal_rotate_iff`), and the
balanced rotation then visits height `0` once for each `i < k` with `s i = s r` (`zeros_rotate`). So the number of
balanced rotations equals the number of height-`0` starts of any one of them (`card_balanced_rotations`): the cycle
lemma for words of increment `0`.
-/

namespace Slit236

variable {γ : Type*} {f : γ → ℤ}

/-- Increment of the first `i` atoms. -/
def ps (f : γ → ℤ) (l : List γ) (i : ℕ) : ℤ := inc f (l.take i)

/-- The number of height-`0` starts of a word. -/
def zeros (f : γ → ℤ) (u : List γ) : ℕ := ((Finset.range u.length).filter fun t => inc f (u.take t) = 0).card

lemma ps_rotate {l : List γ} (hl : inc f l = 0) {r : ℕ} (hr : r < l.length) {t : ℕ} (ht : t ≤ l.length) :
    inc f ((l.rotate r).take t) = ps f l ((r + t) % l.length) - ps f l r := by
  have hk : 0 < l.length := by omega
  rw [List.rotate_eq_drop_append_take hr.le, List.take_append]
  have hsplit : ps f l l.length = ps f l r + inc f (l.drop r) := by
    unfold ps; rw [List.take_length, ← inc_append, List.take_append_drop]
  have hfull : ps f l l.length = 0 := by unfold ps; rw [List.take_length]; exact hl
  rw [List.length_drop]
  by_cases h1 : t ≤ l.length - r
  · rw [show t - (l.length - r) = 0 by omega, List.take_zero, List.append_nil]
    by_cases h2 : r + t < l.length
    · rw [Nat.mod_eq_of_lt h2]
      unfold ps
      rw [show r + t = r + t from rfl, List.take_add, inc_append]; ring
    · have e : r + t = l.length := by omega
      rw [e, Nat.mod_self]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
      unfold ps at hsplit hfull ⊢
      simp only [List.take_zero, inc_nil]
      linarith
  · rw [List.take_of_length_le (by rw [List.length_drop]; omega), inc_append]
    have e : (r + t) % l.length = t - (l.length - r) := by
      rw [show r + t = (t - (l.length - r)) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e, List.take_take, min_eq_left (by omega)]
    unfold ps at hsplit hfull ⊢
    linarith

/-- **The balanced rotations start at the minima of the running increment.** -/
lemma bal_rotate_iff {l : List γ} (hl : inc f l = 0) {r : ℕ} (hr : r < l.length) :
    Bal f (l.rotate r) ↔ ∀ i < l.length, ps f l r ≤ ps f l i := by
  constructor
  · intro h i hi
    have := h.1 ((i + l.length - r) % l.length)
    rw [ps_rotate hl hr (Nat.mod_lt _ (by omega)).le] at this
    have e : (r + (i + l.length - r) % l.length) % l.length = i := by
      rw [Nat.add_mod_mod, show r + (i + l.length - r) = i + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    rw [e] at this; linarith
  · intro h
    refine ⟨fun t => ?_, ?_⟩
    · by_cases ht : t ≤ l.length
      · rw [ps_rotate hl hr ht]
        have := h _ (Nat.mod_lt (r + t) (by omega)); linarith
      · rw [List.take_of_length_le (by rw [List.length_rotate]; omega)]
        have := ps_rotate hl hr (le_refl l.length)
        rw [List.take_of_length_le (by rw [List.length_rotate])] at this
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]; simp
    · have := ps_rotate hl hr (le_refl l.length)
      rw [List.take_of_length_le (by rw [List.length_rotate])] at this
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]; simp

/-- A balanced rotation visits height `0` once for each position where `s` equals its value at the start. -/
lemma zeros_rotate {l : List γ} (hl : inc f l = 0) {r : ℕ} (hr : r < l.length) :
    zeros f (l.rotate r) = ((Finset.range l.length).filter fun i => ps f l i = ps f l r).card := by
  unfold zeros
  rw [List.length_rotate]
  refine Finset.card_nbij' (fun t => (r + t) % l.length) (fun i => (i + l.length - r) % l.length) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have := ps_rotate hl hr ht.1.le; rw [ht.2] at this; linarith
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [ps_rotate hl hr (Nat.mod_lt _ (by omega)).le]
    have e : (r + (i + l.length - r) % l.length) % l.length = i := by
      rw [Nat.add_mod_mod, show r + (i + l.length - r) = i + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi.1]
    rw [e, hi.2]; ring
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht
    show ((r + t) % l.length + l.length - r) % l.length = t
    have h1 : (r + t) % l.length + l.length - r ≡ t [MOD l.length] := by
      have : ((r + t) % l.length + l.length - r) + r = (r + t) % l.length + l.length := by
        have := Nat.mod_lt (r + t) (show 0 < l.length by omega); omega
      apply Nat.ModEq.add_right_cancel' r
      rw [this, add_comm t r]
      exact (Nat.mod_modEq _ _).add_right _ |>.trans (by simp [Nat.ModEq])
    rw [h1, Nat.mod_eq_of_lt ht.1]
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    show (r + (i + l.length - r) % l.length) % l.length = i
    rw [Nat.add_mod_mod, show r + (i + l.length - r) = i + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi.1]

open Classical in
/-- **The cycle lemma for increment `0`.** The balanced rotations number as many as the height-`0` starts of any
one of them. -/
theorem card_balanced_rotations {l : List γ} (hl : inc f l = 0) {r : ℕ} (hr : r < l.length)
    (hb : Bal f (l.rotate r)) :
    ((Finset.range l.length).filter fun r' => Bal f (l.rotate r')).card = zeros f (l.rotate r) := by
  rw [zeros_rotate hl hr]
  congr 1
  apply Finset.filter_congr
  intro r' hr'
  simp only [Finset.mem_range] at hr'
  have hmin := (bal_rotate_iff hl hr).1 hb
  constructor
  · intro hb'
    have := (bal_rotate_iff hl hr').1 hb'
    exact le_antisymm (this r hr) (hmin r' hr')
  · intro e
    exact (bal_rotate_iff hl hr').2 fun i hi => e ▸ hmin i hi

end Slit236
