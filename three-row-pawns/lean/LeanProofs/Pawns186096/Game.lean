import Mathlib

/-!
# The removing-pawns game (MathOverflow 186096): rules and P-positions

Pawns stand on a board with three rows `A, B, C` (encoded `0, 1, 2 : Fin 3`) and finitely many
columns. A move removes a nonempty set of pawns that all lie in one column, or all lie in one row
(gaps allowed). The player with no move loses (normal play).

Column order is irrelevant, so a position is a multiset of columns, each column being the set of rows
that still hold a pawn. Empty columns are allowed and play no role.

* `Move s t`: `t` arises from `s` by one legal move.
* `IsP s`: defined by well-founded recursion on the number of pawns:
  `s` is a P-position iff every move from `s` leads to a position that is not a P-position
  (`isP_iff`).
* `isP_iff_of_kernel`: if a family `U` of positions is closed under moves and `Q` is independent
  (no move from `Q` to `Q`) and absorbing (every `U`-position outside `Q` has a move into `Q`) on `U`,
  then `Q` is exactly the set of P-positions in `U`.
-/

namespace Pawns186096

/-- A column: the set of rows (`0 = A`, `1 = B`, `2 = C`) that still hold a pawn. -/
abbrev Col := Finset (Fin 3)

/-- A position: the multiset of its columns. -/
abbrev Pos := Multiset Col

/-- Number of pawns on the board. -/
def pawns (s : Pos) : ℕ := (s.map Finset.card).sum

/-- One legal move.
* `col`: in a column `x`, remove a nonempty set of pawns, leaving the strictly smaller column `y`.
* `row`: choose row `r` and a nonempty sub-multiset `T` of columns that all hold a pawn in row `r`;
  remove the row-`r` pawn from each of them. -/
inductive Move : Pos → Pos → Prop
  | col (s : Pos) (x y : Col) (hx : x ∈ s) (hyx : y ⊂ x) : Move s (y ::ₘ s.erase x)
  | row (s T : Pos) (r : Fin 3) (hT : T ≤ s) (hne : T ≠ 0) (hr : ∀ x ∈ T, r ∈ x) :
      Move s (s - T + T.map (fun x => x.erase r))

lemma pawns_add (s t : Pos) : pawns (s + t) = pawns s + pawns t := by
  simp [pawns]

lemma pawns_cons (x : Col) (s : Pos) : pawns (x ::ₘ s) = x.card + pawns s := by
  simp [pawns]

lemma pawns_map_erase (T : Pos) (r : Fin 3) (hr : ∀ x ∈ T, r ∈ x) :
    pawns (T.map (fun x => x.erase r)) + Multiset.card T = pawns T := by
  induction T using Multiset.induction_on with
  | empty => simp [pawns]
  | cons x T ih =>
    have hx : r ∈ x := hr x (Multiset.mem_cons_self x T)
    have ih' := ih (fun y hy => hr y (Multiset.mem_cons_of_mem hy))
    have h1 := Finset.card_erase_add_one hx
    simp only [Multiset.map_cons, pawns_cons, Multiset.card_cons] at ih' ⊢
    omega

/-- Every move removes at least one pawn. -/
theorem Move.pawns_lt {s t : Pos} (h : Move s t) : pawns t < pawns s := by
  cases h with
  | col x y hx hyx =>
    have hs : pawns s = x.card + pawns (s.erase x) := by
      conv_lhs => rw [← Multiset.cons_erase hx]
      exact pawns_cons _ _
    have := Finset.card_lt_card hyx
    rw [pawns_cons, hs]
    omega
  | row T r hT hne hr =>
    have hs : pawns s = pawns (s - T) + pawns T := by
      rw [← pawns_add, tsub_add_cancel_of_le hT]
    have hm := pawns_map_erase T r hr
    have hc : 0 < Multiset.card T := Multiset.card_pos.mpr hne
    rw [pawns_add, hs]
    omega

/-- P-positions, by well-founded recursion on the number of pawns. -/
def IsP : Pos → Prop :=
  (measure pawns).wf.fix (fun s ih => ∀ t, ∀ h : Move s t, ¬ ih t h.pawns_lt)

/-- `IsP` is well defined: it satisfies the defining recursion. -/
theorem isP_iff (s : Pos) : IsP s ↔ ∀ t, Move s t → ¬ IsP t := by
  unfold IsP
  rw [WellFounded.fix_eq]

/-- The recursion has only one solution: any predicate satisfying it is `IsP`. -/
theorem isP_unique (P : Pos → Prop) (hP : ∀ s, P s ↔ ∀ t, Move s t → ¬ P t) (s : Pos) :
    P s ↔ IsP s := by
  induction' hn : pawns s using Nat.strong_induction_on with n ih generalizing s
  subst hn
  rw [hP, isP_iff]
  constructor
  · intro h t ht hPt
    exact h t ht ((ih _ ht.pawns_lt t rfl).mpr hPt)
  · intro h t ht hPt
    exact h t ht ((ih _ ht.pawns_lt t rfl).mp hPt)

/-- Kernel criterion: on a move-closed family `U`, an independent and absorbing `Q` is the P-set. -/
theorem isP_iff_of_kernel (U Q : Pos → Prop)
    (hU : ∀ s t, U s → Move s t → U t)
    (hind : ∀ s t, U s → Q s → Move s t → ¬ Q t)
    (habs : ∀ s, U s → ¬ Q s → ∃ t, Move s t ∧ Q t) :
    ∀ s, U s → (IsP s ↔ Q s) := by
  intro s
  induction' hn : pawns s using Nat.strong_induction_on with n ih generalizing s
  subst hn
  intro hs
  rw [isP_iff]
  constructor
  · intro h
    by_contra hq
    obtain ⟨t, ht, hqt⟩ := habs s hs hq
    exact h t ht ((ih _ ht.pawns_lt t rfl (hU s t hs ht)).mpr hqt)
  · intro hq t ht hPt
    exact hind s t hs hq ht ((ih _ ht.pawns_lt t rfl (hU s t hs ht)).mp hPt)

end Pawns186096
