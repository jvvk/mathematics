import Mathlib

/-!
# Section 4, Step 4: the cancellations of classes `K` and `L`, as identities

After Step 3 the permutations of the `S`-points and of the `R`-points of a set `X` are counted by `|S|! |R|!`; the note
reads them as two words `U` (the `S`-points) and `V` (the `R`-points). With `f y` the point factor of an `R`-point,
`T f X` is the signed count of the pairs of words `(U, V)` using the points of `X` once each (`Y` is the set of letters
of `V`), and `TV f X` is the part with `U` empty.

The involutions of class `K` move the first letter of `U` (then of `V`) to an extra point and back. What they prove are
the identities

* `T_split`: `T X = ∑_{s ∈ X} T (X - s) + TV X` (take the first letter of a nonempty `U` off as the extra `S`-point);
* `TV_split`: `TV X = ∑_{r ∈ X} f r · TV (X - r)` for nonempty `X` (the same with `V` and an extra `R`-point),

and the class `L` involution (flip `ε` at the extra point if it has no `A`-mark, otherwise `δ` if it has no `B`-mark)
proves `colour_sum`: summed over the four colours of the extra point, coefficient times point factor is `4` when the
point carries both marks and `0` otherwise. This file states and proves these identities; `Step4c.lean` assembles
them in the note's order.
-/

namespace Commutator84.Step4

open Finset

variable {α : Type*} [DecidableEq α]

/-- Pairs of words `(U, V)` on `X`, `V` on `Y`, signed by the factors of the letters of `V`. -/
def T (f : α → ℤ) (X : Finset α) : ℤ := ∑ Y ∈ X.powerset, ((X \ Y).card.factorial * Y.card.factorial : ℕ) * ∏ y ∈ Y, f y

/-- The pairs with `U` empty. -/
def TV (f : α → ℤ) (X : Finset α) : ℤ := (X.card.factorial : ℕ) * ∏ y ∈ X, f y

lemma sdiff_erase_comm (X Y : Finset α) (s : α) : (X.erase s) \ Y = (X \ Y).erase s := by
  ext x; simp only [mem_sdiff, mem_erase]; tauto

/-- **Class `K`, the `U`-move.** A nonempty `U` loses its first letter to an extra `S`-point. -/
theorem T_split (f : α → ℤ) (X : Finset α) : T f X = ∑ s ∈ X, T f (X.erase s) + TV f X := by
  unfold T TV
  have hswap : ∑ s ∈ X, ∑ Y ∈ (X.erase s).powerset,
      (((X.erase s) \ Y).card.factorial * Y.card.factorial : ℕ) * ∏ y ∈ Y, f y =
      ∑ Y ∈ X.powerset, ∑ s ∈ X \ Y, ((((X \ Y).card - 1).factorial * Y.card.factorial : ℕ) : ℤ) * ∏ y ∈ Y, f y := by
    rw [Finset.sum_comm' (t' := X.powerset) (s' := fun Y => X \ Y)]
    · refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun s hs => ?_
      rw [sdiff_erase_comm, card_erase_of_mem hs]
    · intro s Y
      simp only [mem_powerset, mem_sdiff]
      constructor
      · rintro ⟨hs, hY⟩
        exact ⟨⟨hs, fun h => notMem_erase s X (hY h)⟩, fun y hy => mem_of_mem_erase (hY hy)⟩
      · rintro ⟨⟨hs, hsY⟩, hY⟩
        exact ⟨hs, fun y hy => mem_erase.2 ⟨fun e => hsY (e ▸ hy), hY hy⟩⟩
  rw [hswap]
  conv_lhs => rw [← Finset.sum_erase_add _ _ (mem_powerset_self X)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (mem_powerset_self X)]
  simp only [Finset.sdiff_self, card_empty, Nat.factorial_zero, one_mul, sum_empty, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    rw [sum_const, nsmul_eq_mul]
    have hne : (X \ Y).Nonempty := by
      obtain ⟨h1, h2⟩ := mem_erase.1 hY
      exact sdiff_nonempty.2 fun h => h1 (subset_antisymm (mem_powerset.1 h2) h)
    obtain ⟨k, hk⟩ : ∃ k, (X \ Y).card = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hne.card_pos).symm⟩
    rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; ring

/-- **Class `K`, the `V`-move.** With `U` empty, a nonempty `V` loses its first letter to an extra `R`-point. -/
theorem TV_split (f : α → ℤ) {X : Finset α} (hX : X.Nonempty) : TV f X = ∑ r ∈ X, f r * TV f (X.erase r) := by
  unfold TV
  have h : ∀ r ∈ X, f r * (((X.erase r).card.factorial : ℕ) * ∏ y ∈ X.erase r, f y) =
      (((X.card - 1).factorial : ℕ) : ℤ) * ∏ y ∈ X, f y := by
    intro r hr
    rw [card_erase_of_mem hr, ← mul_prod_erase X f hr]; ring
  rw [Finset.sum_congr rfl h, sum_const, nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, X.card = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hX.card_pos).symm⟩
  rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast; ring

/-- The sign of a mark: `-1` if the point carries it. -/
def ms (b : Bool) : ℤ := if b then -1 else 1

/-- **Class `L`.** The extra point `z` with marks `(a, b)`: colours `S`, `R` (coefficient `+1`) and `P`, `Q`
(coefficient `-1`), times their point factors `1`, `(-1)^{a+b}`, `(-1)^b`, `(-1)^a`, add up to `4` exactly when `z`
carries both marks. -/
theorem colour_sum (a b : Bool) : 1 + ms a * ms b - ms b - ms a = if a && b then 4 else 0 := by
  cases a <;> cases b <;> simp [ms]

end Commutator84.Step4
