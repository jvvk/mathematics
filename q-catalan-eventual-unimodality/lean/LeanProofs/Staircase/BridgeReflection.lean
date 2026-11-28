/-
Staircase unimodality, Route 10 (3.1): reflection at one barrier.
For words of length L from 0 ending at x ≤ M - 1, the number that stay below M is F_L(x) - F_L(2M - x);
hence the number that reach M is F_L(2M - x), i.e. P(max S ≥ M | S_L = x) = p_L(2M - x)/p_L(x).
Uses the walk framework of `Reflection.lean` (`cnt lo hi L a x`, free count `F`).
-/
import LeanProofs.Staircase.Reflection

namespace Staircase.BridgeReflection

open Finset Staircase.Reflection

lemma F_symm (L : ℕ) (y : ℤ) : F L (-y) = F L y := by
  induction L generalizing y with
  | zero => simp [F]
  | succ L ih =>
    simp only [F]
    rw [show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih, ih, add_comm]

/-- With a lower wall that cannot be reached, the strip count is the free count. -/
theorem free_count (lo hi : ℤ) (x : ℤ) :
    ∀ L : ℕ, ∀ a : ℤ, lo + L ≤ a → a + L ≤ hi → cnt lo hi L a x = F L (x - a) := by
  intro L
  induction L with
  | zero =>
    intro a h1 h2
    rw [cnt_zero]; simp only [F, CharP.cast_eq_zero, add_zero] at *
    by_cases hax : a = x
    · subst hax; simp [h1, h2]
    · rw [if_neg (by tauto), if_neg (by omega)]
  | succ L ih =>
    intro a h1 h2
    push_cast at h1 h2
    rw [cnt_succ, if_pos ⟨by omega, by omega⟩, ih (a + 1) (by omega) (by omega), ih (a - 1) (by omega) (by omega)]
    simp only [F]
    rw [show x - (a + 1) = x - a - 1 by ring, show x - (a - 1) = x - a + 1 by ring]

/-- **One-barrier reflection.** For `x ≤ M - 1` and start `a ≤ M - 1` far above the (unreachable) lower wall,
the words of length `L` from `a` to `x` that stay `≤ M - 1` number `F_L(x - a) - F_L(2M - x - a)`. -/
theorem below_barrier (lo M x : ℤ) (hx0 : lo ≤ x) (hx1 : x ≤ M - 1) :
    ∀ L : ℕ, ∀ a : ℤ, lo + L ≤ a → a ≤ M - 1 →
      (cnt lo (M - 1) L a x : ℤ) = F L (x - a) - F L (2 * M - x - a) := by
  intro L
  induction L with
  | zero =>
    intro a h1 h2
    rw [cnt_zero]; simp only [F]
    rw [if_neg (show 2 * M - x - a ≠ 0 by omega)]
    by_cases hax : a = x
    · subst hax; simp [h2, show lo ≤ a by simpa using h1]
    · rw [if_neg (by tauto), if_neg (by omega)]; simp
  | succ L ih =>
    intro a h1 h2
    push_cast at h1
    rw [cnt_succ, if_pos ⟨by omega, h2⟩]
    push_cast
    rw [ih (a - 1) (by omega) (by omega)]
    have hF : ∀ y, (F (L + 1) y : ℤ) = F L (y - 1) + F L (y + 1) := fun y => by simp [F]
    rw [hF, hF]
    by_cases hb : a + 1 ≤ M - 1
    · rw [ih (a + 1) (by omega) hb]
      rw [show x - a - 1 = x - (a + 1) by ring, show x - a + 1 = x - (a - 1) by ring,
        show 2 * M - x - a - 1 = 2 * M - x - (a + 1) by ring,
        show 2 * M - x - a + 1 = 2 * M - x - (a - 1) by ring]
      ring
    · have ha : a + 1 = M := by omega
      rw [cnt_out _ _ _ _ _ (by omega)]
      rw [show x - a - 1 = x - M by omega, show x - a + 1 = x - (a - 1) by ring,
        show 2 * M - x - a - 1 = M - x by omega,
        show 2 * M - x - a + 1 = 2 * M - x - (a - 1) by ring,
        show M - x = -(x - M) by ring, F_symm]
      push_cast; ring

/-- **(3.1), count form.** Among the words of length `L` from 0 to `x` (with `x < M`), those whose maximum
reaches `M` number exactly `F_L(2M - x)`. Here "all words" are the strip count with walls at `±L` (never
reached), and "stay below `M`" is the count with upper wall `M - 1`. -/
theorem hit_count (L : ℕ) (M x : ℤ) (hx : x ≤ M - 1) (hxL : -(L : ℤ) ≤ x) (hM : 0 ≤ M - 1) :
    (cnt (-L) L L 0 x : ℤ) - cnt (-L) (M - 1) L 0 x = F L (2 * M - x) := by
  rw [free_count (-L) L x L 0 (by omega) (by omega),
    below_barrier (-L) M x hxL hx L 0 (by omega) hM]
  simp

end Staircase.BridgeReflection
