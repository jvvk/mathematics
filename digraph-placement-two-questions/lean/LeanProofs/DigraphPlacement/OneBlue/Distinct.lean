import LeanProofs.DigraphPlacement.OneBlue.Values

/-!
# Digraph placement, one blue vertex: the listed values are pairwise distinct

Theorem 3 says the listed values are pairwise distinct. The paper reads this off canonical forms
(Lemma 4 (4)); here it is proved from the order alone: numbers are told apart by their rational
values, a switch is incomparable with an integer while a number is not, and `T(a, b, t)` is
incomparable with `-c` exactly when `a ≤ c ≤ b` (`Tsw_incomp_iff`), which recovers `a` and `b`.
-/

namespace DigraphPlacement

open SGame DNum

/-- Distinct `DNum`s have distinct values. -/
theorem DNum.val_injective {z z' : DNum} (h : val z = val z') : z = z' := by
  have hint : ∀ (n : ℤ) (a j : ℕ), (n : ℚ) ≠ val (half a j) := by
    intro n a j he
    have h1 := val_half_gt a j
    have h2 := val_half_lt a j
    rw [← he] at h1 h2
    have : -(a : ℤ) < n := by exact_mod_cast h1
    have : n < -(a : ℤ) + 1 := by exact_mod_cast h2
    omega
  rcases z with n | ⟨a, j⟩ <;> rcases z' with m | ⟨a', j'⟩
  · simp only [val_int] at h; rw [show n = m by exact_mod_cast h]
  · exact absurd h (hint n a' j')
  · exact absurd h.symm (hint m a j)
  · have h1 := val_half_gt a j
    have h2 := val_half_lt a j
    have h1' := val_half_gt a' j'
    have h2' := val_half_lt a' j'
    have haa : a = a' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : (a : ℚ) + 1 ≤ a' := by exact_mod_cast hl
        linarith
      · have : (a' : ℚ) + 1 ≤ a := by exact_mod_cast hl
        linarith
    subst haa
    simp only [val, add_right_inj] at h
    rw [inv_pow_injective h.symm]

/-- `T(a, b, t)` is incomparable with `-c` exactly when `a ≤ c ≤ b`. -/
theorem Tsw_incomp_iff {a b : ℕ} (hab : a ≤ b) (t c : ℕ) :
    (¬ le (Tsw a b t) (negInt c) ∧ ¬ le (negInt c) (Tsw a b t)) ↔ (a ≤ c ∧ c ≤ b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact h1 (rev_le (left_Tsw a b t) (negInt_b_mem_right a b t) (by omega) (by omega))
    · by_contra hc
      exact h2 (negInt_lt_T hab (by omega) t).1
  · rintro ⟨h1, h2⟩
    exact ⟨not_le_of_left_ge (by simp) ((negInt_le_negInt_iff c a).2 h1),
      not_le_of_right_le (negInt_b_mem_right a b t) ((negInt_le_negInt_iff b c).2 h2)⟩

/-- Equal switches have equal parameters. -/
theorem Tsw_inj {a b t a' b' t' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : SGame.Equiv (Tsw a b t) (Tsw a' b' t')) : a = a' ∧ b = b' ∧ t = t' := by
  have key : ∀ c, (a ≤ c ∧ c ≤ b) ↔ (a' ≤ c ∧ c ≤ b') := by
    intro c
    rw [← Tsw_incomp_iff hab t c, ← Tsw_incomp_iff hab' t' c,
      le_congr_equiv h (SGame.Equiv.refl _), le_congr_equiv (SGame.Equiv.refl _) h]
  have e1 := (key a).1 ⟨le_refl a, hab⟩
  have e2 := (key a').2 ⟨le_refl a', hab'⟩
  have e3 := (key b).1 ⟨hab, le_refl b⟩
  have e4 := (key b').2 ⟨hab', le_refl b'⟩
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  subst ha hb
  refine ⟨rfl, rfl, ?_⟩
  have := (T_le_T_iff hab t t').1 h.1
  have := (T_le_T_iff hab t' t).1 h.2
  omega

/-- A switch is never a number. -/
theorem Tsw_ne_num {a b : ℕ} (hab : a ≤ b) (t : ℕ) (z : DNum) :
    ¬ SGame.Equiv (Tsw a b t) (DNum.game z) := by
  intro h
  have hi := (Tsw_incomp_iff hab t a).2 ⟨le_refl a, hab⟩
  rw [le_congr_equiv h (SGame.Equiv.refl _), le_congr_equiv (SGame.Equiv.refl _) h,
    negInt_eq_game, game_le_iff, game_le_iff] at hi
  rcases le_total (val z) (val (int (-(a : ℤ)))) with h' | h'
  · exact hi.1 h'
  · exact hi.2 h'

end DigraphPlacement
