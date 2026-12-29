import LeanProofs.PairwiseAveragingFull.OddCore

/-!
# Pairwise averaging: six entries

After pairing, six entries are three equal pairs `(a, b, c)` with `a + b + c = 0`, not all congruent modulo 3.
If a pair value is zero the other two pairs cancel in two moves. Otherwise two values have the same sign; after
relabelling and negating, `0 < a ≤ b`, and `a = b` would make all three congruent modulo 3. Four moves give
`(a, b, c) ↦ (-2a, b, 2a - b)` up to the factor `1/4` (report, "Six entries"); residues modulo 3 are unchanged and
`|a| + |b| + |c|` falls from `2(a + b)` to `2 max(2a, b)`.
-/

namespace PairwiseAveragingFull

open Finset

/-- Three pairs with values `u`. -/
def D (u : Fin 3 → ℤ) : Fin 3 × Bool → ℚ := fun p => (u p.1 : ℚ)

theorem D_comp (u : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) : Solvable (D (u ∘ σ)) ↔ Solvable (D u) := by
  have : D (u ∘ σ) = D u ∘ Equiv.prodCongr σ (Equiv.refl Bool) := by
    funext p; rfl
  rw [this, solvable_comp_iff]

theorem D_neg (u : Fin 3 → ℤ) : Solvable (D (-u)) ↔ Solvable (D u) := by
  have : D (-u) = fun p => (-1 : ℚ) * D u p := by funext p; simp [D]
  rw [this, solvable_smul_iff (by norm_num)]

theorem six_zero (a : ℤ) : Solvable (D ![a, -a, 0]) := by
  set X0 := D ![a, -a, 0]
  set X1 := move X0 (0, false) (1, false)
  set X2 := move X1 (0, true) (1, true)
  have r : Reachable X0 X2 := (step_move (by simp)).trans' (step_move (by simp))
  refine solvable_of_reachable r (solvable_of_const (x := X2) ?_)
  have hz : ∀ q, X2 q = 0 := by
    rintro ⟨i, c⟩
    fin_cases i <;> cases c <;> simp [X2, X1, X0, D, move]
  intro p q; rw [hz p, hz q]

/-- The four moves. -/
theorem six_four (a b : ℤ) : Solvable (D ![-2 * a, b, 2 * a - b]) → Solvable (D ![a, b, -a - b]) := by
  intro h
  set X0 := D ![a, b, -a - b]
  set X1 := move X0 (1, false) (2, false)
  set X2 := move X1 (0, false) (2, true)
  set X3 := move X2 (0, false) (1, true)
  set X4 := move X3 (2, true) (0, true)
  have r : Reachable X0 X4 :=
    (((step_move (by simp)).trans' (step_move (by simp))).trans' (step_move (by simp))).trans'
      (step_move (by simp))
  refine solvable_of_reachable r ?_
  rw [← solvable_comp_iff (Equiv.swap ((0 : Fin 3), false) (1, false) * Equiv.swap (0, true) (2, false))]
  rw [← solvable_smul_iff (show (1 / 4 : ℚ) ≠ 0 by norm_num)] at h
  convert h using 1
  funext q
  rcases q with ⟨i, c⟩
  fin_cases i <;> cases c <;> simp [X4, X3, X2, X1, X0, D, move, Equiv.swap_apply_def] <;> ring

theorem allCong_comp (q : ℕ) (u : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    AllCong q (u ∘ σ) ↔ AllCong q u := by
  constructor
  · intro h i j; have := h (σ.symm i) (σ.symm j); simpa using this
  · intro h i j; exact h _ _

theorem allCong3 (q : ℕ) (a b c : ℤ) :
    AllCong q ![a, b, c] ↔ ((a : ZMod q) = b ∧ (b : ZMod q) = c) := by
  constructor
  · intro h; exact ⟨h 0 1, h 1 2⟩
  · rintro ⟨h1, h2⟩ p r
    fin_cases p <;> fin_cases r <;> simp [h1, h2]

theorem exists_same_sign (u : Fin 3 → ℤ) (hs : u 0 + u 1 + u 2 = 0) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0)
    (h2 : u 2 ≠ 0) : ∃ i j : Fin 3, i ≠ j ∧ 0 < u i * u j := by
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    first
      | omega
      | exact ⟨0, 1, by decide, by nlinarith⟩
      | exact ⟨0, 2, by decide, by nlinarith⟩
      | exact ⟨1, 2, by decide, by nlinarith⟩

/-- **Six entries.** -/
theorem six (u : Fin 3 → ℤ) (hs : ∑ i, u i = 0) (hc : ¬ AllCong 3 u) : Solvable (D u) := by
  suffices H : ∀ N (u : Fin 3 → ℤ), ∑ i, (u i).natAbs = N → ∑ i, u i = 0 → ¬ AllCong 3 u →
      Solvable (D u) from H _ u rfl hs hc
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u hN hs hc
  have hs3 : u 0 + u 1 + u 2 = 0 := by simpa [Fin.sum_univ_three] using hs
  have hform : ∀ v : Fin 3 → ℤ, v 0 + v 1 + v 2 = 0 → v = ![v 0, v 1, -v 0 - v 1] := by
    intro v hv; funext i; fin_cases i <;> simp; omega
  by_cases hz : ∃ l, u l = 0
  · obtain ⟨l, hl⟩ := hz
    rw [← D_comp u (Equiv.swap 2 l)]
    set v := u ∘ Equiv.swap 2 l
    have hv2 : v 2 = 0 := by simp [v, hl]
    have hvs : v 0 + v 1 + v 2 = 0 := by
      have := Equiv.sum_comp (Equiv.swap 2 l) u
      simp only [Fin.sum_univ_three] at this
      simp only [v, Function.comp]; omega
    have : v = ![v 0, -v 0, 0] := by
      funext i; fin_cases i <;> simp [hv2]; omega
    rw [this]; exact six_zero _
  push Not at hz
  obtain ⟨i, j, hij, hpos⟩ := exists_same_sign u hs3 (hz 0) (hz 1) (hz 2)
  wlog hle : (u i).natAbs ≤ (u j).natAbs generalizing i j
  · exact this j i (Ne.symm hij) (by rwa [mul_comm]) (by omega)
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_two (show (0 : Fin 3) ≠ 1 by decide) hij
  rw [← D_comp u σ]
  set v := u ∘ σ
  have hv0 : v 0 = u i := by simp [v, hσ0]
  have hv1 : v 1 = u j := by simp [v, hσ1]
  have hvs : v 0 + v 1 + v 2 = 0 := by
    have := Equiv.sum_comp σ u
    simp only [Fin.sum_univ_three] at this
    simp only [v, Function.comp]; omega
  have hvN : ∑ l, (v l).natAbs = N := by
    rw [← hN]; exact Equiv.sum_comp σ (fun l => (u l).natAbs)
  have hvc : ¬ AllCong 3 v := by rwa [allCong_comp]
  rw [hform v hvs]
  rw [hv0, hv1] at hvs ⊢
  simp only [Fin.sum_univ_three] at hvN
  rw [hv0, hv1] at hvN
  -- now the pair values are `a = u i`, `b = u j`, `-a - b`
  have key : ∀ a b : ℤ, 0 < a → a ≤ b → ¬ AllCong 3 ![a, b, -a - b] →
      a.natAbs + b.natAbs + (-a - b).natAbs = N → Solvable (D ![a, b, -a - b]) := by
    intro a b ha hab hc' hN'
    have h3 : (3 : ZMod 3) = 0 := rfl
    have hne : a ≠ b := by
      rintro rfl
      apply hc'
      rw [allCong3]
      refine ⟨rfl, ?_⟩
      push_cast
      linear_combination (a : ZMod 3) * h3
    apply six_four
    refine ih _ ?_ _ rfl (by simp [Fin.sum_univ_three]) ?_
    · simp [Fin.sum_univ_three]; omega
    · rw [allCong3]
      rw [allCong3] at hc'
      rintro ⟨e0, e1⟩
      apply hc'
      push_cast at e0 e1 ⊢
      exact ⟨by linear_combination e0 + (a : ZMod 3) * h3,
        by linear_combination e1 + (a : ZMod 3) * h3⟩
  rcases lt_or_gt_of_ne (hz i) with hn | hp
  · rw [← D_neg]
    have e : -![u i, u j, -u i - u j] = ![-u i, -u j, - -u i - -u j] := by
      funext l; fin_cases l <;> simp; ring
    rw [e]
    have hj : u j < 0 := by nlinarith
    refine key _ _ (by omega) (by omega) ?_ (by omega)
    intro hc'; apply hvc
    rw [hform v (by rw [hv0, hv1]; exact hvs), hv0, hv1, allCong3]
    rw [allCong3] at hc'
    obtain ⟨e0, e1⟩ := hc'
    push_cast at e0 e1 ⊢
    exact ⟨by linear_combination -e0, by linear_combination -e1⟩
  · have hj : 0 < u j := by nlinarith
    refine key _ _ hp (by omega) ?_ (by omega)
    rwa [hform v (by rw [hv0, hv1]; exact hvs), hv0, hv1] at hvc

end PairwiseAveragingFull
