import LeanProofs.DigraphPlacement.OneBlue.Numbers

/-!
# Digraph placement, one blue vertex: the two value computations

The proof of Theorem 3 meets games `G` whose only Left option is `-a`. If every Right option is a
number above `-a` (or a switch that a smaller number option makes irrelevant), `G` is the simplest
number between `-a` and its least Right option (`number_core`); if `G` has the Right option `-b`
with `b ≥ a`, it is a switch `T(a,b,t)` (`switch_core`). Both are proved directly from the recursive
order, so neither the bypass rule nor the general simplest-number theorem is needed.
-/

namespace DigraphPlacement

open SGame DNum

lemma le_congr_equiv {x x' y y' : SGame} (hx : SGame.Equiv x x') (hy : SGame.Equiv y y') :
    le x y ↔ le x' y' :=
  ⟨fun h => le_trans hx.2 (le_trans h hy.1), fun h => le_trans hx.1 (le_trans h hy.2)⟩

/-- The simplest number above `-a` and below `w` (no upper end when `W = none`), for the `w` that
occur. -/
def simplest (a : ℕ) : Option DNum → DNum
  | none => if a = 0 then int 1 else int 0
  | some (int n) =>
    if 0 < n ∧ 0 < a then int 0
    else if a = 0 ∧ 1 < n then int 1
    else if -(a : ℤ) + 1 < n then int (n - 1)
    else half a 0
  | some (half a' i) => if a' < a then int (-(a' : ℤ)) else half a (i + 1)

/-- What `number_core` uses about `simplest`. -/
lemma simplest_spec (a : ℕ) (W : Option DNum) (hW : ∀ w, W = some w → -(a : ℚ) < val w) :
    -(a : ℚ) < val (simplest a W) ∧
    (∀ w, W = some w → val (simplest a W) < val w) ∧
    (∀ o ∈ opsL (simplest a W), val o ≤ -(a : ℚ)) ∧
    (∀ o ∈ opsR (simplest a W), ∃ w, W = some w ∧ val w ≤ val o) := by
  rcases W with _ | ⟨n | ⟨a', i⟩⟩
  · by_cases ha : a = 0
    · subst ha; simp [simplest, val, opsL, opsR]
    · have : (0 : ℚ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      simp [simplest, ha, val, opsL, opsR] <;> first | omega | linarith
  · have hn : -(a : ℚ) < n := by simpa [val] using hW _ rfl
    have hn' : -(a : ℤ) < n := by exact_mod_cast hn
    simp only [simplest]
    split_ifs with h1 h2 h3
    · have : (0 : ℚ) < a := by exact_mod_cast h1.2
      have : (0 : ℚ) < n := by exact_mod_cast h1.1
      simp [val, opsL, opsR]; constructor <;> linarith
    · obtain ⟨rfl, h2⟩ := h2
      have : (1 : ℚ) < n := by exact_mod_cast h2
      simp [val, opsL, opsR]; exact this
    · have hn0 : n ≤ 0 := by
        by_contra hc
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact h2 ⟨rfl, by omega⟩
        · exact h1 ⟨by omega, ha⟩
      have hlt : n - 1 < 0 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [val]; push_cast
        have : (-(a : ℤ) + 1 : ℤ) < n := h3
        have : -(a : ℚ) + 1 < n := by exact_mod_cast this
        linarith
      · intro w hw; cases hw; simp [val]
      · intro o ho; simp only [opsL] at ho; rw [if_neg (by omega)] at ho; simp at ho
      · intro o ho
        simp only [opsR, hlt, ite_true, List.mem_singleton] at ho; subst ho
        exact ⟨int n, rfl, by simp [val]⟩
    · have hn1 : n = -(a : ℤ) + 1 := by omega
      subst hn1
      refine ⟨val_half_gt a 0, ?_, ?_, ?_⟩
      · intro w hw; cases hw
        have := val_half_lt a 0; simpa [val] using this
      · intro o ho; simp only [opsL, List.mem_singleton] at ho; subst ho; simp [val]
      · intro o ho; simp only [opsR, List.mem_singleton] at ho; subst ho
        exact ⟨_, rfl, le_refl _⟩
  · have hw := hW _ rfl
    have hw2 := val_half_lt a' i
    have hw1 := val_half_gt a' i
    simp only [simplest]
    split_ifs with h1
    · have h1' : (a' : ℚ) + 1 ≤ a := by exact_mod_cast h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [val]; push_cast; linarith
      · intro w hw'; cases hw'; simp only [val] at hw1 ⊢; push_cast; linarith
      · intro o ho
        simp only [opsL] at ho
        split_ifs at ho with h
        · omega
        · simp at ho
      · intro o ho
        simp only [opsR] at ho
        split_ifs at ho with h
        · simp only [List.mem_singleton] at ho; subst ho
          refine ⟨_, rfl, ?_⟩
          simp only [val] at hw2 ⊢; push_cast; linarith
        · simp at ho
    · have haa : a' = a := by
        rcases lt_or_eq_of_le (not_lt.1 h1) with h | h
        · have : (a : ℚ) + 1 ≤ a' := by exact_mod_cast h
          linarith
        · exact h.symm
      subst haa
      refine ⟨val_half_gt a' (i + 1), ?_, ?_, ?_⟩
      · intro w hw'; cases hw'
        simp only [val, inv_pow_succ]; linarith [inv_pow_pos i]
      · intro o ho; simp only [opsL, List.mem_singleton] at ho; subst ho; simp [val]
      · intro o ho; simp only [opsR, List.mem_singleton] at ho; subst ho
        exact ⟨_, rfl, le_refl _⟩

/-- **Number case.** If every Left option of `G` is `-a` (and there is one), every Right option is
a number `y ≥ w` or a switch with Left option `-a' ≥ w`, and `w` (when `W = some w`) is itself a
Right option above `-a`, then `G` is the simplest number between `-a` and `w`. -/
theorem number_core {G : SGame} {a : ℕ} {W : Option DNum}
    (hL : ∀ g ∈ G.left, SGame.Equiv g (negInt a)) (hLne : G.left ≠ [])
    (hW : ∀ w, W = some w → -(a : ℚ) < val w ∧ ∃ g ∈ G.right, SGame.Equiv g (DNum.game w))
    (hR : ∀ g ∈ G.right, ∃ w, W = some w ∧
      ((∃ y, SGame.Equiv g (DNum.game y) ∧ val w ≤ val y) ∨
       (∃ a' b' t, SGame.Equiv g (Tsw a' b' t) ∧ val w ≤ -(a' : ℚ)))) :
    SGame.Equiv G (DNum.game (simplest a W)) := by
  obtain ⟨s1, s2, s3, s4⟩ := simplest_spec a W (fun w hw => (hW w hw).1)
  set z := simplest a W
  obtain ⟨gl, hgl⟩ := List.exists_mem_of_ne_nil _ hLne
  have hgl' : SGame.Equiv gl (DNum.game (int (-(a : ℤ)))) := by
    rw [← negInt_eq_game]; exact hL gl hgl
  constructor
  · rw [le_iff]
    refine ⟨fun g hg => ?_, fun zr hzr => ?_⟩
    · have : SGame.Equiv g (DNum.game (int (-(a : ℤ)))) := by rw [← negInt_eq_game]; exact hL g hg
      rw [le_congr_equiv (SGame.Equiv.refl _) this, game_le_iff, not_le]
      simp only [val_int]; push_cast; linarith
    · rw [right_game, List.mem_map] at hzr
      obtain ⟨o, ho, rfl⟩ := hzr
      obtain ⟨w, hw, hwo⟩ := s4 o ho
      obtain ⟨-, g, hg, hgw⟩ := hW w hw
      refine not_le_of_right_le hg ?_
      rw [le_congr_equiv hgw (SGame.Equiv.refl _), game_le_iff]; exact hwo
  · rw [le_iff]
    refine ⟨fun zl hzl => ?_, fun g hg => ?_⟩
    · rw [left_game, List.mem_map] at hzl
      obtain ⟨o, ho, rfl⟩ := hzl
      refine not_le_of_left_ge hgl ?_
      rw [le_congr_equiv (SGame.Equiv.refl _) hgl', game_le_iff]
      simp only [val_int]; push_cast; exact s3 o ho
    · obtain ⟨w, hw, hy | ⟨a', b', t, hT, hwa⟩⟩ := hR g hg
      · obtain ⟨y, hgy, hwy⟩ := hy
        rw [le_congr_equiv hgy (SGame.Equiv.refl _), game_le_iff, not_le]
        exact lt_of_lt_of_le (s2 w hw) hwy
      · rw [le_congr_equiv hT (SGame.Equiv.refl _)]
        refine not_le_of_left_ge (a := negInt a') (by simp) ?_
        rw [negInt_eq_game, game_le_iff]
        simp only [val_int]; push_cast
        exact le_of_lt (lt_of_lt_of_le (s2 w hw) hwa)

/-- The index of the switch made by `switch_core`: `T(a,b,1)` without switch options, otherwise
one more than the largest. -/
def tIdx : Option ℕ → ℕ
  | none => 0
  | some t => t + 1

/-- **Switch case.** If every Left option of `G` is `-a`, `G` has the Right option `-b` with
`a ≤ b`, and every other Right option is a number `≥ -b`, or a switch that Lemma 5 or Lemma 4 (3)
makes irrelevant, or `T(a,b,t')` with `t' ≤ t` where `T = some t` names one that occurs, then `G`
is the switch `T(a, b, tIdx T)`. -/
theorem switch_core {G : SGame} {a b : ℕ} (hab : a ≤ b) {T : Option ℕ}
    (hL : ∀ g ∈ G.left, SGame.Equiv g (negInt a)) (hLne : G.left ≠ [])
    (hb : ∃ g ∈ G.right, SGame.Equiv g (negInt b))
    (hT : ∀ t, T = some t → ∃ g ∈ G.right, SGame.Equiv g (Tsw a b t))
    (hR : ∀ g ∈ G.right, (∃ y, SGame.Equiv g (DNum.game y) ∧ -(b : ℚ) ≤ val y) ∨
      (∃ a' b' t', SGame.Equiv g (Tsw a' b' t') ∧
        ((a' < a ∧ a' ≤ b) ∨ (a' = a ∧ a ≤ b' ∧ b' < b) ∨
         (a' = a ∧ b' = b ∧ ∃ t, T = some t ∧ t' ≤ t)))) :
    SGame.Equiv G (Tsw a b (tIdx T)) := by
  obtain ⟨gl, hgl⟩ := List.exists_mem_of_ne_nil _ hLne
  have hbZ : negInt b ∈ (Tsw a b (tIdx T)).right := negInt_b_mem_right a b _
  constructor
  · rw [le_iff]
    refine ⟨fun g hg => ?_, fun zr hzr => ?_⟩
    · rw [le_congr_equiv (SGame.Equiv.refl _) (hL g hg)]; exact (T_incomp_a hab _).1
    · rcases T with _ | t
      · simp only [tIdx, Tsw, right_mk, List.mem_singleton] at hzr; subst hzr
        obtain ⟨g, hg, hgb⟩ := hb
        exact not_le_of_right_le hg hgb.1
      · simp only [tIdx, Tsw, right_mk, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hzr
        rcases hzr with rfl | rfl
        · obtain ⟨g, hg, hgb⟩ := hb
          exact not_le_of_right_le hg hgb.1
        · obtain ⟨g, hg, hgt⟩ := hT t rfl
          exact not_le_of_right_le hg hgt.1
  · rw [le_iff]
    refine ⟨fun zl hzl => ?_, fun g hg => ?_⟩
    · simp only [left_Tsw, List.mem_singleton] at hzl; subst hzl
      exact not_le_of_left_ge hgl (hL gl hgl).2
    · rcases hR g hg with ⟨y, hgy, hby⟩ | ⟨a', b', t', hgt, hcase⟩
      · rw [le_congr_equiv hgy (SGame.Equiv.refl _)]
        refine not_le_of_right_le hbZ ?_
        rw [negInt_eq_game, game_le_iff]; simpa [val] using hby
      · rw [le_congr_equiv hgt (SGame.Equiv.refl _)]
        rcases hcase with ⟨h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, rfl, t, rfl, ht⟩
        · exact not_le_of_left_ge (by simp)
            (rev_le (left_Tsw a b _) hbZ h1 h2)
        · exact not_le_of_right_le hbZ (negInt_lt_T h1 h2 t').1
        · refine not_le_of_right_le (show Tsw a' b' t ∈ (Tsw a' b' (tIdx (some t))).right by
            simp [tIdx, Tsw]) ?_
          exact (T_le_T_iff hab t t').2 ht

end DigraphPlacement
