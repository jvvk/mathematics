import LeanProofs.Arrow32.Core

/-!
# Inserting a new minimum: transfer of left-to-right maxima, block heads and `θ⁻¹`

Throughout, `z` is smaller than every entry of `p` on `[0, n)` and is inserted at gap `g ≤ n`.
-/

namespace Arrow32

variable {p : ℕ → ℕ} {n g z : ℕ}

lemma ins_up (g z : ℕ) (p : ℕ → ℕ) (i : ℕ) : ins g z p (up g i) = p i := by
  unfold ins up; split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma ins_lt {g z i : ℕ} {p : ℕ → ℕ} (h : i < g) : ins g z p i = p i := by simp [ins, h]

lemma ins_g (g z : ℕ) (p : ℕ → ℕ) : ins g z p g = z := by simp [ins]

lemma up_lt_up {g i j : ℕ} : up g i < up g j ↔ i < j := by unfold up; split_ifs <;> omega

lemma up_ne_g (g i : ℕ) : up g i ≠ g := by unfold up; split_ifs <;> omega

/-- Every new position is `g` or the image of an old one. -/
lemma pos_cases (hg : g ≤ n) {j : ℕ} (hj : j < n + 1) : j = g ∨ ∃ i < n, j = up g i ∧ True := by
  rcases lt_trichotomy j g with h | h | h
  · exact Or.inr ⟨j, by omega, by rw [up, if_pos h], trivial⟩
  · exact Or.inl h
  · exact Or.inr ⟨j - 1, by omega, by rw [up, if_neg (by omega)]; omega, trivial⟩

variable (hg : g ≤ n) (hz : ∀ i < n, z < p i)
include hg hz

lemma LR_ins_up {i : ℕ} (hi : i < n) : LR (ins g z p) (up g i) ↔ LR p i := by
  constructor
  · intro h j hj
    have := h (up g j) (up_lt_up.2 hj)
    rwa [ins_up, ins_up] at this
  · intro h j hj
    rw [ins_up]
    rcases pos_cases hg (j := j) (by unfold up at hj; split_ifs at hj <;> omega)
      with rfl | ⟨k, hk, rfl, -⟩
    · rw [ins_g]; exact hz i hi
    · rw [ins_up]; exact h k (up_lt_up.1 hj)

lemma LR_ins_g_iff : LR (ins g z p) g ↔ g = 0 := by
  constructor
  · intro h
    by_contra h0
    have := h (g - 1) (by omega)
    rw [ins_g, show g - 1 = up g (g - 1) by rw [up, if_pos (by omega)], ins_up] at this
    exact absurd (hz (g - 1) (by omega)) (not_lt.2 this.le)
  · rintro rfl; exact LR_zero _

omit hg hz in
lemma up_le_up {g i j : ℕ} : up g i ≤ up g j ↔ i ≤ j := by unfold up; split_ifs <;> omega

lemma bh_ins_up {i : ℕ} (hi : i < n) : bh (ins g z p) (up g i) = up g (bh p i) := by
  apply bh_eq_iff
  · exact up_le_up.2 (bh_le p i)
  · exact (LR_ins_up hg hz (lt_of_le_of_lt (bh_le p i) hi)).2 (LR_bh p i)
  · intro h' h1 h2
    have hlt : h' < n + 1 := by unfold up at h2; split_ifs at h2 <;> omega
    rcases pos_cases hg hlt with rfl | ⟨k, hk, rfl, -⟩
    · rw [LR_ins_g_iff hg hz]; unfold up at h1; split_ifs at h1 <;> omega
    · rw [LR_ins_up hg hz hk]
      exact not_LR_of_bh_lt p (up_lt_up.1 h1) (up_le_up.1 h2)

lemma bh_ins_g (hg0 : 0 < g) : bh (ins g z p) g = bh p (g - 1) := by
  have hb := bh_le p (g - 1)
  apply bh_eq_iff
  · omega
  · have := (LR_ins_up hg hz (i := bh p (g - 1)) (by omega)).2 (LR_bh p _)
    rwa [show up g (bh p (g - 1)) = bh p (g - 1) by rw [up, if_pos (by omega)]] at this
  · intro h' h1 h2
    rcases Nat.lt_or_ge h' g with h3 | h3
    · have := LR_ins_up hg hz (i := h') (by omega)
      rw [show up g h' = h' by rw [up, if_pos h3]] at this
      rw [this]; exact not_LR_of_bh_lt p h1 (by omega)
    · rw [show h' = g by omega, LR_ins_g_iff hg hz]; omega

/-- `θ⁻¹` of an old position, when `z` is not inserted right after it. -/
lemma hat_ins_up {i : ℕ} (hi : i < n) (hgi : i + 1 ≠ g) :
    hat (ins g z p) (n + 1) (up g i) = up g (hat p n i) := by
  have hs : up g i + 1 = up g (i + 1) := by unfold up; split_ifs <;> omega
  unfold hat
  rw [hs, bh_ins_up hg hz hi]
  by_cases h : i + 1 < n
  · have : up g (i + 1) < n + 1 ↔ i + 1 < n := by unfold up; split_ifs <;> omega
    simp only [LR_ins_up hg hz h, this]
    split_ifs <;> rfl
  · have h' : ¬ up g (i + 1) < n + 1 := by unfold up; split_ifs <;> omega
    simp [h, h']

/-- If `z` is inserted right after position `g - 1`, then `θ⁻¹(g - 1) = g` (the position of `z`). -/
lemma hat_ins_before (hg0 : 0 < g) : hat (ins g z p) (n + 1) (g - 1) = g := by
  unfold hat
  rw [if_pos ⟨by omega, by rw [Nat.sub_add_cancel hg0, LR_ins_g_iff hg hz]; omega⟩,
    Nat.sub_add_cancel hg0]

/-- `θ⁻¹` of `z` itself. -/
lemma hat_ins_g : hat (ins g z p) (n + 1) g =
    if g < n ∧ ¬ LR p g then g + 1 else if g = 0 then 0 else bh p (g - 1) := by
  unfold hat
  have hs : g + 1 = up g g := by simp [up]
  by_cases h : g < n
  · rw [hs]
    simp only [LR_ins_up hg hz h]
    rw [← hs]
    by_cases hL : LR p g
    · simp only [hL, not_true_eq_false, and_false, if_false, h, true_and]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0; simp [bh, Nat.findGreatest_zero]
      · rw [if_neg (by omega), bh_ins_g hg hz h0]
    · simp [hL, h]
  · simp only [show ¬ g + 1 < n + 1 by omega, false_and, if_false, h]
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · subst h0; simp [bh, Nat.findGreatest_zero]
    · rw [if_neg (by omega), bh_ins_g hg hz h0]

lemma RL_ins_up {i : ℕ} (hi : i < n) : RL (ins g z p) (n + 1) (up g i) ↔ g ≤ i ∧ RL p n i := by
  constructor
  · intro h
    have hgi : g ≤ i := by
      by_contra hc
      have := h g (by rw [up, if_pos (by omega)]; omega) (by omega)
      rw [ins_up, ins_g] at this
      exact absurd (hz i hi) (not_lt.2 this.le)
    refine ⟨hgi, fun j hj hjn => ?_⟩
    have := h (up g j) (up_lt_up.2 hj) (by unfold up; split_ifs <;> omega)
    rwa [ins_up, ins_up] at this
  · rintro ⟨hgi, h⟩ j hj hjn
    rw [ins_up]
    rcases pos_cases hg hjn with rfl | ⟨k, hk, rfl, -⟩
    · exfalso; unfold up at hj; split_ifs at hj <;> omega
    · rw [ins_up]; exact h k (up_lt_up.1 hj) hk

lemma RL_ins_g : RL (ins g z p) (n + 1) g := by
  intro j hj hjn
  rw [ins_g]
  rcases pos_cases hg hjn with rfl | ⟨k, hk, rfl, -⟩
  · omega
  · rw [ins_up]; exact hz k hk

omit hg hz in
/-- The valid gaps (Lemma 3): the front, right after a cut point, or right before an `N`-type
right-to-left minimum. -/
def Valid (p : ℕ → ℕ) (n g : ℕ) : Prop :=
  g = 0 ∨ (0 < g ∧ LR p (g - 1) ∧ RL p n (g - 1)) ∨ (g < n ∧ ¬ LR p g ∧ RL p n g)

/-- **Lemmas 2 and 3.** Inserting a new minimum creates an occurrence iff there was one already or
the gap is not valid. -/
theorem cont_ins (hinj : ∀ i < n, ∀ j < n, p i = p j → i = j) :
    Cont (ins g z p) (n + 1) ↔ Cont p n ∨ ¬ Valid p n g := by
  have hlt : ∀ {i j : ℕ}, i < n → j < n → p i ≤ p j → i ≠ j → p i < p j :=
    fun hi hj hle hne => lt_of_le_of_ne hle (fun h => hne (hinj _ hi _ hj h))
  constructor
  · -- an occurrence after the insertion
    rintro ⟨a, ha, b, hb, hab, h1, h2⟩
    by_cases hag : a = g
    · subst a
      right
      rintro (h0 | ⟨hg0, hL, hR⟩ | ⟨hgn, hL, hR⟩)
      · have : hat (ins g z p) (n + 1) g = g := by
          rw [hat_ins_g hg hz]; simp [h0, LR_zero]
        rw [this] at h2
        exact absurd (h1.trans h2) (lt_irrefl _)
      · have hLg : ¬ (g < n ∧ ¬ LR p g) := by
          rintro ⟨hgn, hn⟩
          apply hn
          intro j hj
          rcases Nat.lt_or_ge j (g - 1) with h | h
          · exact (hL j h).trans (hR g (by omega) hgn)
          · rw [show j = g - 1 by omega]; exact hR g (by omega) hgn
        have hh : hat (ins g z p) (n + 1) g = g - 1 := by
          rw [hat_ins_g hg hz, if_neg hLg, if_neg (by omega), bh_of_LR p hL]
        rw [hh] at h2 hab
        rw [show g - 1 = up g (g - 1) by rw [up, if_pos (by omega)], ins_up] at h2
        rcases pos_cases hg hb with rfl | ⟨k, hk, rfl, -⟩
        · exact absurd h1 (lt_irrefl _)
        · rw [ins_up] at h2
          have hk' : g - 1 < k := by unfold up at hab; split_ifs at hab <;> omega
          exact absurd (hR k hk' hk) (not_lt.2 h2.le)
      · have hh : hat (ins g z p) (n + 1) g = up g g := by
          rw [hat_ins_g hg hz, if_pos ⟨hgn, hL⟩]; simp [up]
        rw [hh, ins_up] at h2
        rw [hh] at hab
        rcases pos_cases hg hb with rfl | ⟨k, hk, rfl, -⟩
        · exact absurd h1 (lt_irrefl _)
        · rw [ins_up] at h2
          exact absurd (hR k (up_lt_up.1 hab) hk) (not_lt.2 h2.le)
    · rcases pos_cases hg ha with h | ⟨i, hi, rfl, -⟩
      · exact absurd h hag
      by_cases hig : i + 1 = g
      · have hup : up g i = g - 1 := by rw [up, if_pos (by omega)]; omega
        rw [hup, hat_ins_before hg hz (by omega), ins_g] at h2
        rw [hup, ← hup, ins_up] at h1
        exact absurd ((hz i hi).trans (h1.trans h2)) (lt_irrefl _)
      · left
        rw [hat_ins_up hg hz hi hig] at hab h2
        rw [ins_up] at h1 h2
        rcases pos_cases hg hb with rfl | ⟨k, hk, rfl, -⟩
        · rw [ins_g] at h1; exact absurd (hz i hi) (not_lt.2 h1.le)
        · rw [ins_up] at h1 h2
          exact ⟨i, hi, k, hk, up_lt_up.1 hab, h1, h2⟩
  · rintro (⟨i, hi, j, hj, hij, h1, h2⟩ | hv)
    · -- an old occurrence survives (moving `x₁` to `z` when `z` lands right after it)
      have hh := hat_lt p hi
      by_cases hig : i + 1 = g
      · refine ⟨g, by omega, up g j, by unfold up; split_ifs <;> omega, ?_, ?_, ?_⟩
        · have : hat (ins g z p) (n + 1) g = up g (hat p n i) := by
            rw [hat_ins_g hg hz, hat]
            subst hig
            by_cases hc : i + 1 < n ∧ ¬ LR p (i + 1)
            · rw [if_pos hc, if_pos hc]; simp [up]
            · rw [if_neg hc, if_neg hc, if_neg (by omega), Nat.add_sub_cancel,
                up, if_pos (lt_of_le_of_lt (bh_le p i) (by omega))]
          rw [this]; exact up_lt_up.2 hij
        · rw [ins_g, ins_up]; exact hz j hj
        · have : hat (ins g z p) (n + 1) g = up g (hat p n i) := by
            rw [hat_ins_g hg hz, hat]
            subst hig
            by_cases hc : i + 1 < n ∧ ¬ LR p (i + 1)
            · rw [if_pos hc, if_pos hc]; simp [up]
            · rw [if_neg hc, if_neg hc, if_neg (by omega), Nat.add_sub_cancel,
                up, if_pos (lt_of_le_of_lt (bh_le p i) (by omega))]
          rw [this, ins_up, ins_up]; exact h2
      · refine ⟨up g i, by unfold up; split_ifs <;> omega, up g j,
          by unfold up; split_ifs <;> omega, ?_, ?_, ?_⟩
        · rw [hat_ins_up hg hz hi hig]; exact up_lt_up.2 hij
        · rw [ins_up, ins_up]; exact h1
        · rw [hat_ins_up hg hz hi hig, ins_up, ins_up]; exact h2
    · -- an invalid gap: `z` itself starts an occurrence
      simp only [Valid, not_or, not_and, not_not] at hv
      obtain ⟨hg0, hA, hB⟩ := hv
      have hg0' : 0 < g := Nat.pos_of_ne_zero hg0
      have hupl : ∀ k, k < g → up g k = k := fun k hk => by rw [up, if_pos hk]
      by_cases hc : g < n ∧ ¬ LR p g
      · have hnR : ¬ RL p n g := hB hc.1 hc.2
        unfold RL at hnR; push_neg at hnR
        obtain ⟨j, hgj, hjn, hle⟩ := hnR
        have hh : hat (ins g z p) (n + 1) g = up g g := by
          rw [hat_ins_g hg hz, if_pos hc]; simp [up]
        refine ⟨g, by omega, up g j, by unfold up; split_ifs <;> omega, ?_, ?_, ?_⟩
        · rw [hh]; exact up_lt_up.2 hgj
        · rw [ins_g, ins_up]; exact hz j hjn
        · rw [hh, ins_up, ins_up]; exact hlt hjn hc.1 hle (by omega)
      · have hh : hat (ins g z p) (n + 1) g = bh p (g - 1) := by
          rw [hat_ins_g hg hz, if_neg hc, if_neg hg0]
        have hM := bh_le p (g - 1)
        by_cases hL : LR p (g - 1)
        · have hnR : ¬ RL p n (g - 1) := hA hg0' hL
          unfold RL at hnR; push_neg at hnR
          obtain ⟨j, hgj, hjn, hle⟩ := hnR
          rw [bh_of_LR p hL] at hh
          refine ⟨g, by omega, up g j, by unfold up; split_ifs <;> omega, ?_, ?_, ?_⟩
          · rw [hh]; unfold up; split_ifs <;> omega
          · rw [ins_g, ins_up]; exact hz j hjn
          · rw [hh, ins_up, ← hupl (g - 1) (by omega), ins_up]
            exact hlt hjn (by omega) hle (by omega)
        · have hne : bh p (g - 1) ≠ g - 1 := fun h => hL (h ▸ LR_bh p (g - 1))
          refine ⟨g, by omega, g - 1, by omega, ?_, ?_, ?_⟩
          · rw [hh]; omega
          · rw [ins_g, ins_lt (by omega)]; exact hz _ (by omega)
          · rw [hh, ins_lt (show g - 1 < g by omega), ins_lt (show bh p (g - 1) < g by omega)]
            exact hlt (by omega) (by omega) (le_bh p (g - 1) (g - 1) le_rfl) (Ne.symm hne)

end Arrow32
