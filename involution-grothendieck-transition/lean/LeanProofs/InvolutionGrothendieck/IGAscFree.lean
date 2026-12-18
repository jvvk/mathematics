import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCover

set_option maxHeartbeats 5000000

open IGF

namespace IG

/-- A strict ascent at `d` that is not usable is a fixed–fixed ascent. -/
theorem asc_fixed {n : ℕ} {y : Inv} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hno : ¬ UA n y d) (h : ev y d < ev y (d + 1)) :
    ev y d = d ∧ ev y (d + 1) = d + 1 := by
  by_contra hne
  apply hno
  unfold UA UsableAsc
  exact ⟨hd1, hdn, h, hne, fun hh => by obtain ⟨h1, h2⟩ := hh; omega⟩

/-- Lemma (ascent-free interval). -/
theorem ascfree {n N : ℕ} {y : Inv} {L R : ℕ} (hy : y ∈ allInvs N)
    (hRn : R ≤ n) (hnN : n ≤ N) (hL : 1 ≤ L) (hLR : L < R)
    (hR : R ≤ ev y R) (hno : ∀ d, L ≤ d → d < R → ¬ UA n y d) :
    ev y R < ev y L ∨ ∀ i, L ≤ i → i ≤ R → ev y i = i := by
  have hRN : R ≤ N := le_trans hRn hnN
  have inj : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ev y a = ev y b → a = b :=
    fun a b h1 h2 h3 h4 h => ev_inj hy h1 h2 h3 h4 h
  have af : ∀ m, L ≤ m → m < R → ev y m < ev y (m + 1) →
      ev y m = m ∧ ev y (m + 1) = m + 1 :=
    fun m h1 h2 h3 => asc_fixed (by omega) (by omega) (hno m h1 h2) h3
  have hne0 : ∀ m, L ≤ m → m + 1 ≤ R → ev y m ≠ ev y (m + 1) := by
    intro m h1 h2 h
    have := inj m (m + 1) (by omega) (by omega) (by omega) (by omega) h
    omega
  rcases Nat.lt_or_ge R (ev y R) with hlt | hge
  · left
    have step : ∀ m, L ≤ m → m + 1 ≤ R → ev y R ≤ ev y (m + 1) →
        ev y R < ev y m := by
      intro m h1 h2 h3
      by_contra hc
      push_neg at hc
      have hlt' : ev y m < ev y (m + 1) :=
        lt_of_le_of_ne (le_trans hc h3) (hne0 m h1 h2)
      have := af m h1 (by omega) hlt'
      omega
    have key : ∀ k m, m + k + 1 = R → L ≤ m → ev y R < ev y m := by
      intro k
      induction k with
      | zero =>
        intro m hm hLm
        have e : m + 1 = R := by omega
        exact step m hLm (by omega) (congrArg (ev y) e).symm.le
      | succ k ih =>
        intro m hm hLm
        have := ih (m + 1) (by omega) (by omega)
        exact step m hLm (by omega) this.le
    exact key (R - L - 1) L (by omega) le_rfl
  · have hfR : ev y R = R := le_antisymm hge hR
    have key : ∀ k m, m + k = R → L ≤ m →
        R < ev y m ∨ ∀ i, m ≤ i → i ≤ R → ev y i = i := by
      intro k
      induction k with
      | zero =>
        intro m hm _
        right
        intro i h1 h2
        have : i = R := by omega
        rw [this]; exact hfR
      | succ k ih =>
        intro m hm hLm
        rcases ih (m + 1) (by omega) (by omega) with h | h
        · left
          rcases lt_or_gt_of_ne (hne0 m hLm (by omega)) with hl | hg
          · have := af m hLm (by omega) hl
            omega
          · omega
        · have hf1 := h (m + 1) le_rfl (by omega)
          have hne : ev y m ≠ m + 1 := fun hh => by
            have := inj m (m + 1) (by omega) (by omega) (by omega) (by omega)
              (hh.trans hf1.symm)
            omega
          rcases lt_or_gt_of_ne hne with hl | hg
          · right
            have := af m hLm (by omega) (by omega)
            intro i h1 h2
            rcases Nat.eq_or_lt_of_le h1 with e | e
            · rw [← e]; exact this.1
            · exact h i (by omega) h2
          · by_cases hg2 : R < ev y m
            · left; exact hg2
            · exfalso
              push_neg at hg2
              have hfg := h (ev y m) (by omega) hg2
              have := inj m (ev y m) (by omega) (by omega)
                (ev_pos hy (by omega) (by omega)) (by omega) hfg.symm
              omega
    rcases key (R - L) L (by omega) le_rfl with h | h
    · left; rw [hfR]; exact h
    · right; exact h

/-- Admissible form: `w = y`, fixed points beyond `n` are part of admissibility. -/
theorem ascfree_adm {n N : ℕ} {y : Inv} {j k L R : ℕ}
    (hA : Admissible n N y j k) (hRn : R ≤ n) (hL : 1 ≤ L) (hLR : L < R)
    (hR : R ≤ ev y R) (hno : ∀ d, L ≤ d → d < R → ¬ UA n y d) :
    ev y R < ev y L ∨ ∀ i, L ≤ i → i ≤ R → ev y i = i :=
  ascfree hA.2.1 hRn hA.1.le hL hLR hR hno

#print axioms asc_fixed
#print axioms ascfree
#print axioms ascfree_adm

end IG
