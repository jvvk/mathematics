import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

/-- Number of points of `z` in the rectangle rows `(p,P]`, values `(q,Q]`. -/
def rectCnt (z : Inv) (p P q Q : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico p P, if q < ev z (s + 1) ∧ ev z (s + 1) ≤ Q then 1 else 0

/-- (R4) rectangle identity, all `N`, by `crk_succ` induction. -/
theorem crk_rect (z : Inv) {p P : ℕ} (hp : p ≤ P) {q Q : ℕ} (hq : q ≤ Q) :
    crk z P q + crk z p Q = crk z p q + crk z P Q + rectCnt z p P q Q := by
  induction P, hp using Nat.le_induction with
  | base => simp [rectCnt]
  | succ P hP ih =>
    unfold rectCnt at *
    rw [Finset.sum_Ico_succ_top hP, crk_succ z P q, crk_succ z P Q]
    split_ifs <;> omega

/-- (R4) rectangle inequality. -/
theorem rect_ineq (v x : Inv) {p P q Q : ℕ} (hp : p ≤ P) (hq : q ≤ Q)
    (hv : rectCnt v p P q Q = 0) :
    crk x p q + crk x P Q + crk v p Q + crk v P q ≤
      crk x p Q + crk x P q + crk v p q + crk v P Q := by
  have h1 := crk_rect x hp hq
  have h2 := crk_rect v hp hq
  omega

/-- (R4) zero corners. -/
theorem rect_zero_corners (v x : Inv) {p P q Q : ℕ} (hp : p ≤ P) (hq : q ≤ Q)
    (hv : rectCnt v p P q Q = 0)
    (d1 : crk v p q ≤ crk x p q) (d2 : crk v P Q ≤ crk x P Q)
    (z1 : crk x p Q = crk v p Q) (z2 : crk x P q = crk v P q) :
    crk x p q = crk v p q ∧ crk x P Q = crk v P Q := by
  have := rect_ineq v x hp hq hv
  omega

/-- Free rise into position `h`. -/
def FreeRise (y : Inv) (h a : ℕ) : Prop :=
  1 ≤ a ∧ a < h ∧ ev y a < ev y h ∧
    ∀ s, a < s → s < h → ¬ (ev y a < ev y s ∧ ev y s < ev y h)

/-- Cell `(p,q)` lies in `D`. -/
def inD (y : Inv) (h p q : ℕ) : Prop :=
  ∃ a, FreeRise y h a ∧ a ≤ p ∧ p < h ∧ ev y a ≤ q ∧ q < ev y h

/-- The four cells lie outside `D`. -/
theorem rowloc_not_inD {N : ℕ} {y : Inv} (hy : y ∈ allInvs N) {h r : ℕ}
    (h1 : 1 ≤ h) (hN : h ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N) (hrh : r ≠ h)
    (hnf : ¬ FreeRise y h r) (p q : ℕ) (hp : p = r - 1 ∨ p = r)
    (hq : q = ev y r - 1 ∨ q = ev y r) : ¬ inD y h p q := by
  rintro ⟨a, ⟨ha1, hah, hlt, hfree⟩, hap, hph, hyq, hqm⟩
  rcases lt_or_gt_of_ne hrh with hrlt | hrgt
  · have har : a ≤ r := by omega
    have hne : a ≠ r := by
      rintro rfl
      exact hnf ⟨ha1, hah, hlt, hfree⟩
    have har' : a < r := lt_of_le_of_ne har hne
    rcases lt_trichotomy (ev y r) (ev y h) with c | c | c
    · have := hfree r har' hrlt
      have hq' : ev y a = ev y r := by omega
      exact hne (ev_inj hy ha1 (by omega) hr1 hrN hq')
    · exact hrh (ev_inj hy hr1 hrN h1 hN c)
    · omega
  · omega

/-- Equality of the four cells forces equal values. -/
theorem row_eq_of_cells {N : ℕ} {y x : Inv} (hy : y ∈ allInvs N) {p : ℕ}
    (hpN : p + 1 ≤ N)
    (h1 : crk x p (ev y (p + 1) - 1) = crk y p (ev y (p + 1) - 1))
    (h2 : crk x (p + 1) (ev y (p + 1) - 1) = crk y (p + 1) (ev y (p + 1) - 1))
    (h3 : crk x p (ev y (p + 1)) = crk y p (ev y (p + 1)))
    (h4 : crk x (p + 1) (ev y (p + 1)) = crk y (p + 1) (ev y (p + 1))) :
    ev x (p + 1) = ev y (p + 1) := by
  have hw := ev_pos hy (a := p + 1) (by omega) hpN
  rw [crk_succ, crk_succ] at h2 h4
  split_ifs at h2 h4 <;> omega

/-- Row locality: equality of ranks outside `D` gives `x(r)=y(r)`. -/
theorem row_locality {N : ℕ} {y x : Inv} (hy : y ∈ allInvs N) {h r : ℕ}
    (h1 : 1 ≤ h) (hN : h ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N) (hrh : r ≠ h)
    (hnf : ¬ FreeRise y h r)
    (heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD y h p q → crk x p q = crk y p q) :
    ev x r = ev y r := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  have hb := ev_range hy (a := p + 1) hr1 hrN
  have nd := fun a b ha hb' =>
    rowloc_not_inD hy h1 hN hr1 hrN hrh hnf a b ha hb'
  have e : p + 1 - 1 = p := by omega
  refine row_eq_of_cells hy hrN ?_ ?_ ?_ ?_
  · exact heq _ _ (by omega) (by omega) (nd _ _ (Or.inl e.symm) (Or.inl rfl))
  · exact heq _ _ (by omega) (by omega) (nd _ _ (Or.inr rfl) (Or.inl rfl))
  · exact heq _ _ (by omega) (by omega) (nd _ _ (Or.inl e.symm) (Or.inr rfl))
  · exact heq _ _ (by omega) (by omega) (nd _ _ (Or.inr rfl) (Or.inr rfl))

#print axioms crk_rect
#print axioms rect_ineq
#print axioms rect_zero_corners
#print axioms rowloc_not_inD
#print axioms row_eq_of_cells
#print axioms row_locality

end IG
