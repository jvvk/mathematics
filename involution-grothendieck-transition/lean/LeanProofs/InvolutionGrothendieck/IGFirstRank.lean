import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

namespace IG

theorem crk_zero' (z : Inv) (q : ℕ) : crk z 0 q = 0 := by
  simp [crk]

/-- Identical entries on positions `1..p` give identical rank rows `0..p`, for every column. -/
theorem crk_eq_of_ev (z z' : Inv) (p : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ p → ev z i = ev z' i) :
    ∀ q, crk z p q = crk z' p q := by
  induction p with
  | zero => intro q; rw [crk_zero', crk_zero']
  | succ p ih =>
    intro q
    rw [crk_succ, crk_succ, ih (fun i h1 h2 => h i h1 (by omega)) q,
      h (p + 1) (by omega) le_rfl]

theorem ev_not_lt_aux {z z' : Inv} {j : ℕ}
    (hlt : ev z (j + 1) < ev z' (j + 1))
    (e1 : crk z (j + 1) (ev z (j + 1)) = crk z' (j + 1) (ev z (j + 1)))
    (e2 : crk z j (ev z (j + 1)) = crk z' j (ev z (j + 1))) : False := by
  rw [crk_succ, crk_succ, if_neg (lt_irrefl _), if_pos hlt] at e1
  omega

/-- Converse: equal rank rows `≤ p` (columns `≤ N`) force identical entries on `1..p`. -/
theorem ev_eq_of_crk_eq {N : ℕ} {z z' : Inv} (hz : z ∈ allInvs N) (hz' : z' ∈ allInvs N)
    {p : ℕ} (hpN : p ≤ N)
    (h : ∀ i, i ≤ p → ∀ q, q ≤ N → crk z i q = crk z' i q) :
    ∀ i, 1 ≤ i → i ≤ p → ev z i = ev z' i := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have b1 := ev_le hz (a := j + 1) (by omega) (by omega)
  have b2 := ev_le hz' (a := j + 1) (by omega) (by omega)
  have a1 := h (j + 1) h2 (ev z (j + 1)) b1
  have a2 := h j (by omega) (ev z (j + 1)) b1
  have c1 := h (j + 1) h2 (ev z' (j + 1)) b2
  have c2 := h j (by omega) (ev z' (j + 1)) b2
  rcases lt_trichotomy (ev z (j + 1)) (ev z' (j + 1)) with c | c | c
  · exact (ev_not_lt_aux c a1 a2).elim
  · exact c
  · exact (ev_not_lt_aux c c1.symm c2.symm).elim

/-- First changed position lemma. -/
theorem first_changed_le {N : ℕ} {y x : Inv} (hy : y ∈ allInvs N) (hx : x ∈ allInvs N)
    (hdom : ∀ p q, p ≤ N → q ≤ N → crk y p q ≤ crk x p q)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ N)
    (hev : ∀ i, 1 ≤ i → i < a → ev x i = ev y i) :
    ev y a ≤ ev x a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  by_contra hc
  have hq : ev x (j + 1) < ev y (j + 1) := by omega
  have heq : crk y j (ev x (j + 1)) = crk x j (ev x (j + 1)) :=
    crk_eq_of_ev y x j (fun i h1 h2 => (hev i h1 (by omega)).symm) _
  have := hdom (j + 1) (ev x (j + 1)) ha2 (ev_le hx ha1 ha2)
  rw [crk_succ, crk_succ, if_pos hq, if_neg (lt_irrefl _), heq] at this
  omega

#print axioms crk_eq_of_ev
#print axioms ev_eq_of_crk_eq
#print axioms first_changed_le

end IG
