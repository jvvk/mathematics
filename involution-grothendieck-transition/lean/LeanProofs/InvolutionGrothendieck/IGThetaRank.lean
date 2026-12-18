import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTheta

open IGF

namespace IG

theorem sv_gt {d q x : ℕ} (hq : q ≠ d) : q < sv d x ↔ q < x := by
  unfold sv; split_ifs <;> omega

theorem crk_suL {d : ℕ} (hd1 : 1 ≤ d) (u : Inv) {q : ℕ} (hq : q ≠ d) :
    ∀ p, crk (suL d u) p q = crk u p q := by
  intro p
  induction p with
  | zero => simp [crk]
  | succ p ih =>
    have h1 := crk_succ (suL d u) p q
    have h2 := crk_succ u p q
    rw [ev_suL hd1] at h1
    have g := sv_gt (d := d) (x := ev u (p + 1)) hq
    split_ifs at h1 h2 <;> omega

theorem crk_susL_low {N d : ℕ} {u : Inv} {q : ℕ} (hq : q ≠ d) :
    ∀ p, p < d → p ≤ N → crk (susL N d u) p q = crk u p q := by
  intro p
  induction p with
  | zero => intro _ _; simp [crk]
  | succ p ih =>
    intro h1 h2
    have c1 := crk_succ (susL N d u) p q
    have c2 := crk_succ u p q
    have x := ev_susL (N := N) (d := d) (u := u) (a := p + 1) (by omega) (by omega)
    have s : sv d (p + 1) = p + 1 := by unfold sv; split_ifs <;> omega
    rw [s] at x
    rw [x] at c1
    have g := sv_gt (d := d) (x := ev u (p + 1)) hq
    have := ih (by omega) (by omega)
    split_ifs at c1 c2 <;> omega

theorem crk_susL_base {N e : ℕ} {u : Inv} {q : ℕ} (hq : q ≠ e + 1) (hN : e + 1 + 1 ≤ N) :
    crk (susL N (e + 1) u) (e + 1 + 1) q = crk u (e + 1 + 1) q := by
  have hlow := crk_susL_low (N := N) (d := e + 1) (u := u) hq e (by omega) (by omega)
  have a1 := crk_succ (susL N (e + 1) u) (e + 1) q
  have a0 := crk_succ (susL N (e + 1) u) e q
  have b1 := crk_succ u (e + 1) q
  have b0 := crk_succ u e q
  have x1 := ev_susL (N := N) (d := e + 1) (u := u) (a := e + 1) (by omega) (by omega)
  have x2 := ev_susL (N := N) (d := e + 1) (u := u) (a := e + 1 + 1) (by omega) (by omega)
  have s1 : sv (e + 1) (e + 1) = e + 1 + 1 := by unfold sv; split_ifs <;> omega
  have s2 : sv (e + 1) (e + 1 + 1) = e + 1 := by unfold sv; split_ifs <;> omega
  rw [s1] at x1
  rw [s2] at x2
  rw [x2] at a1
  rw [x1] at a0
  have g1 := sv_gt (d := e + 1) (x := ev u (e + 1 + 1)) hq
  have g2 := sv_gt (d := e + 1) (x := ev u (e + 1)) hq
  split_ifs at a1 a0 b1 b0 <;> omega

theorem crk_susL_high {N d : ℕ} {u : Inv} {q : ℕ} (hd1 : 1 ≤ d) (hq : q ≠ d) :
    ∀ p, d + 1 ≤ p → p ≤ N → crk (susL N d u) p q = crk u p q := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    intro hN
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    exact crk_susL_base hq hN
  | succ p hp ih =>
    intro hN
    have h1 := crk_succ (susL N d u) p q
    have h2 := crk_succ u p q
    have x := ev_susL (N := N) (d := d) (u := u) (a := p + 1) (by omega) (by omega)
    have s : sv d (p + 1) = p + 1 := by unfold sv; split_ifs <;> omega
    rw [s] at x
    rw [x] at h1
    have g := sv_gt (d := d) (x := ev u (p + 1)) hq
    have := ih (by omega)
    split_ifs at h1 h2 <;> omega

theorem crk_susL_off {N d : ℕ} {u : Inv} (hd1 : 1 ≤ d) {p q : ℕ}
    (hp : p ≤ N) (hpd : p ≠ d) (hq : q ≠ d) :
    crk (susL N d u) p q = crk u p q := by
  rcases Nat.lt_or_gt_of_ne hpd with h | h
  · exact crk_susL_low hq p h hp
  · exact crk_susL_high hd1 hq p (by omega) hp

theorem crk_theta_off {N d : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d) (hdN : d < N)
    {p q : ℕ} (hp : p ≤ N) (hq' : q ≤ N) (hpd : p ≠ d) (hq : q ≠ d) :
    crk (theta N d u) p q = crk u p q := by
  unfold theta
  split_ifs with h
  · exact crk_suL hd1 u hq p
  · exact crk_susL_off hd1 hp hpd hq

theorem crk_susL_row {N d : ℕ} {u : Inv} (hd1 : 1 ≤ d) (hdN : d < N) {q : ℕ} (hq : q ≠ d) :
    crk (susL N d u) d q = crk u (d - 1) q + if q < ev u (d + 1) then 1 else 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hs : e + 1 - 1 = e := by omega
  rw [hs]
  have hlow := crk_susL_low (N := N) (d := e + 1) (u := u) hq e (by omega) (by omega)
  have a0 := crk_succ (susL N (e + 1) u) e q
  have x1 := ev_susL (N := N) (d := e + 1) (u := u) (a := e + 1) (by omega) (by omega)
  have s1 : sv (e + 1) (e + 1) = e + 1 + 1 := by unfold sv; split_ifs <;> omega
  rw [s1] at x1
  rw [x1] at a0
  have g := sv_gt (d := e + 1) (x := ev u (e + 1 + 1)) hq
  split_ifs at a0 ⊢ <;> omega

#print axioms crk_theta_off
#print axioms crk_susL_row

end IG
