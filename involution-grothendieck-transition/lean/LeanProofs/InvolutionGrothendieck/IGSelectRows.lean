import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaRank
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

set_option maxHeartbeats 5000000

namespace IG

def CutD (d t : ℕ) (u : Inv) : Prop := t ≤ ev u d ∧ ev u (d + 1) < t
def CutA (d t : ℕ) (u : Inv) : Prop := ev u d < t ∧ t ≤ ev u (d + 1)

theorem sv_lt_iff {d t x : ℕ} (ht : t ≠ d + 1) : sv d x < t ↔ x < t := by
  unfold sv; split_ifs <;> omega

theorem susL_ne_of_cutD {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutD d t u) : susL N d u ≠ u := by
  intro hf
  rcases (susL_fixed_iff hy hd1 hd2).1 hf with ⟨p, q⟩ | ⟨p, q⟩ <;>
    · unfold CutD at h; omega

theorem susL_ne_of_cutA {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutA d t u) : susL N d u ≠ u := by
  intro hf
  rcases (susL_fixed_iff hy hd1 hd2).1 hf with ⟨p, q⟩ | ⟨p, q⟩ <;>
    · unfold CutA at h; omega

theorem theta_eq_of_ne {N d : ℕ} {u : Inv} (h : susL N d u ≠ u) :
    theta N d u = susL N d u := by
  unfold theta; rw [if_neg h]

theorem theta_eq_susL_of_cutD {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutD d t u) : theta N d u = susL N d u :=
  theta_eq_of_ne (susL_ne_of_cutD hy hd1 hd2 ht h)

theorem theta_eq_susL_of_cutA {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutA d t u) : theta N d u = susL N d u :=
  theta_eq_of_ne (susL_ne_of_cutA hy hd1 hd2 ht h)

theorem ev_susL_d {N d : ℕ} {u : Inv} (hd1 : 1 ≤ d) (hd2 : d < N) :
    ev (susL N d u) d = sv d (ev u (d + 1)) ∧
    ev (susL N d u) (d + 1) = sv d (ev u d) := by
  have e1 := ev_susL (N := N) (d := d) (u := u) (a := d) hd1 (by omega)
  have e2 := ev_susL (N := N) (d := d) (u := u) (a := d + 1) (by omega) (by omega)
  have s1 : sv d d = d + 1 := by simp [sv]
  have s2 : sv d (d + 1) = d := by simp [sv]
  rw [s1] at e1
  rw [s2] at e2
  exact ⟨e1, e2⟩

theorem cutD_to_cutA {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutD d t u) :
    theta N d u = susL N d u ∧ CutA d t (theta N d u) := by
  have he := theta_eq_susL_of_cutD hy hd1 hd2 ht h
  refine ⟨he, ?_⟩
  obtain ⟨e1, e2⟩ := ev_susL_d (N := N) (d := d) (u := u) hd1 hd2
  have g1 := sv_lt_iff (d := d) (t := t) (x := ev u (d + 1)) ht
  have g2 := sv_lt_iff (d := d) (t := t) (x := ev u d) ht
  unfold CutA
  rw [he, e1, e2]
  unfold CutD at h
  omega

theorem cutA_to_cutD {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutA d t u) :
    theta N d u = susL N d u ∧ CutD d t (theta N d u) := by
  have he := theta_eq_susL_of_cutA hy hd1 hd2 ht h
  refine ⟨he, ?_⟩
  obtain ⟨e1, e2⟩ := ev_susL_d (N := N) (d := d) (u := u) hd1 hd2
  have g1 := sv_lt_iff (d := d) (t := t) (x := ev u (d + 1)) ht
  have g2 := sv_lt_iff (d := d) (t := t) (x := ev u d) ht
  unfold CutD
  rw [he, e1, e2]
  unfold CutA at h
  omega

theorem crk_two (u : Inv) {d : ℕ} (hd1 : 1 ≤ d) (Q : ℕ) :
    crk u (d + 1) Q = crk u (d - 1) Q + (if Q < ev u d then 1 else 0)
      + (if Q < ev u (d + 1) then 1 else 0) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hs : e + 1 - 1 = e := by omega
  rw [hs]
  have a := crk_succ u (e + 1) Q
  have b := crk_succ u e Q
  split_ifs at a b ⊢ <;> omega

theorem selector_cutD {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutD d t u) {Q : ℕ} (hq : Q ≠ d) :
    (Q < t → crk (theta N d u) d Q + 1 = crk u (d + 1) Q) ∧
    (t ≤ Q → crk (theta N d u) d Q = crk u (d - 1) Q) := by
  rw [theta_eq_susL_of_cutD hy hd1 hd2 ht h]
  have r := crk_susL_row (N := N) (u := u) hd1 hd2 hq
  have two := crk_two u hd1 Q
  unfold CutD at h
  constructor <;> intro hQ <;> split_ifs at r two <;> omega

theorem selector_cutA {N d t : ℕ} {u : Inv} (hy : u ∈ allInvs N) (hd1 : 1 ≤ d)
    (hd2 : d < N) (ht : t ≠ d + 1) (h : CutA d t u) {Q : ℕ} (hq : Q ≠ d) :
    (Q < t → crk (theta N d u) d Q = crk u (d - 1) Q + 1) ∧
    (t ≤ Q → crk (theta N d u) d Q = crk u (d + 1) Q) := by
  rw [theta_eq_susL_of_cutA hy hd1 hd2 ht h]
  have r := crk_susL_row (N := N) (u := u) hd1 hd2 hq
  have two := crk_two u hd1 Q
  unfold CutA at h
  constructor <;> intro hQ <;> split_ifs at r two <;> omega

#print axioms cutD_to_cutA
#print axioms cutA_to_cutD
#print axioms selector_cutD
#print axioms selector_cutA

end IG
