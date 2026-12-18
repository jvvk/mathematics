import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

open IGF

set_option maxHeartbeats 3000000

namespace IG

theorem ev_susL {N d : ℕ} {u : Inv} {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev (susL N d u) a = sv d (ev u (sv d a)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hb : b < N := by omega
  simp [ev, susL, List.getD_eq_getElem?_getD, hb]

theorem sv_zero {d : ℕ} (hd : 1 ≤ d) : sv d 0 = 0 := by
  have h1 : ¬ (0 = d) := by omega
  have h2 : ¬ (0 = d + 1) := by omega
  unfold sv
  rw [if_neg h1, if_neg h2]

theorem ev_suL {d : ℕ} (hd : 1 ≤ d) (u : Inv) (a : ℕ) :
    ev (suL d u) a = sv d (ev u a) := by
  have h0 := sv_zero hd
  unfold ev suL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : u[a - 1]? with
  | none => simp [h0]
  | some v => simp

theorem sv_invol (d x : ℕ) : sv d (sv d x) = x := by
  unfold sv; split_ifs <;> omega

theorem sv_range {d N x : ℕ} (hd : 1 ≤ d) (hdN : d < N) (h1 : 1 ≤ x) (h2 : x ≤ N) :
    1 ≤ sv d x ∧ sv d x ≤ N := by
  unfold sv; split_ifs <;> omega

theorem sv_lt {d x y : ℕ} (h : x < y) (hne : ¬ (x = d ∧ y = d + 1)) :
    sv d x < sv d y := by
  unfold sv; split_ifs <;> omega

theorem susL_eq_iff {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) :
    susL N d y = y ↔ ∀ a, 1 ≤ a → a ≤ N → sv d (ev y (sv d a)) = ev y a := by
  constructor
  · intro h a h1 h2
    have := ev_susL (N := N) (d := d) (u := y) h1 h2
    rw [h] at this
    exact this.symm
  · intro h
    apply List.ext_getElem
    · simp [susL, mem_allInvs_length hy]
    · intro i hi hi'
      have hN : i < N := by simpa [susL] using hi
      have e1 : ev (susL N d y) (i + 1) = (susL N d y)[i] := by
        simp [ev, List.getD_eq_getElem?_getD, hi]
      have e2 : ev y (i + 1) = y[i] := by
        simp [ev, List.getD_eq_getElem?_getD, hi']
      rw [← e1, ← e2, ev_susL (by omega) (by omega)]
      exact h (i + 1) (by omega) (by omega)

theorem susL_fixed_iff {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    susL N d y = y ↔
      ((ev y d = d ∧ ev y (d + 1) = d + 1) ∨ (ev y d = d + 1 ∧ ev y (d + 1) = d)) := by
  rw [susL_eq_iff hy]
  constructor
  · intro h
    have ha := h d hd1 (by omega)
    have hb := h (d + 1) (by omega) (by omega)
    have s1 : sv d d = d + 1 := by simp [sv]
    have s2 : sv d (d + 1) = d := by simp [sv]
    rw [s1] at ha
    rw [s2] at hb
    by_cases he : ev y d = d
    · left
      refine ⟨he, ?_⟩
      rw [he] at hb
      rw [← hb, s1]
    · by_cases he2 : ev y d = d + 1
      · right
        refine ⟨he2, ?_⟩
        rw [he2] at hb
        rw [← hb, s2]
      · exfalso
        have hs : sv d (ev y d) = ev y d := by
          unfold sv; rw [if_neg he, if_neg he2]
        rw [hs] at hb
        have := ev_inj hy hd1 (by omega) (by omega) (by omega) hb
        omega
  · intro h a h1 h2
    have s1 : sv d d = d + 1 := by simp [sv]
    have s2 : sv d (d + 1) = d := by simp [sv]
    by_cases ha : a = d
    · subst ha
      rw [s1]
      rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · rw [q, s2, p]
      · rw [q, p, s1]
    by_cases hb : a = d + 1
    · subst hb
      rw [s2]
      rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · rw [p, s1, q]
      · rw [p, s2, q]
    have sa : sv d a = a := by unfold sv; rw [if_neg ha, if_neg hb]
    rw [sa]
    have hinv := ev_invol hy h1 h2
    have hr := ev_range hy h1 h2
    have c1 : ev y a ≠ d := by
      intro hc
      rw [hc] at hinv
      rcases h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
    have c2 : ev y a ≠ d + 1 := by
      intro hc
      rw [hc] at hinv
      rcases h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
    unfold sv; rw [if_neg c1, if_neg c2]

#print axioms ev_susL
#print axioms ev_suL
#print axioms sv_invol
#print axioms sv_range
#print axioms sv_lt
#print axioms susL_fixed_iff

end IG
