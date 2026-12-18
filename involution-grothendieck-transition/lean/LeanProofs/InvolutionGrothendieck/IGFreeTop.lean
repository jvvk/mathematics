import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTop

open IGF

namespace IG

def FreeIn (y : Inv) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧ ev y i < ev y j ∧
    ¬∃ s, i < s ∧ s < j ∧ ev y i < ev y s ∧ ev y s < ev y j

def FreeOut (N : ℕ) (y : Inv) (k l : ℕ) : Prop :=
  FreeIn y k l ∧ l ≤ N

theorem freeIn_iff {n N c : ℕ} {y : Inv} {j k : ℕ} (hw : WForm n N c y)
    (hA : Admissible n N y j k) (i : ℕ) :
    FreeIn y i j ↔ ((c < j ∧ j ≤ n - c ∧ k = j) ∧ c + 1 < j ∧ i = j - 1) := by
  have horb := hw.orbit hA
  unfold Admissible at hA
  obtain ⟨hn, _, _, hj1, hjk, hkn, hev⟩ := hA
  have h2c := hw.2.2.1
  have e := hw.2.2.2
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have ei := e i h1 (by omega)
    rcases horb with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩
    · exfalso
      split_ifs at ei <;> omega
    · have hic : c < i := by
        split_ifs at ei <;> omega
      have hij : i = j - 1 := by
        by_contra hne
        have es := e (i + 1) (by omega) (by omega)
        have key : ev y i < ev y (i + 1) ∧ ev y (i + 1) < ev y j := by
          split_ifs at ei es <;> omega
        exact h4 ⟨i + 1, by omega, by omega, key.1, key.2⟩
      exact ⟨⟨b1, b2, b3⟩, by omega, hij⟩
  · rintro ⟨⟨b1, b2, b3⟩, hc1, hi⟩
    have ei := e i (by omega) (by omega)
    have ej := e j hj1 (by omega)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · split_ifs at ei ej <;> omega
    · rintro ⟨s, h1, h2, _, _⟩
      omega

theorem freeOut_iff {n N c : ℕ} {y : Inv} {j k : ℕ} (hw : WForm n N c y)
    (hA : Admissible n N y j k) (l : ℕ) :
    FreeOut N y k l ↔ l = (if k < n - c then k + 1 else n + 1) := by
  have horb := hw.orbit hA
  unfold Admissible at hA
  obtain ⟨hn, _, _, hj1, hjk, hkn, hev⟩ := hA
  have h2c := hw.2.2.1
  have e := hw.2.2.2
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hl⟩
    have ek := e k h1 (by omega)
    have el := e l (by omega) hl
    rcases horb with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩
    · have hk : ¬ k < n - c := by omega
      rw [if_neg hk]
      by_cases hln : l ≤ n
      · exfalso
        split_ifs at ek el <;> omega
      · by_contra hne
        have en := e (n + 1) (by omega) (by omega)
        have key : ev y k < ev y (n + 1) ∧ ev y (n + 1) < ev y l := by
          split_ifs at ek el en <;> omega
        exact h4 ⟨n + 1, by omega, by omega, key.1, key.2⟩
    · by_cases hk : k < n - c
      · rw [if_pos hk]
        by_contra hne
        have es := e (k + 1) (by omega) (by omega)
        have key : ev y k < ev y (k + 1) ∧ ev y (k + 1) < ev y l := by
          split_ifs at ek es el <;> omega
        exact h4 ⟨k + 1, by omega, by omega, key.1, key.2⟩
      · rw [if_neg hk]
        by_contra hne
        by_cases hln : l ≤ n
        · split_ifs at ek el <;> omega
        · have en := e (n + 1) (by omega) (by omega)
          have key : ev y k < ev y (n + 1) ∧ ev y (n + 1) < ev y l := by
            split_ifs at ek el en <;> omega
          exact h4 ⟨n + 1, by omega, by omega, key.1, key.2⟩
  · intro hl
    have hk1 : 1 ≤ k := by omega
    have ek := e k hk1 (by omega)
    rcases horb with ⟨a1, a2, a3⟩ | ⟨b1, b2, b3⟩
    · have hl' : l = n + 1 := by rw [hl, if_neg (by omega)]
      subst hl'
      have el := e (n + 1) (by omega) (by omega)
      refine ⟨⟨hk1, by omega, ?_, ?_⟩, by omega⟩
      · split_ifs at ek el <;> omega
      · rintro ⟨s, h1, h2, h3, h4⟩
        have es := e s (by omega) (by omega)
        split_ifs at ek el es <;> omega
    · by_cases hk : k < n - c
      · rw [if_pos hk] at hl
        subst hl
        have el := e (k + 1) (by omega) (by omega)
        refine ⟨⟨hk1, by omega, ?_, ?_⟩, by omega⟩
        · split_ifs at ek el <;> omega
        · rintro ⟨s, h1, h2, _, _⟩
          omega
      · rw [if_neg hk] at hl
        subst hl
        have el := e (n + 1) (by omega) (by omega)
        refine ⟨⟨hk1, by omega, ?_, ?_⟩, by omega⟩
        · split_ifs at ek el <;> omega
        · rintro ⟨s, h1, h2, h3, h4⟩
          have es := e s (by omega) (by omega)
          split_ifs at ek el es <;> omega

#print axioms freeIn_iff
#print axioms freeOut_iff

end IG
