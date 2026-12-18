import LeanProofs.InvolutionGrothendieck.IGCore

namespace IG

/-- Interval version. `f` is an abstract map on `[a,b]`.
Hypotheses are `hr` (range), `hi` (involution) and `ha` (every ascent is two fixed points). -/
theorem core (f : ℕ → ℕ) : ∀ k a b, b + 1 - a = k →
    (∀ i, a ≤ i → i ≤ b → a ≤ f i ∧ f i ≤ b) →
    (∀ i, a ≤ i → i ≤ b → f (f i) = i) →
    (∀ d, a ≤ d → d < b → f d < f (d+1) → f d = d ∧ f (d+1) = d+1) →
    ∃ c, 2 * c ≤ b + 1 - a ∧ ∀ i, a ≤ i → i ≤ b →
      f i = if i < a + c ∨ b - c < i then a + b - i else i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a b hk hr hi ha
  by_cases hab : b < a
  · exact ⟨0, by omega, fun i h1 h2 => by omega⟩
  by_cases hfa : f a = a
  · have key : ∀ t, a ≤ t → t ≤ b → ∀ s, a ≤ s → s ≤ t → f s = s := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro hle s hs hst
        have h : s = a := by omega
        rw [h]; exact hfa
      | succ t ht ih2 =>
        intro hle s hs hst
        have hv := hr (t+1) (by omega) hle
        have hfix : f (t+1) = t+1 := by
          by_contra hne
          have hge : t + 1 ≤ f (t+1) := by
            by_contra hlt
            have h3 := ih2 (by omega) (f (t+1)) hv.1 (by omega)
            have h4 := hi (t+1) (by omega) hle
            omega
          have hft := ih2 (by omega) t ht le_rfl
          have h5 := ha t ht (by omega) (by omega)
          exact hne h5.2
        by_cases hs' : s = t + 1
        · rw [hs']; exact hfix
        · exact ih2 (by omega) s hs (by omega)
    refine ⟨0, by omega, fun i h1 h2 => ?_⟩
    rw [if_neg (by omega)]
    exact key i h1 h2 i h1 le_rfl
  · by_cases hfb : f a = b
    · have hab' : a < b := by
        have := hr a le_rfl (by omega)
        omega
      have hfb' : f b = a := by
        have := hi a le_rfl (by omega)
        rw [hfb] at this
        exact this
      have hr' : ∀ i, a + 1 ≤ i → i ≤ b - 1 → a + 1 ≤ f i ∧ f i ≤ b - 1 := by
        intro i h1 h2
        have h0 := hr i (by omega) (by omega)
        have e := hi i (by omega) (by omega)
        have n1 : f i ≠ a := by
          intro h
          rw [h, hfb] at e
          omega
        have n2 : f i ≠ b := by
          intro h
          rw [h, hfb'] at e
          omega
        omega
      have hi' : ∀ i, a + 1 ≤ i → i ≤ b - 1 → f (f i) = i :=
        fun i h1 h2 => hi i (by omega) (by omega)
      have ha' : ∀ d, a + 1 ≤ d → d < b - 1 → f d < f (d+1) →
          f d = d ∧ f (d+1) = d+1 :=
        fun d h1 h2 h3 => ha d (by omega) (by omega) h3
      obtain ⟨c, hc2, hc⟩ := ih (b - 1 + 1 - (a + 1)) (by omega) (a+1) (b-1) rfl hr' hi' ha'
      refine ⟨c + 1, by omega, fun i h1 h2 => ?_⟩
      by_cases hia : i = a
      · rw [hia, hfb]
        rw [if_pos (by omega)]
        omega
      by_cases hib : i = b
      · rw [hib, hfb']
        rw [if_pos (by omega)]
        omega
      · rw [hc i (by omega) (by omega)]
        split_ifs <;> omega
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, f a = m := ⟨_, rfl⟩
      have hrm := hr a le_rfl (by omega)
      rw [hm] at hrm
      have hfm : f m = a := by
        have := hi a le_rfl (by omega)
        rw [hm] at this
        exact this
      have hnb : m ≠ b := fun h => hfb (by rw [hm, h])
      have hna : m ≠ a := fun h => hfa (by rw [hm, h])
      have hr1 := hr (m+1) (by omega) (by omega)
      have h1 : f (m+1) = a := by
        by_contra hne
        have h5 := ha m (by omega) (by omega) (by omega)
        exact hna (by omega)
      have h2 := hi (m+1) (by omega) (by omega)
      rw [h1, hm] at h2
      omega

/-- Terminal classification for `IGF.ev`, all `n`. -/
theorem terminal (n : ℕ) (y : IGF.Inv)
    (hr : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ IGF.ev y i ∧ IGF.ev y i ≤ n)
    (hi : ∀ i, 1 ≤ i → i ≤ n → IGF.ev y (IGF.ev y i) = i)
    (ha : ∀ d, 1 ≤ d → d < n → IGF.ev y d < IGF.ev y (d+1) →
      IGF.ev y d = d ∧ IGF.ev y (d+1) = d+1) :
    ∃ c, 2 * c ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n →
      IGF.ev y i = if i ≤ c ∨ n - c < i then n + 1 - i else i := by
  obtain ⟨c, hc2, hc⟩ := core (IGF.ev y) (n + 1 - 1) 1 n rfl hr hi ha
  refine ⟨c, by omega, fun i h1 h2 => ?_⟩
  rw [hc i h1 h2]
  split_ifs <;> omega

#print axioms core
#print axioms terminal

end IG
