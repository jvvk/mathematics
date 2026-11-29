import LeanProofs.AlignmentKSet.Basic

/-!
# Every point of the hypersimplex is the marginal vector of a mixed strategy on `k`-sets

Pipage induction on the number of fractional coordinates: two fractional coordinates `i ≠ j` exist
    (the sum is an
integer), and moving along `e_i - e_j` in both directions until a coordinate hits `0` or `1` writes
`x` as a convex
combination of two points with fewer fractional coordinates.
-/

open Finset

namespace AlignmentKSet

variable {n : ℕ}

/-- Fractional coordinates. -/
noncomputable def frac (x : Fin n → ℝ) : Finset (Fin n) := univ.filter fun i => 0 < x i ∧ x i < 1

lemma marg_comb (a b : ℝ) (p q : Finset (Fin n) → ℝ) (i : Fin n) :
    marg (fun S => a * p S + b * q S) i = a * marg p i + b * marg q i := by
  unfold marg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- A `0/1` vector with sum `k` is the marginal of a pure strategy. -/
lemma exists_mixed_integral (k : ℕ) (x : Fin n → ℝ) (h01 : ∀ i, x i = 0 ∨ x i = 1)
    (hs : ∑ i, x i = k) : ∃ p, IsMixed k p ∧ marg p = x := by
  set S := univ.filter fun i => x i = 1
  have hx : x = ind S := by
    funext i; unfold ind
    rcases h01 i with h | h <;> simp [S, h]
  have hS : S.card = k := by
    have := hs; rw [hx, sum_ind] at this; exact_mod_cast this
  refine ⟨fun T => if T = S then 1 else 0, ⟨fun T => by split_ifs <;> norm_num, by simp,
    fun T hT => by
      by_cases h : T = S
      · rw [h, hS]
      · simp [h] at hT⟩, ?_⟩
  funext i; unfold marg; rw [hx]; simp

lemma two_frac (k : ℕ) (x : Fin n → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1)
    (hs : ∑ i, x i = k) {i : Fin n} (hi : i ∈ frac x) : ∃ j ∈ frac x, j ≠ i := by
  by_contra hne
  push Not at hne
  have hi' : 0 < x i ∧ x i < 1 := by simpa [frac] using hi
  have h01 : ∀ j, j ≠ i → x j = 0 ∨ x j = 1 := by
    intro j hj
    by_contra h; push Not at h
    have : j ∈ frac x := by
      simp only [frac, mem_filter, mem_univ, true_and]
      exact ⟨lt_of_le_of_ne (h0 j) (Ne.symm h.1), lt_of_le_of_ne (h1 j) h.2⟩
    exact hj (hne j this)
  set S := univ.filter fun j => x j = 1
  have hiS : i ∉ S := by simp [S, hi'.2.ne]
  have hx : ∀ j, x j = ind S j + (if j = i then x i else 0) := by
    intro j; unfold ind
    by_cases hj : j = i
    · subst hj; simp [hiS]
    · rcases h01 j hj with h | h <;> simp [S, h, hj]
  have hsum : (k : ℝ) = S.card + x i := by
    rw [← hs, Finset.sum_congr rfl fun j _ => hx j, Finset.sum_add_distrib, sum_ind]; simp
  have hz : x i = ((k - S.card : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℤ) < k - S.card := by exact_mod_cast (hz ▸ hi'.1)
  have hlt : ((k - S.card : ℤ) : ℝ) < 1 := hz ▸ hi'.2
  have : (k - S.card : ℤ) < 1 := by exact_mod_cast hlt
  omega

/-- Moving two fractional coordinates `i ≠ j` in opposite directions until one hits `0` or `1`. -/
lemma endpoint (x : Fin n → ℝ) {i j : Fin n} (hji : j ≠ i) (hi : i ∈ frac x) (hj : j ∈ frac x)
    (h0 : ∀ l, 0 ≤ x l) (h1 : ∀ l, x l ≤ 1) (γ : ℝ)
    (bi0 : 0 ≤ x i + γ) (bi1 : x i + γ ≤ 1) (bj0 : 0 ≤ x j - γ) (bj1 : x j - γ ≤ 1)
    (hit : x i + γ = 0 ∨ x i + γ = 1 ∨ x j - γ = 0 ∨ x j - γ = 1) :
    let y : Fin n → ℝ := fun l => x l + γ * ((if l = i then 1 else 0) - (if l = j then 1 else 0))
    (∀ l, 0 ≤ y l) ∧ (∀ l, y l ≤ 1) ∧ ∑ l, y l = ∑ l, x l ∧ (frac y).card < (frac x).card := by
  intro y
  have hyi : y i = x i + γ := by simp [y, hji.symm]
  have hyj : y j = x j - γ := by simp [y, hji]; ring
  have hyl : ∀ l, l ≠ i → l ≠ j → y l = x l := fun l h1 h2 => by simp [y, h1, h2]
  refine ⟨fun l => ?_, fun l => ?_, ?_, ?_⟩
  · by_cases h1' : l = i
    · subst h1'; rw [hyi]; exact bi0
    by_cases h2' : l = j
    · subst h2'; rw [hyj]; exact bj0
    rw [hyl l h1' h2']; exact h0 l
  · by_cases h1' : l = i
    · subst h1'; rw [hyi]; exact bi1
    by_cases h2' : l = j
    · subst h2'; rw [hyj]; exact bj1
    rw [hyl l h1' h2']; exact h1 l
  · simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · rcases hit with h | h | h | h
      · exact ⟨i, hi, by simp [frac, hyi, h]⟩
      · exact ⟨i, hi, by simp [frac, hyi, h]⟩
      · exact ⟨j, hj, by simp [frac, hyj, h]⟩
      · exact ⟨j, hj, by simp [frac, hyj, h]⟩
    · intro l hl
      by_cases h1' : l = i
      · subst h1'; exact hi
      by_cases h2' : l = j
      · subst h2'; exact hj
      have := hl; simp only [frac, mem_filter, mem_univ, true_and] at this ⊢
      rwa [hyl l h1' h2'] at this

theorem exists_mixed (k : ℕ) : ∀ (m : ℕ) (x : Fin n → ℝ), (frac x).card = m → (∀ i, 0 ≤ x i) →
    (∀ i, x i ≤ 1) → ∑ i, x i = k → ∃ p, IsMixed k p ∧ marg p = x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hm h0 h1 hs
  by_cases hfr : frac x = ∅
  · refine exists_mixed_integral k x (fun i => ?_) hs
    by_contra h; push Not at h
    have : i ∈ frac x := by
      simp only [frac, mem_filter, mem_univ, true_and]
      exact ⟨lt_of_le_of_ne (h0 i) (Ne.symm h.1), lt_of_le_of_ne (h1 i) h.2⟩
    simp [hfr] at this
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hfr
  obtain ⟨j, hj, hji⟩ := two_frac k x h0 h1 hs hi
  have hi' : 0 < x i ∧ x i < 1 := by simpa [frac] using hi
  have hj' : 0 < x j ∧ x j < 1 := by simpa [frac] using hj
  set α := min (1 - x i) (x j) with hα
  set β := min (x i) (1 - x j) with hβ
  have hαpos : 0 < α := lt_min (by linarith) hj'.1
  have hβpos : 0 < β := lt_min hi'.1 (by linarith)
  have hα1 : α ≤ 1 - x i := min_le_left _ _
  have hα2 : α ≤ x j := min_le_right _ _
  have hβ1 : β ≤ x i := min_le_left _ _
  have hβ2 : β ≤ 1 - x j := min_le_right _ _
  have hitα : x i + α = 1 ∨ x j - α = 0 := by
    rcases min_choice (1 - x i) (x j) with h | h
    · left; rw [hα, h]; ring
    · right; rw [hα, h]; ring
  have hitβ : x i + -β = 0 ∨ x j - -β = 1 := by
    rcases min_choice (x i) (1 - x j) with h | h
    · left; rw [hβ, h]; ring
    · right; rw [hβ, h]; ring
  obtain ⟨pa0, pa1, pas, pac⟩ := endpoint x hji hi hj h0 h1 α (by linarith) (by linarith)
    (by linarith) (by linarith) (by rcases hitα with h | h <;> simp [h])
  obtain ⟨pb0, pb1, pbs, pbc⟩ := endpoint x hji hi hj h0 h1 (-β) (by linarith) (by linarith)
    (by linarith) (by linarith) (by rcases hitβ with h | h <;> simp [h])
  obtain ⟨pa, hpa, hma⟩ := ih _ (hm ▸ pac) _ rfl pa0 pa1 (pas.trans hs)
  obtain ⟨pb, hpb, hmb⟩ := ih _ (hm ▸ pbc) _ rfl pb0 pb1 (pbs.trans hs)
  have hab : 0 < α + β := by linarith
  refine ⟨fun S => β / (α + β) * pa S + α / (α + β) * pb S, ⟨fun S => ?_, ?_, fun S hS => ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (hpa.nonneg S))
      (mul_nonneg (by positivity) (hpb.nonneg S))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpa.sum_one, hpb.sum_one]
    field_simp
    ring
  · by_cases h : pa S = 0
    · have : pb S ≠ 0 := by intro h'; apply hS; simp [h, h']
      exact hpb.card S this
    · exact hpa.card S h
  · funext l
    rw [marg_comb, hma, hmb]
    field_simp
    ring

end AlignmentKSet
