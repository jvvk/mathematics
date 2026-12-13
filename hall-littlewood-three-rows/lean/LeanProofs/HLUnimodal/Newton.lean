import Mathlib

/-!
Newton's inequalities for nonnegative reals, by an elementary induction on the number of variables.

`E u j` is the `j`-th elementary symmetric function of the list `u`, read off `∏ (1 + u_i y)`, and
`α u j = E u j / C(n, j)`. Adding a variable `u` gives `(n+1) α'_j = (n+1-j) α_j + j u α_{j-1}`, and
`δ_{k+1}^2 - δ_k δ_{k+2} ≥ (α_{k+1} - u α_k)^2` once `α` is log-concave without internal zeros.
(Newton's inequalities: Hardy, Littlewood and Pólya, Inequalities, Thm. 51; proved here, not cited.)
-/

open Polynomial

namespace HLUnimodal

/-- `∏ (1 + u_i y)`. -/
noncomputable def esPoly (u : List ℝ) : ℝ[X] := (u.map fun a ↦ 1 + C a * X).prod

/-- Elementary symmetric functions. -/
noncomputable def E (u : List ℝ) (j : ℕ) : ℝ := (esPoly u).coeff j

/-- Normalised elementary symmetric functions. -/
noncomputable def α (u : List ℝ) (j : ℕ) : ℝ := E u j / (u.length.choose j : ℝ)

lemma E_nil (j : ℕ) : E [] j = if j = 0 then 1 else 0 := by
  simp [E, esPoly, coeff_one]

lemma E_cons_zero (a : ℝ) (u : List ℝ) : E (a :: u) 0 = E u 0 := by
  simp [E, esPoly, List.map_cons, List.prod_cons, add_mul, mul_assoc]

lemma E_cons_succ (a : ℝ) (u : List ℝ) (j : ℕ) :
    E (a :: u) (j + 1) = E u (j + 1) + a * E u j := by
  simp only [E, esPoly, List.map_cons, List.prod_cons, add_mul, one_mul, coeff_add, mul_assoc,
    coeff_C_mul, coeff_X_mul]

lemma E_zero (u : List ℝ) : E u 0 = 1 := by
  induction u with
  | nil => simp [E_nil]
  | cons a u ih => rw [E_cons_zero, ih]

lemma E_eq_zero (u : List ℝ) : ∀ j, u.length < j → E u j = 0 := by
  induction u with
  | nil => intro j hj; simp [E_nil]; omega
  | cons a u ih =>
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp at hj; omega⟩
    simp only [List.length_cons] at hj
    rw [E_cons_succ, ih (i + 1) (by omega), ih i (by omega), mul_zero, add_zero]

lemma E_nonneg (u : List ℝ) (hu : ∀ a ∈ u, 0 ≤ a) : ∀ j, 0 ≤ E u j := by
  induction u with
  | nil => intro j; simp [E_nil]; split_ifs <;> norm_num
  | cons a u ih =>
    intro j
    have ha : 0 ≤ a := hu a (by simp)
    have ih' := ih (fun b hb ↦ hu b (by simp [hb]))
    rcases j with _ | j
    · rw [E_cons_zero]; exact ih' 0
    · rw [E_cons_succ]; exact add_nonneg (ih' _) (mul_nonneg ha (ih' _))

lemma E_eq_choose_mul_α (u : List ℝ) (j : ℕ) : E u j = (u.length.choose j : ℝ) * α u j := by
  rcases le_or_gt j u.length with h | h
  · have : (u.length.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    rw [α, mul_div_cancel₀ _ this]
  · rw [E_eq_zero u j h, α, Nat.choose_eq_zero_of_lt h]; simp

/-- Adding a variable: `(n+1) α'_j = (n+1-j) α_j + j a α_{j-1}`. -/
lemma α_cons (a : ℝ) (u : List ℝ) (j : ℕ) :
    ((u.length : ℝ) + 1) * α (a :: u) j
      = ((u.length : ℝ) + 1 - j) * α u j + (j : ℝ) * a * α u (j - 1) := by
  set n := u.length with hn
  rcases j with _ | i
  · simp [α, E_zero, hn]
  rcases le_or_gt (i + 1) (n + 1) with h | h
  · -- binomial identities
    have hc : ((n + 1).choose (i + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    have id1 : (n.choose (i + 1) : ℝ) * (n + 1) = ((n + 1).choose (i + 1) : ℝ) * (n - i) := by
      have := Nat.choose_mul_succ_eq n (i + 1)
      have h' : ((n + 1 - (i + 1) : ℕ) : ℝ) = n - i := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← h']; exact_mod_cast this
    have id2 : (n.choose i : ℝ) * (n + 1) = ((n + 1).choose (i + 1) : ℝ) * (i + 1) := by
      have := Nat.add_one_mul_choose_eq n i
      have h' : ((n : ℝ) + 1) * (n.choose i : ℝ) = ((n + 1).choose (i + 1) : ℝ) *
          ((i : ℝ) + 1) := by
        exact_mod_cast this
      linarith
    have hl : (a :: u).length = n + 1 := by simp [hn]
    rw [α, hl, E_cons_succ, E_eq_choose_mul_α u (i + 1), E_eq_choose_mul_α u i, ← hn]
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    linear_combination (α u (i + 1)) * id1 + (a * α u i) * id2
  · have hl : (a :: u).length = n + 1 := by simp [hn]
    have h0 : α (a :: u) (i + 1) = 0 := by
      rw [α, E_eq_zero _ _ (by rw [hl]; exact h)]; simp
    have h1 : α u (i + 1) = 0 := by rw [α, E_eq_zero _ _ (by omega)]; simp
    have h2 : α u i = 0 := by rw [α, E_eq_zero _ _ (by omega)]; simp
    simp [h0, h1, h2]

/-- The properties carried by the induction. -/
structure ULC (f : ℕ → ℝ) : Prop where
  zero : f 0 = 1
  nonneg : ∀ j, 0 ≤ f j
  lc : ∀ j, f j * f (j + 2) ≤ f (j + 1) ^ 2
  init : ∀ j, 0 < f (j + 1) → 0 < f j

lemma ULC.strong {f : ℕ → ℝ} (h : ULC f) (j : ℕ) : f j * f (j + 3) ≤ f (j + 1) * f (j + 2) := by
  rcases (h.nonneg (j + 3)).eq_or_lt with h3 | h3
  · rw [← h3, mul_zero]; exact mul_nonneg (h.nonneg _) (h.nonneg _)
  have h2 := h.init _ h3
  have h1 := h.init _ h2
  have l1 := h.lc j
  have l2 := h.lc (j + 1)
  have hp : 0 < f (j + 1) * f (j + 2) := mul_pos h1 h2
  have : (f j * f (j + 3)) * (f (j + 1) * f (j + 2)) ≤ (f (j + 1) * f (j + 2)) *
      (f (j + 1) * f (j + 2)) := by
    have e : (f j * f (j + 3)) * (f (j + 1) * f (j + 2)) = (f j * f (j + 2)) *
        (f (j + 1) * f (j + 3)) := by ring
    rw [e]
    calc (f j * f (j + 2)) * (f (j + 1) * f (j + 3)) ≤ f (j + 1) ^ 2 * f (j + 2) ^ 2 :=
          mul_le_mul l1 (by simpa [add_assoc] using l2) (mul_nonneg (h.nonneg _) (h.nonneg _))
              (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hp

/-- **Newton's inequalities** for nonnegative reals: `α u` is log-concave, nonnegative, with
`α u 0 = 1` and no internal zeros. -/
theorem newton (u : List ℝ) (hu : ∀ a ∈ u, 0 ≤ a) : ULC (α u) := by
  induction u with
  | nil =>
    refine ⟨by simp [α, E_nil], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [α, E_nil, List.length_nil]; split_ifs <;> simp
    · simp [α, E_nil]
    · simp [α, E_nil]
  | cons a u ih =>
    have ha : 0 ≤ a := hu a (by simp)
    have h := ih (fun b hb ↦ hu b (by simp [hb]))
    set n := u.length with hn
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    -- δ_j = (n+1) α'_j
    have hδ := α_cons a u
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [α, E_zero]
    · intro j
      have := hδ j
      rcases le_or_gt j (n + 1) with hj | hj
      · have : 0 ≤ ((n : ℝ) + 1) * α (a :: u) j := by
          rw [this]
          have : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by
            have : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
            linarith
          exact add_nonneg (mul_nonneg this (h.nonneg _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (h.nonneg _))
        exact (mul_nonneg_iff_of_pos_left hn1).1 this
      · rw [α, E_eq_zero _ _ (by simp; omega)]; simp
    · intro k
      -- centre k + 1
      rcases le_or_gt (k + 1) n with hk | hk
      · have e0 := hδ k
        have e1 := hδ (k + 1)
        have e2 := hδ (k + 2)
        simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at e1 e2
        set A0 := α u k; set A1 := α u (k + 1); set A2 := α u (k + 2); set Am := α u (k - 1)
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        have c1 : 0 ≤ ((n : ℝ) + 1 - k) * ((n : ℝ) + 1 - (k + 2)) := by
          apply mul_nonneg <;> linarith
        have l1 : A0 * A2 ≤ A1 ^ 2 := h.lc k
        -- the two inequalities involving α_{k-1}, needed only when k ≥ 1
        have l2 : (k : ℝ) * (Am * A2) ≤ (k : ℝ) * (A0 * A1) := by
          rcases k with _ | k
          · simp
          · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            have := h.strong k; simpa [Am, A0, A1, A2, add_assoc] using this
        have l3 : (k : ℝ) * (Am * A1) ≤ (k : ℝ) * A0 ^ 2 := by
          rcases k with _ | k
          · simp
          · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            have := h.lc k; simpa [Am, A0, A1, add_assoc] using this
        have hA0 := h.nonneg k; have hA1 := h.nonneg (k + 1)
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hnk : (0 : ℝ) ≤ (n : ℝ) - 1 - k := by linarith
        -- (n+1)^2 (δ-inequality)
        have key : (((n : ℝ) + 1) * α (a :: u) k) * (((n : ℝ) + 1) * α (a :: u) (k + 2))
            ≤ (((n : ℝ) + 1) * α (a :: u) (k + 1)) ^ 2 := by
          rw [e0, e1, e2]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left l1 c1,
              mul_le_mul_of_nonneg_left l2 (mul_nonneg hnk ha),
            mul_le_mul_of_nonneg_left l3 (mul_nonneg (by linarith : (0:ℝ) ≤ k + 2) (sq_nonneg a)),
            sq_nonneg (A1 - a * A0)]
        have : ((n : ℝ) + 1) ^ 2 * (α (a :: u) k * α (a :: u) (k + 2))
            ≤ ((n : ℝ) + 1) ^ 2 * α (a :: u) (k + 1) ^ 2 := by nlinarith [key]
        exact le_of_mul_le_mul_left this (by positivity)
      · have : α (a :: u) (k + 2) = 0 := by
          rw [α, E_eq_zero _ _ (by simp; omega)]; simp
        rw [this, mul_zero]; exact sq_nonneg _
    · intro j hj
      have e0 := hδ j
      have e1 := hδ (j + 1)
      simp only [Nat.add_sub_cancel] at e1
      have hpos1 : 0 < ((n : ℝ) + 1) * α (a :: u) (j + 1) := mul_pos hn1 hj
      rw [e1] at hpos1
      have hjn : j + 1 ≤ n + 1 := by
        by_contra hc
        have : α (a :: u) (j + 1) = 0 := by
          rw [α, E_eq_zero _ _ (by simp; omega)]; simp
        linarith
      -- α_j > 0 or (j ≥ 1 and α_{j-1} > 0, a > 0); in both cases δ_j > 0
      have hαj : 0 < α u j := by
        rcases (h.nonneg (j + 1)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, zero_add] at hpos1
          rcases (h.nonneg j).eq_or_lt with h00 | h00
          · rw [← h00, mul_zero] at hpos1; exact absurd hpos1 (lt_irrefl 0)
          · exact h00
        · exact h.init j h0
      have : 0 < ((n : ℝ) + 1) * α (a :: u) j := by
        rw [e0]
        have hjn' : (0 : ℝ) < (n : ℝ) + 1 - j := by
          have : (j : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hjn
          linarith
        have := h.nonneg (j - 1)
        nlinarith [mul_pos hjn' hαj, mul_nonneg (mul_nonneg (Nat.cast_nonneg j) ha) this]
      exact pos_of_mul_pos_right this hn1.le

end HLUnimodal
