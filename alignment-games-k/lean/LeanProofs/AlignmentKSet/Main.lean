import LeanProofs.AlignmentKSet.Exist

/-!
# Solution of the alignment game `Γ([n]^(k), [n]^(k))` with equal costs and penalties

Gerum and Lidbetter (arXiv:2509.04509, Section 5.2) solve `k = 1` and leave `k ≥ 2` open. For
    weights `c_i > 0`
and `1 ≤ k ≤ n/2`:

* `optimal_of_levels` (part (b)): for any levels `0 ≤ s ≤ t` satisfying the level conditions, any
mixed
  strategies on `k`-sets with the two-level marginals `xS`, `yS` are optimal, with value `∑ c_i
  xS_i + k t`;
* `solution` (part (a) with (b)): such levels and such mixed strategies exist.

`solution_compl` transfers the solution to `k ≥ n/2` by complementation (the source's Lemma 8(i)).
-/

open Finset

namespace AlignmentKSet

variable {n : ℕ} {c : Fin n → ℝ} {k : ℕ}

/-- The value of the game for the levels `(s, t)`. -/
noncomputable def value (c : Fin n → ℝ) (k : ℕ) (s t : ℝ) : ℝ := ∑ i, c i * xS c k s t i + k * t

/-- **Part (b).** Mixed strategies with the two-level marginals are optimal. -/
theorem optimal_of_levels (hc : ∀ i, 0 < c i) {s t : ℝ} (hL : Levels c k s t)
    {p q : Finset (Fin n) → ℝ} (hp : IsMixed k p) (hq : IsMixed k q)
    (hpx : marg p = xS c k s t) (hqy : marg q = yS c k s t) :
    (∀ H : Finset (Fin n), H.card = k → ∑ S, p S * cost c S H ≤ value c k s t) ∧
    (∀ S : Finset (Fin n), S.card = k → value c k s t ≤ ∑ H, q H * cost c S H) := by
  obtain ⟨h1, h2⟩ := levels_optimal hc hL
  have hv := value_eq hc hL
  refine ⟨fun H hH => ?_, fun S hS => ?_⟩
  · rw [mixed_vs_pure c hp H, hpx, value, ← hv]; exact h1 H hH
  · rw [pure_vs_mixed c hq S, hqy, value, ← hv]; exact h2 S hS

/-- **Main theorem.** For `c_i > 0`, `1 ≤ k` and `2k ≤ n`, there are levels `0 ≤ s ≤ t` and mixed
strategies on
`k`-sets with the two-level marginals that are optimal for the Searcher and the Hider; the value is
`∑ c_i xS_i + k t`. -/
theorem solution (hc : ∀ i, 0 < c i) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ s t : ℝ, Levels c k s t ∧ ∃ p q : Finset (Fin n) → ℝ, IsMixed k p ∧ IsMixed k q ∧
      marg p = xS c k s t ∧ marg q = yS c k s t ∧
      (∀ H : Finset (Fin n), H.card = k → ∑ S, p S * cost c S H ≤ value c k s t) ∧
      (∀ S : Finset (Fin n), S.card = k → value c k s t ≤ ∑ H, q H * cost c S H) := by
  obtain ⟨s, t, hL⟩ := exists_levels hc hk hkn
  obtain ⟨p, hp, hpx⟩ := exists_mixed k _ (xS c k s t) rfl (fun i => (xS_box hc hL i).1)
    (fun i => (xS_box hc hL i).2) (sum_xS hc hL)
  obtain ⟨q, hq, hqy⟩ := exists_mixed k _ (yS c k s t) rfl (fun i => (yS_box hc hL i).1)
    (fun i => (yS_box hc hL i).2) (sum_yS hL)
  exact ⟨s, t, hL, p, q, hp, hq, hpx, hqy, optimal_of_levels hc hL hp hq hpx hqy⟩

/-! ## Complementation (`k ≥ n/2`) -/

lemma cost_compl (c : Fin n → ℝ) (S H : Finset (Fin n)) : cost c Sᶜ Hᶜ = cost c S H := by
  unfold cost; rw [compl_symmDiff_compl]

/-- Complement of a mixed strategy. -/
def complStrat (p : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ := p Sᶜ

lemma sum_compl (f : Finset (Fin n) → ℝ) : ∑ S, f Sᶜ = ∑ S, f S :=
  Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ fun _ => rfl

lemma isMixed_compl {p : Finset (Fin n) → ℝ} (hp : IsMixed k p) : IsMixed (n - k) (complStrat p)
    where
  nonneg S := hp.nonneg _
  sum_one := by unfold complStrat; rw [sum_compl (f := p), hp.sum_one]
  card S h := by
    have := hp.card _ h
    have hle := Finset.card_le_univ S
    rw [Finset.card_compl, Fintype.card_fin] at this; rw [Fintype.card_fin] at hle; omega

/-- **The case `k ≥ n/2`.** Complementing the strategies of the game with `n - k` solves the game
with `k`
(the source's Lemma 8(i)): the value is the same. -/
theorem solution_compl (hc : ∀ i, 0 < c i) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ V : ℝ, ∃ p q : Finset (Fin n) → ℝ, IsMixed (n - k) p ∧ IsMixed (n - k) q ∧
      (∀ H : Finset (Fin n), H.card = n - k → ∑ S, p S * cost c S H ≤ V) ∧
      (∀ S : Finset (Fin n), S.card = n - k → V ≤ ∑ H, q H * cost c S H) := by
  obtain ⟨s, t, _, p, q, hp, hq, _, _, h1, h2⟩ := solution hc hk hkn
  refine ⟨value c k s t, complStrat p, complStrat q, isMixed_compl hp, isMixed_compl hq,
    fun H hH => ?_, fun S hS => ?_⟩
  · have hHc : Hᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have := h1 Hᶜ hHc
    unfold complStrat
    rw [← sum_compl (f := fun S => p Sᶜ * cost c S H)]
    simpa only [compl_compl, ← cost_compl c _ H] using this
  · have hSc : Sᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have := h2 Sᶜ hSc
    unfold complStrat
    rw [← sum_compl (f := fun H => q Hᶜ * cost c S H)]
    simpa only [compl_compl, ← cost_compl c S] using this

end AlignmentKSet
