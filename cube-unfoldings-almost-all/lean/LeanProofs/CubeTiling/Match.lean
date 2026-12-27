import LeanProofs.CubeTiling.Swap
import LeanProofs.CubeTiling.Colouring

/-!
# The random pairing

`cj opp σ`, for a uniformly random permutation `σ`, is a uniformly random pairing. Prescribing the
partners of `j` cells has probability at most `(N - 2 j)⁻¹ ^ j`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour
open scoped Classical

variable {V : Type} [Fintype V]

/-- Probability over the random pairing. -/
def mprob (opp : V → V) (A : (V → V) → Prop) : ℝ :=
  prob (unif (Equiv.Perm V)) fun σ => A (cj opp σ)

variable {opp : V → V}

theorem mprob_mono {A B : (V → V) → Prop} (h : ∀ μ, IsPairing μ → A μ → B μ) (hopp : IsPairing opp) :
    mprob opp A ≤ mprob opp B := prob_mono _ fun σ hσ => h _ (cj_pairing hopp σ) hσ

theorem cj_mul (σ π : Equiv.Perm V) : cj opp (π * σ) = cj (cj opp σ) π := by
  funext v; simp [cj, Equiv.Perm.mul_def]

/-- The law of the pairing is invariant. -/
theorem mprob_conj (A : (V → V) → Prop) (π : Equiv.Perm V) :
    mprob opp (fun μ => A (cj μ π)) = mprob opp A := by
  unfold mprob prob
  have := mean_unif_equiv (Equiv.mulLeft π) fun σ => if A (cj opp σ) then (1 : ℝ) else 0
  rw [← this]
  simp only [Equiv.coe_mulLeft, cj_mul]

theorem prob_sum_le {A B : Type} [Fintype A] (P : Law A) (s : Finset B) (U : B → A → Prop) (W : A → Prop)
    (h1 : ∀ b ∈ s, ∀ a, U b a → W a) (h2 : ∀ a, ∀ b ∈ s, ∀ b' ∈ s, U b a → U b' a → b = b') :
    ∑ b ∈ s, prob P (U b) ≤ prob P W := by
  unfold prob mean
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (P.pos a)
  rw [Finset.sum_boole]
  change _ ≤ if W a then (1 : ℝ) else 0
  by_cases hW : W a
  · rw [if_pos hW]
    have : #(s.filter fun b => U b a) ≤ 1 := Finset.card_le_one.2 fun b hb b' hb' =>
      h2 a b (mem_filter.1 hb).1 b' (mem_filter.1 hb').1 (mem_filter.1 hb).2 (mem_filter.1 hb').2
    exact_mod_cast this
  · rw [if_neg hW, Finset.filter_eq_empty_iff.2 fun b hb h => hW (h1 b hb a h)]; simp

theorem mprob_nonneg (A : (V → V) → Prop) : 0 ≤ mprob opp A := by
  unfold mprob prob mean
  exact Finset.sum_nonneg fun σ _ => mul_nonneg ((unif _).pos σ) (by
    dsimp only; split_ifs <;> norm_num)

/-- **Prescribed partners.** -/
theorem match_prob (hopp : IsPairing opp) (n : ℕ) (hn : 2 * n < Fintype.card V) (U : Finset V)
    (w : V → V) : #U ≤ n → (∀ u ∈ U, ∀ u' ∈ U, w u ≠ u') →
    mprob opp (fun μ => ∀ u ∈ U, μ u = w u) ≤ ((Fintype.card V : ℝ) - 2 * n)⁻¹ ^ #U := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 * n := by
    have : ((2 * n : ℕ) : ℝ) < Fintype.card V := by exact_mod_cast hn
    push_cast at this; linarith
  induction U using Finset.induction_on with
  | empty =>
    intro _ _
    unfold mprob prob mean
    simp only [Finset.notMem_empty, false_imp_iff, implies_true, if_true, mul_one, Finset.card_empty,
      pow_zero]
    exact (unif _).total.le
  | insert u U hu ih =>
    intro hc hw
    rw [Finset.card_insert_of_notMem hu] at hc ⊢
    have ih := ih (by omega) fun a ha b hb => hw a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    let T : Finset V := insert u (U ∪ U.image w)
    let A : (V → V) → Prop := fun μ => ∀ a ∈ U, μ a = w a
    have hT : #T ≤ 2 * n := by
      change #(insert u (U ∪ U.image w)) ≤ 2 * n
      have h1 := Finset.card_insert_le u (U ∪ U.image w)
      have h2 := Finset.card_union_le U (U.image w)
      have h3 : #(U.image w) ≤ #U := Finset.card_image_le
      omega
    by_cases hwT : w u ∈ T
    · refine le_trans (le_of_eq ?_) (by positivity)
      unfold mprob
      refine prob_false _ fun σ hσ => ?_
      have hp := cj_pairing hopp σ
      have h1 := hσ u (mem_insert_self _ _)
      rcases mem_insert.1 hwT with h | h
      · exact hw u (mem_insert_self _ _) u (mem_insert_self _ _) h
      rcases mem_union.1 h with h | h
      · exact hw u (mem_insert_self _ _) _ (mem_insert_of_mem h) rfl
      · obtain ⟨a, ha, e⟩ := mem_image.1 h
        have h2 := hσ a (mem_insert_of_mem ha)
        rw [e, ← h1] at h2
        have : a = u := by rw [← hp.invol a, h2, hp.invol]
        exact hu (this ▸ ha)
    have key : ∀ v ∈ univ \ T, mprob opp (fun μ => A μ ∧ μ u = v) = mprob opp (fun μ => A μ ∧ μ u = w u) := by
      intro v hv
      have hv' : v ∉ T := (mem_sdiff.1 hv).2
      rw [← mprob_conj _ (Equiv.swap v (w u))]
      congr 1
      funext μ
      have hfix : ∀ t ∈ T, Equiv.swap v (w u) t = t := fun t ht =>
        Equiv.swap_apply_of_ne_of_ne (fun e => hv' (e ▸ ht)) fun e => hwT (e ▸ ht)
      have hfix' : ∀ t ∈ T, (Equiv.swap v (w u)).symm t = t := fun t ht => by
        rw [Equiv.symm_swap]; exact hfix t ht
      have huT : u ∈ T := mem_insert_self _ _
      refine propext (and_congr (forall₂_congr fun a ha => ?_) ?_)
      · have h1 : a ∈ T := mem_insert_of_mem (mem_union_left _ ha)
        have h2 : w a ∈ T := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ ha))
        rw [cj, hfix' a h1, ← Equiv.eq_symm_apply, hfix' _ h2]
      · rw [cj, hfix' u huT, ← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    have h1 := prob_sum_le (unif (Equiv.Perm V)) (univ \ T) (fun v σ => A (cj opp σ) ∧ cj opp σ u = v)
      (fun σ => A (cj opp σ)) (fun v _ σ h => h.1) (fun σ v _ v' _ h h' => h.2.symm.trans h'.2)
    have h2 : ∑ v ∈ univ \ T, mprob opp (fun μ => A μ ∧ μ u = v) ≤ mprob opp A := h1
    rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (Fintype.card V : ℝ) - 2 * n ≤ #(univ \ T) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [Finset.card_univ] at this
      have h4 : Fintype.card V ≤ #(univ \ T) + 2 * n := by omega
      have : (Fintype.card V : ℝ) ≤ #(univ \ T) + 2 * n := by exact_mod_cast h4
      linarith
    have h4 : mprob opp (fun μ => ∀ a ∈ insert u U, μ a = w a) = mprob opp (fun μ => A μ ∧ μ u = w u) := by
      congr 1; funext μ
      rw [Finset.forall_mem_insert, and_comm]
    rw [h4, pow_succ, mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right h3 (mprob_nonneg _)) (h2.trans ih)

end CubeTiling
