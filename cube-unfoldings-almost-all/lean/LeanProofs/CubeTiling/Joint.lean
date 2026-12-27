import LeanProofs.CubeTiling.Match
import LeanProofs.CubeTiling.Subtrees

/-!
# A random rooted tree with a random pairing
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V]

/-- The mean over a uniformly random rooted tree and an independent random pairing. -/
def Ex (opp : V → V) (f : (V → Option V) → (V → V) → ℝ) : ℝ :=
  (∑ q ∈ rootedTrees V, mean (unif (Equiv.Perm V)) fun σ => f q (cj opp σ)) /
    (Fintype.card V : ℝ) ^ (Fintype.card V - 1)

def Pr (opp : V → V) (A : (V → Option V) → (V → V) → Prop) : ℝ :=
  Ex opp fun q μ => if A q μ then 1 else 0

variable {opp : V → V}

omit [Nonempty V] in
theorem mean_mono' {A : Type} [Fintype A] (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    mean P f ≤ mean P g := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.pos a)

theorem total_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ (Fintype.card V - 1) := by
  have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  positivity

theorem Ex_mono (hopp : IsPairing opp) {f g : (V → Option V) → (V → V) → ℝ}
    (h : ∀ q o μ, RT q o → IsPairing μ → f q μ ≤ g q μ) : Ex opp f ≤ Ex opp g := by
  unfold Ex
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q hq => mean_mono' _ fun σ => ?_) total_pos.le
  obtain ⟨o, H⟩ := mem_rooted.1 hq
  exact h q o _ H (cj_pairing hopp σ)

theorem Ex_mul (c : ℝ) (f : (V → Option V) → (V → V) → ℝ) :
    Ex opp (fun q μ => c * f q μ) = c * Ex opp f := by
  unfold Ex mean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem Ex_add (f g : (V → Option V) → (V → V) → ℝ) :
    Ex opp (fun q μ => f q μ + g q μ) = Ex opp f + Ex opp g := by
  unfold Ex mean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem Ex_sum {J : Type} (s : Finset J) (f : J → (V → Option V) → (V → V) → ℝ) :
    Ex opp (fun q μ => ∑ j ∈ s, f j q μ) = ∑ j ∈ s, Ex opp (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [Ex, mean]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Ex_add, ih]

omit [Nonempty V] in
theorem mean_const' {A : Type} [Fintype A] (P : Law A) (c : ℝ) : mean P (fun _ => c) = c := by
  unfold mean; rw [← Finset.sum_mul, P.total, one_mul]

/-- The mean of a function of the tree. -/
theorem Ex_tree (f : (V → Option V) → ℝ) :
    Ex opp (fun q _ => f q) = (∑ q ∈ rootedTrees V, f q) / (Fintype.card V : ℝ) ^ (Fintype.card V - 1) := by
  unfold Ex; simp only [mean_const']

theorem Ex_const (c : ℝ) : Ex opp (fun _ _ => c) = c := by
  rw [Ex_tree, Finset.sum_const, nsmul_eq_mul, card_rooted]
  push_cast
  rw [mul_comm, mul_div_assoc, div_self total_pos.ne', mul_one]

theorem Pr_mono (hopp : IsPairing opp) {A B : (V → Option V) → (V → V) → Prop}
    (h : ∀ q o μ, RT q o → IsPairing μ → A q μ → B q μ) : Pr opp A ≤ Pr opp B := by
  refine Ex_mono hopp fun q o μ H hμ => ?_
  by_cases ha : A q μ
  · rw [if_pos ha, if_pos (h q o μ H hμ ha)]
  · rw [if_neg ha]; split_ifs <;> norm_num

theorem Pr_exists (hopp : IsPairing opp) {J : Type} (s : Finset J)
    (A : J → (V → Option V) → (V → V) → Prop) :
    Pr opp (fun q μ => ∃ j ∈ s, A j q μ) ≤ ∑ j ∈ s, Pr opp (A j) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono hopp fun q o μ _ _ => ?_
  split_ifs with h
  · obtain ⟨j, hj, hA⟩ := h
    refine le_trans (by rw [if_pos hA]) (Finset.single_le_sum
      (f := fun j => if A j q μ then (1 : ℝ) else 0) (fun i _ => by split_ifs <;> norm_num) hj)
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem Pr_or (hopp : IsPairing opp) (A B : (V → Option V) → (V → V) → Prop) :
    Pr opp (fun q μ => A q μ ∨ B q μ) ≤ Pr opp A + Pr opp B := by
  unfold Pr
  rw [← Ex_add]
  refine Ex_mono hopp fun q o μ _ _ => ?_
  by_cases a : A q μ <;> by_cases b : B q μ <;> simp [a, b]

/-- **Markov's inequality.** -/
theorem markov (hopp : IsPairing opp) {f : (V → Option V) → (V → V) → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ q o μ, RT q o → IsPairing μ → 0 ≤ f q μ) :
    Pr opp (fun q μ => t ≤ f q μ) ≤ Ex opp f / t := by
  rw [le_div_iff₀ ht, mul_comm]
  unfold Pr
  rw [← Ex_mul]
  refine Ex_mono hopp fun q o μ H hμ => ?_
  split_ifs with h
  · linarith
  · rw [mul_zero]; exact hf q o μ H hμ

/-- Markov's inequality on a good set of trees. -/
theorem markov_on (hopp : IsPairing opp) {f : (V → Option V) → (V → V) → ℝ} {G : (V → Option V) → Prop}
    {t : ℝ} (ht : 0 < t) (hf : ∀ q o μ, RT q o → IsPairing μ → 0 ≤ f q μ) :
    Pr opp (fun q μ => G q ∧ t ≤ f q μ) ≤ Ex opp (fun q μ => if G q then f q μ else 0) / t := by
  refine le_trans (Pr_mono hopp fun q o μ H hμ h => ?_) (markov hopp ht fun q o μ H hμ => ?_)
  · rw [if_pos h.1]; exact h.2
  · split_ifs
    · exact hf q o μ H hμ
    · exact le_rfl

/-- Averaging first over the pairing. -/
theorem Ex_le_tree {f : (V → Option V) → (V → V) → ℝ} {g : (V → Option V) → ℝ}
    (h : ∀ q o, RT q o → mean (unif (Equiv.Perm V)) (fun σ => f q (cj opp σ)) ≤ g q) :
    Ex opp f ≤ (∑ q ∈ rootedTrees V, g q) / (Fintype.card V : ℝ) ^ (Fintype.card V - 1) := by
  unfold Ex
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q hq => ?_) total_pos.le
  obtain ⟨o, H⟩ := mem_rooted.1 hq
  exact h q o H

omit [Nonempty V] in
/-- The mean of a count is a sum of probabilities. -/
theorem mean_card {X : Type} (s : Finset X) (A : X → (V → V) → Prop) :
    mean (unif (Equiv.Perm V)) (fun σ => (#(s.filter fun x => A x (cj opp σ)) : ℝ)) =
      ∑ x ∈ s, mprob opp (A x) := by
  unfold mprob prob mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole]

omit [Nonempty V] in
/-- Partners in prescribed sets. -/
theorem match_sets (hopp : IsPairing opp) (T : Finset V) (D : V → Finset V) {d : ℕ} (hd : ∀ x ∈ T, #(D x) ≤ d)
    {n : ℕ} (hT : #T ≤ n) (hn : 2 * n < Fintype.card V) :
    mprob opp (fun μ => ∀ x ∈ T, μ x ∈ D x ∧ μ x ∉ T) ≤ ((d : ℝ) * ((Fintype.card V : ℝ) - 2 * n)⁻¹) ^ #T := by
  let F : V → Finset V := fun x => if x ∈ T then D x \ T else {x}
  have h1 : mprob opp (fun μ => ∀ x ∈ T, μ x ∈ D x ∧ μ x ∉ T) ≤
      ∑ w ∈ Fintype.piFinset F, mprob opp (fun μ => ∀ x ∈ T, μ x = w x) := by
    unfold mprob prob mean
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((unif _).pos σ)
    dsimp only
    split_ifs with h
    · let w : V → V := fun x => if x ∈ T then cj opp σ x else x
      have hw : w ∈ Fintype.piFinset F := by
        rw [Fintype.mem_piFinset]
        intro x
        by_cases hx : x ∈ T
        · simp only [w, F, if_pos hx]; exact mem_sdiff.2 (h x hx)
        · simp only [w, F, if_neg hx]; exact Finset.mem_singleton_self x
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> norm_num) hw)
      rw [if_pos fun x hx => by simp only [w, if_pos hx]]
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  refine h1.trans ?_
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 * n := by
    have : ((2 * n : ℕ) : ℝ) < Fintype.card V := by exact_mod_cast hn
    push_cast at this; linarith
  refine (Finset.sum_le_card_nsmul _ _ (((Fintype.card V : ℝ) - 2 * n)⁻¹ ^ #T) fun w hw => ?_).trans ?_
  · refine match_prob hopp n hn T w hT fun u hu u' hu' e => ?_
    have := Fintype.mem_piFinset.1 hw u
    simp only [F, if_pos hu] at this
    exact (mem_sdiff.1 this).2 (e ▸ hu')
  · rw [nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ x, (#(F x) : ℝ) ≤ ∏ x : V, if x ∈ T then (d : ℝ) else 1 := by
          gcongr with x _
          by_cases hx : x ∈ T
          · simp only [F, if_pos hx]
            exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (hd x hx)
          · simp only [F, if_neg hx]; simp
      _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end CubeTiling
