import LeanProofs.CubeTiling.TypicalOf

/-!
# The probabilities of the bad events
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V] {opp : V → V}

theorem Pr_cond (hopp : IsPairing opp) {f : (V → Option V) → (V → V) → ℝ} {G : (V → Option V) → Prop}
    {t c : ℝ} (ht : 0 < t) (hf : ∀ q μ, 0 ≤ f q μ) (hc : 0 ≤ c)
    (h : ∀ q o, RT q o → G q → mean (unif (Equiv.Perm V)) (fun σ => f q (cj opp σ)) ≤ c) :
    Pr opp (fun q μ => G q ∧ t < f q μ) ≤ c / t := by
  refine le_trans (Pr_mono hopp (B := fun q μ => G q ∧ t ≤ f q μ) fun q o μ _ _ h => ⟨h.1, h.2.le⟩) ?_
  refine (markov_on hopp ht fun q o μ _ _ => hf q μ).trans (div_le_div_of_nonneg_right ?_ ht.le)
  rw [← Ex_const (opp := opp) c, Ex_tree]
  refine Ex_le_tree fun q o H => ?_
  by_cases hG : G q
  · simp only [if_pos hG]; exact h q o H hG
  · simp only [if_neg hG, mean_const']; exact hc

theorem Pr_mprob (hopp : IsPairing opp) {A : (V → Option V) → (V → V) → Prop} {G : (V → Option V) → Prop}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ q o, RT q o → G q → mprob opp (A q) ≤ c) :
    Pr opp (fun q μ => G q ∧ A q μ) ≤ c := by
  rw [← Ex_const (opp := opp) c, Ex_tree]
  refine Ex_le_tree fun q o H => ?_
  by_cases hG : G q
  · refine le_trans (le_of_eq ?_) (h q o H hG)
    unfold mprob prob mean
    simp only [hG, true_and]
  · simp only [hG, false_and, if_false, mean_const']; exact hc

/-- An event of the tree. -/
theorem Pr_tree (hopp : IsPairing opp) {f : (V → Option V) → ℝ} {t c : ℝ} (ht : 0 < t) (hf : ∀ q, 0 ≤ f q)
    (h : ∑ q ∈ rootedTrees V, f q ≤ (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * c) :
    Pr opp (fun q _ => t < f q) ≤ c / t := by
  refine le_trans (Pr_mono hopp (B := fun q _ => t ≤ f q) fun q o μ _ _ h => h.le) ?_
  refine (markov hopp ht fun q o μ _ _ => hf q).trans (div_le_div_of_nonneg_right ?_ ht.le)
  rw [Ex_tree, div_le_iff₀ total_pos, mul_comm]; exact h

theorem pr_height (hopp : IsPairing opp) (h : ℕ) :
    Pr opp (fun q _ => ¬ ∀ v, dep q v ≤ h) ≤ Fintype.card V * exp (-(h : ℝ) ^ 2 / (2 * Fintype.card V)) := by
  have h0 := markov hopp (f := fun q _ => (#(univ.filter fun w => h < #(univ.filter fun z => Le q z w)) : ℝ))
    (t := 1) one_pos fun _ _ _ _ _ => Nat.cast_nonneg _
  refine le_trans (Pr_mono hopp fun q o μ _ _ h' => ?_) (h0.trans ?_)
  · push Not at h'
    obtain ⟨v, hv⟩ := h'
    have : 1 ≤ #(univ.filter fun w => h < #(univ.filter fun z => Le q z w)) :=
      Finset.card_pos.2 ⟨v, by simpa [dep] using hv⟩
    exact_mod_cast this
  · rw [div_one, Ex_tree, div_le_iff₀ total_pos, mul_comm]
    exact (height_moment h).trans (mul_le_mul_of_nonneg_left (desc_exp _ _ Fintype.card_pos) total_pos.le)

theorem pr_big (hopp : IsPairing opp) {L : ℕ} (hL : 1 ≤ L) (hLN : L ≤ Fintype.card V) {t : ℝ} (ht : 0 < t) :
    Pr opp (fun q _ => t < big q L) ≤ 20 * Fintype.card V / √L / t :=
  Pr_tree hopp ht (fun q => Nat.cast_nonneg _) (by unfold big; exact large_moment hL hLN)

theorem pr_sib (hopp : IsPairing opp) {C : ℕ} (hC : 0 < C) :
    Pr opp (fun q _ => ¬ sib q ≤ C * Fintype.card V) ≤ 2 / C := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have := Pr_tree hopp (f := fun q => (sib q : ℝ)) (t := C * Fintype.card V) (by positivity)
    (fun q => Nat.cast_nonneg _) (by unfold sib; exact children_moment)
  refine le_trans (Pr_mono hopp fun q o μ _ _ h => ?_) (this.trans (le_of_eq (by field_simp)))
  push Not at h
  exact_mod_cast h

theorem pr_copies (hopp : IsPairing opp) (hN : 4 ≤ Fintype.card V) {h C : ℕ} (hh : 0 < h) (hC : 0 < C) :
    Pr opp (fun q μ => (∀ v, dep q v ≤ h) ∧ ¬ nPart (above q) μ ≤ C * h) ≤ 2 / C := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have := Pr_cond hopp (f := fun q μ => (nPart (above q) μ : ℝ)) (G := fun q => ∀ v, dep q v ≤ h)
    (t := C * h) (c := 2 * h) (by positivity) (fun _ _ => Nat.cast_nonneg _) (by positivity)
    fun q o H hG => copies_mean hopp hN hG
  refine le_trans (Pr_mono hopp fun q o μ _ _ h' => ⟨h'.1, ?_⟩) (this.trans (le_of_eq (by field_simp)))
  have := h'.2
  push Not at this
  exact_mod_cast this

theorem skel_small {q : V → Option V} {K : ℕ} : ∀ v, v ∉ skel q K → #(desc q v) ≤ K := by
  intro v hv
  by_contra hcon
  exact hv (mem_filter.2 ⟨mem_univ _, by omega⟩)

theorem pr_cross (hopp : IsPairing opp) (hN : 8 ≤ Fintype.card V) {K h C : ℕ} (hh : 0 < h) (hC : 0 < C) :
    Pr opp (fun q μ => (∀ v, dep q v ≤ h) ∧ ¬ #(cross q μ (skel q K)) ≤ C * h) ≤ 4 * K ^ 2 / C := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have := Pr_cond hopp (f := fun q μ => (#(cross q μ (skel q K)) : ℝ)) (G := fun q => ∀ v, dep q v ≤ h)
    (t := C * h) (c := 4 * (K * K * h : ℕ)) (by positivity) (fun _ _ => Nat.cast_nonneg _) (by positivity)
    fun q o H hG => cross_mean hopp hN H skel_small hG
  refine le_trans (Pr_mono hopp fun q o μ _ _ h' => ⟨h'.1, ?_⟩) (this.trans (le_of_eq ?_))
  · push_cast; field_simp
  · rename_i h'
    have h2 := h'.2
    rw [not_le] at h2
    exact_mod_cast h2

theorem pr_near (hopp : IsPairing opp) (hN : 4 ≤ Fintype.card V) {K : ℕ} {t : ℝ} (ht : 0 < t) :
    Pr opp (fun q μ => ¬ (nPart (near q (skel q K)) μ : ℝ) ≤ t) ≤ 2 * K / t := by
  have := Pr_cond hopp (f := fun q μ => (nPart (near q (skel q K)) μ : ℝ)) (G := fun _ => True)
    (t := t) (c := 2 * K) ht (fun _ _ => Nat.cast_nonneg _) (by positivity)
    fun q o H hG => near_mean hopp hN H skel_small
  exact le_trans (Pr_mono hopp fun q o μ _ _ h' => ⟨trivial, not_le.1 h'⟩) this

theorem pr_three (hopp : IsPairing opp) (hN : 12 ≤ Fintype.card V) (h : ℕ) :
    Pr opp (fun q μ => (∀ v, dep q v ≤ h) ∧ ¬ NoThree q μ) ≤ 8 * (h : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 := by
  have hN' : (12 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  refine Pr_mprob hopp (by positivity) fun q o H hG => (three_prob hopp hN H hG).trans ?_
  have h3 : ((Fintype.card V : ℝ) - 6)⁻¹ ≤ 2 * (Fintype.card V : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h4 : 0 ≤ ((Fintype.card V : ℝ) - 6)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ ((Fintype.card V * (h * (h * h)) : ℕ) : ℝ) * (2 * (Fintype.card V : ℝ)⁻¹) ^ 3 := by gcongr
    _ = _ := by
        push_cast
        have : (Fintype.card V : ℝ) ≠ 0 := by positivity
        field_simp; ring

/-- Large clusters. -/
theorem pr_bad (hopp : IsPairing opp) {K d k : ℕ} (hk : 4 * k < Fintype.card V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : 2 * (d : ℝ) ≤ s ^ 2 * Fintype.card V) {t : ℝ} (ht : 0 < t) :
    Pr opp (fun q μ => (∀ v, #(skel q K) + dep q v ≤ d) ∧ t < bad q (fl q (skel q K) μ) (k + 1)) ≤
      Fintype.card V * exp 1 ^ (k + 1) * (2 * s) ^ k / t := by
  refine le_trans (Pr_mono hopp (B := fun q μ => (∀ v, #(skel q K) + dep q v ≤ d) ∧
    t ≤ (bad q (fl q (skel q K) μ) (k + 1) : ℝ)) fun q o μ _ _ h => ⟨h.1, h.2.le⟩) ?_
  refine (markov_on hopp ht fun q o μ _ _ => Nat.cast_nonneg _).trans (div_le_div_of_nonneg_right ?_ ht.le)
  refine (Ex_le_tree (g := fun q => (#((univ : Finset (Finset V × V)).filter fun z =>
    #z.1 = k + 1 ∧ Conn q z.1 z.2) : ℝ) * (2 * s) ^ k) fun q o H => ?_).trans ?_
  · by_cases hG : ∀ v, #(skel q K) + dep q v ≤ d
    · simp only [if_pos hG]; exact cluster_mean hopp H hG hk hs0 hs1 hs
    · simp only [if_neg hG, mean_const']; positivity
  · rw [← Finset.sum_mul, div_le_iff₀ total_pos]
    have := mul_le_mul_of_nonneg_right (conn_moment (V := V) k) (show (0 : ℝ) ≤ (2 * s) ^ k by positivity)
    linarith

end CubeTiling
