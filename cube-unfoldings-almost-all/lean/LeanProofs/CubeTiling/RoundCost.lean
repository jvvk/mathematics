import LeanProofs.CubeTiling.Dumas.AverageRounding

/-!
# Rounding a fractional matching with a cost (replaces Lemma 4.4 and Corollary 4.5)

`round_cost`: a fractional matching with small pair weights can be rounded to a matching of almost the
same size which also keeps a given monotone cost small, provided that at every matching the expected
increase of the cost, for the given weights, is at most `R`. In the paper the matching is random and
the probability that given edges are all chosen is bounded. Here the cost is one more term in the
potential function, and no random matching is needed.
-/

noncomputable section
namespace CubeTiling
open Finset Real RandomTree.Rounding
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {s : E → Finset V} {w : E → ℝ} {N k B T : ℝ}

theorem factor_linear {k B T : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    factor 1 k B T ≤ (1 + B) * factor 1 k 1 T := by
  have hL : 0 ≤ exp (k * T) := (exp_pos _).le
  generalize hl : exp (k * T) = L at hL
  have h1 : allowance 1 k L B ≤ (1 + B) * allowance 1 k L 1 := by
    have : (1 + B) * allowance 1 k L 1 = allowance 1 k L B +
        (B * (1 + goalErr k L) + vertexErr k L (L * 1)) := by
      unfold allowance vertexErr goalErr; ring
    rw [this]
    exact le_add_of_nonneg_right (by unfold goalErr vertexErr; positivity)
  unfold factor
  rw [hl, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le

theorem saturated_cost (h : Bounds s w N k 1 (B / N)) (hn : (Fintype.card V : ℝ) ≤ N)
    (hh : ∀ v, load s w v = 1) (hb : 0 ≤ B) (hT : 0 ≤ T) {c : E → ℝ}
    (hc : ∀ e, c e ∈ Set.Icc (0 : ℝ) 1) (Z : Finset E → ℝ) (Z0 : Z ∅ = 0) (Zn : ∀ M, 0 ≤ Z M)
    (Zm : ∀ M e, Z M ≤ Z (insert e M)) {R : ℝ} (hR : 0 ≤ R)
    (hZ : ∀ M, Matching s M → ∑ e, (if Active s M e then w e else 0) * (Z (insert e M) - Z M) ≤ R) :
    ∃ M : Finset E, Matching s M ∧
      ((∑ e ∈ M, c e) - target T 0 * (∑ e, w e * c e)) ^ 2 ≤
        N * ((1 + B) * (factor 1 k 1 T + exp ((exp (k * T) + 1) * T) * exp (k * T))) ∧
      Z M ≤ (R + 1) * (factor 1 k 1 T + exp ((exp (k * T) + 1) * T) * exp (k * T)) := by
  let S := univ.filter (Matching s)
  let C : Unit → E → ℝ := fun _ => c
  let L := exp (k * T)
  have hL : 0 < L := exp_pos _
  let a := N * (1 + B) / (R + 1)
  have hpos := lt_of_lt_of_le zero_lt_one h.scale
  have ha : 0 < a := by positivity
  let F : Value E := fun M t => potential s w N T C M t + a * Z M
  have hs (Q : Finset E) : Q ∈ S ↔ Matching s Q := by simp [S]
  have hempty : ∅ ∈ S := (hs _).mpr (by simp [Matching])
  have hal : 0 < allowance 1 k L B := allowance_pos zero_le_one h.rank_nn hL.le hb
  have hcost : 0 < N * (allowance 1 k L B + (1 + B) * L) := by positivity
  have hdrift : ∀ Q ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Drift (weight s w Q t) Q t F (L * F Q t + N * (allowance 1 k L B + (1 + B) * L)) := by
    intro Q hq t ht
    have h1 := potential_drift (C := C) (T := T) (h.at_time hb ht Q) hn ht.2 (fun _ e => hc e)
    have h2 : Drift (weight s w Q t) Q t (fun M _ => a * Z M) (N * ((1 + B) * L)) := by
      refine ⟨0, hasDerivAt_const _ _, ?_⟩
      rw [zero_add]
      have h3 : jump (weight s w Q t) Q t (fun M _ => a * Z M) ≤
          a * (L * ∑ e, (if Active s Q e then w e else 0) * (Z (insert e Q) - Z Q)) := by
        unfold jump
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have h4 : weight s w Q t e ≤ L * (if Active s Q e then w e else 0) := by
          by_cases hA : Active s Q e
          · rw [if_pos hA]; exact weight_le (h.rank e) h.rank_nn (h.nn e) ht Q
          · simp [weight, hA]
        have h5 : 0 ≤ a * (Z (insert e Q) - Z Q) := mul_nonneg ha.le (sub_nonneg.2 (Zm Q e))
        calc _ = weight s w Q t e * (a * (Z (insert e Q) - Z Q)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5
          _ = _ := by ring
      refine h3.trans ?_
      have h6 := hZ Q ((hs _).1 hq)
      calc _ ≤ a * (L * R) := by gcongr
        _ ≤ a * (L * (R + 1)) := by gcongr; linarith
        _ = N * ((1 + B) * L) := by simp only [a]; field_simp
    refine (h1.add h2).mono ?_
    have h7 : 0 ≤ L * (a * Z Q) := by have := Zn Q; positivity
    simp only [Fintype.card_unit, Nat.cast_one, F]
    linarith
  have hstep (Q : Finset E) (hr : Q ∈ S) (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) T) (e : E) :
      weight s w Q u e = 0 ∨ 0 < weight s w Q u e ∧ insert e Q ∈ S := by
    by_cases he : weight s w Q u e = 0
    · exact Or.inl he
    exact Or.inr ⟨lt_of_le_of_ne (weight_nonneg s h.nn Q u e) (Ne.symm he),
      (hs _).mpr (active_insert ((hs _).mp hr) (active_of_ne he))⟩
  obtain ⟨Q, hq, hu⟩ := minimum_principle S hempty (weight s w) hT hL hcost (F := F)
    (by simp only [F]; rw [potential_start hh N T C, Z0, mul_zero, add_zero])
    (fun U _ u _ => add_nonneg (potential_nn s w hpos.le T C U u) (mul_nonneg ha.le (Zn U)))
    hstep hdrift
  let Q1 := factor 1 k 1 T + exp ((L + 1) * T) * L
  have hf := factor_linear (k := k) (B := B) (T := T) h.rank_nn hb hT
  have e1 : exp ((L + 1) * T) * (N * (allowance 1 k L B + (1 + B) * L)) ≤ N * ((1 + B) * Q1) := by
    have : exp ((L + 1) * T) * (N * (allowance 1 k L B + (1 + B) * L)) =
      N * (factor 1 k B T + (1 + B) * (exp ((L + 1) * T) * L)) := by unfold factor; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    simp only [Q1]; linarith
  replace hu := hu.trans e1
  have hp := potential_nn s w hpos.le T C Q T
  have hz : 0 ≤ a * Z Q := mul_nonneg ha.le (Zn Q)
  refine ⟨Q, (hs _).1 hq, ?_, ?_⟩
  · refine (potential_end hpos.le s w C T Q ()).trans ?_
    simp only [F] at hu
    exact le_trans (by linarith) hu
  · have h8 : a * Z Q ≤ N * ((1 + B) * Q1) := by
      simp only [F] at hu; linarith
    have h9 : a * Z Q = N * (1 + B) * (Z Q / (R + 1)) := by simp only [a]; field_simp
    rw [h9, ← mul_assoc] at h8
    have h10 := le_of_mul_le_mul_left h8 (by positivity)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h10

theorem packing_cost (h : Packing s w N k B) (hT : 0 ≤ T)
    (Z : Finset E → ℝ) (Z0 : Z ∅ = 0) (Zn : ∀ M, 0 ≤ Z M)
    (Zm : ∀ M e, Z M ≤ Z (insert e M)) {R : ℝ} (hR : 0 ≤ R)
    (hZ : ∀ M, Matching s M → ∑ e, (if Active s M e then w e else 0) * (Z (insert e M) - Z M) ≤ R) :
    ∃ M : Finset E, Matching s M ∧
      ((#M : ℝ) - target T 0 * (∑ e, w e)) ^ 2 ≤
        N * ((1 + B) * (factor 1 k 1 T + exp ((exp (k * T) + 1) * T) * exp (k * T))) ∧
      Z M ≤ (R + 1) * (factor 1 k 1 T + exp ((exp (k * T) + 1) * T) * exp (k * T)) := by
  have r1 : ∀ (M : Finset (E ⊕ V)) e, realEdges (insert (Sum.inl e) M) = insert e (realEdges M) := by
    intro M e; ext f; simp [realEdges]
  have r2 : ∀ (M : Finset (E ⊕ V)) v, realEdges (insert (Sum.inr v) M) = realEdges M := by
    intro M v; ext f; simp [realEdges]
  obtain ⟨M, hm, h1, h2⟩ := saturated_cost h.saturate h.size (augmented_load s w) h.pair_nn hT
    (c := Sum.elim (fun _ => 1) (fun _ => 0))
    (by rintro (e | v) <;> simp) (fun M => Z (realEdges M)) (by simpa [realEdges] using Z0)
    (fun M => Zn _) (by
      rintro M (e | v)
      · rw [r1]; exact Zm _ _
      · rw [r2]) hR (by
      intro M hM
      refine le_trans ?_ (hZ (realEdges M) (real_matching hM))
      rw [Fintype.sum_sum_type]
      simp only [r2, sub_self, mul_zero, Finset.sum_const_zero, add_zero, r1]
      refine Finset.sum_le_sum fun e _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Zm _ _))
      by_cases hA : Active (augmented s) M (Sum.inl e)
      · have : Active s (realEdges M) e := fun f hf => hA (Sum.inl f) (by simpa [realEdges] using hf)
        rw [if_pos hA, if_pos this]; exact le_rfl
      · rw [if_neg hA]; split_ifs
        · exact h.nn e
        · exact le_rfl)
  refine ⟨realEdges M, real_matching hm, ?_, h2⟩
  rw [real_score M (fun _ => (1 : ℝ)), Fintype.sum_sum_type] at h1
  simpa [padded] using h1

/-- **Rounding with a cost.** -/
theorem round_cost {k ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N0 : ℝ, ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
      [DecidableEq E] (s : E → Finset V) (w : E → ℝ) (N : ℝ), N0 ≤ N → Packing s w N k (lam * N) →
      ∀ (Z : Finset E → ℝ), Z ∅ = 0 → (∀ M, 0 ≤ Z M) → (∀ M e, Z M ≤ Z (insert e M)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ M, Matching s M → ∑ e, (if Active s M e then w e else 0) * (Z (insert e M) - Z M) ≤ R) →
      ∃ M : Finset E, Matching s M ∧ (∑ e, w e) - ε * N ≤ #M ∧ Z M ≤ C * (R + 1) := by
  let T := 2 / ε
  have hT : 0 < T := by positivity
  let G := factor 1 k 1 T
  have hG : 0 < G := by
    simp only [G, factor]
    exact mul_pos (exp_pos _) (allowance_pos zero_le_one (by linarith) (exp_pos _).le zero_le_one)
  let X := exp ((exp (k * T) + 1) * T) * exp (k * T)
  have hX : 0 < X := by positivity
  let lam := 1 / (2 * T ^ 2 * (G + X))
  have hlam : 0 < lam := by positivity
  refine ⟨lam, hlam, G + X, by positivity, max 1 (2 * T ^ 2 * (G + X)), ?_⟩
  intro V E _ _ _ _ s w N hN hp Z Z0 Zn Zm R hR hZ
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 * T ^ 2 * (G + X) ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by linarith
  obtain ⟨M, hm, h1, h2⟩ := packing_cost hp hT.le Z Z0 Zn Zm hR hZ
  have hthr : T ^ 2 * ((1 + lam * N) * (G + X)) ≤ N := by
    calc _ = T ^ 2 * (G + X) + N / 2 := by simp only [lam]; field_simp
      _ ≤ N := by linarith
  have htot := hp.total (c := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [mul_one] at htot
  have h3 := error_bound hN0 hT htot hthr h1
  refine ⟨M, hm, ?_, h2.trans (le_of_eq (by ring))⟩
  have h4 : |(#M : ℝ) - ∑ e, w e| ≤ ε * N := by
    have : |(#M : ℝ) - ∑ e, w e| * T ≤ (ε * N) * T := by
      refine h3.trans (le_of_eq ?_); simp only [T]; field_simp
    exact le_of_mul_le_mul_right this hT
  linarith [(abs_le.1 h4).1]

end CubeTiling
