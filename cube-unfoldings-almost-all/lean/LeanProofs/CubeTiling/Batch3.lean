import LeanProofs.CubeTiling.Batch2

/-!
# One batch: almost all variables get permitted values with disjoint positions (Lemma 10.5)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Rounding
open scoped Classical

namespace Batch

variable {N : ℕ} [NeZero N] {I V : Type} [Fintype I] [Fintype V] {K0 : ℕ} (D : Batch N I V K0)
variable {Q : Finset (ZMod N)} {X : I → Finset (ZMod N)}

/-- The total excess of the loads. `a` is a lower bound for all powers `α ^ k` that occur. -/
theorem excess_le {α ω η a : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hK : 1 ≤ K0)
    (hQ : Spread Q α ω (2 * K0)) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hV : (Fintype.card V : ℝ) ≤ α * N)
    (hnum : ∀ v, α ^ #(D.S v) * N ≤ (1 + η) * D.num Q X (D.own v))
    (ha : 0 < a) (haα : a ≤ α ^ K0) {β : ℝ} (hβ : (#D.eqPairs : ℝ) ≤ β * N ^ 2) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hs : 4 * ω + β ≤ (ζ * a) ^ 2) :
    ∑ s, max (D.ld Q X s - 1) 0 ≤ (η + 2 * ζ) * N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hω : 0 ≤ ω := by
    have h1 := (abs_nonneg _).trans (hQ ∅ (by simp) (by simp))
    exact nonneg_of_mul_nonneg_left h1 hN
  let H : ZMod N → ℝ := fun s =>
    ∑ v, (D.g Q v s / α ^ #(D.S v) - (if s ∈ Q then 1 else 0) / α)
  have hsm : ∑ s, H s ^ 2 ≤ (ζ * N) ^ 2 * N := by
    refine (D.second_moment hα hα1 hK hQ).trans ?_
    have hV2 : (Fintype.card V : ℝ) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hV.trans (by nlinarith)) 2
    have h1 : 4 * ω * (Fintype.card V : ℝ) ^ 2 + #D.eqPairs ≤ (ζ * a) ^ 2 * N ^ 2 := by
      calc _ ≤ 4 * ω * (N : ℝ) ^ 2 + β * N ^ 2 := by gcongr
        _ = (4 * ω + β) * N ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : a ^ 2 ≤ α ^ (2 * K0) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ ha.le haα 2
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (ζ * a) ^ 2 * N ^ 2 * N := by gcongr
      _ = (ζ * N) ^ 2 * N * a ^ 2 := by ring
      _ ≤ _ := by gcongr
  have habs : ∑ s, |H s| ≤ ζ * N * N := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N))) (f := fun s => |H s|)
    simp only [sq_abs, Finset.card_univ, ZMod.card] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ (N : ℝ) * ∑ s, H s ^ 2 := h1
      _ ≤ N * ((ζ * N) ^ 2 * N) := by gcongr
      _ = _ := by ring
  have hpt : ∀ s, max (D.ld Q X s - 1) 0 ≤ η + 2 / N * |H s| := by
    intro s
    refine max_le ?_ (by positivity)
    have h1 : D.ld Q X s ≤ (1 + η) / N * ∑ v, D.g Q v s / α ^ #(D.S v) := by
      refine (D.ld_le s).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have h2 : 0 < α ^ #(D.S v) * N := by positivity
      have h3 := hnum v
      have h4 : (0 : ℝ) < D.num Q X (D.own v) := by
        by_contra h; push Not at h; nlinarith
      calc D.g Q v s / D.num Q X (D.own v) ≤ D.g Q v s * ((1 + η) / (α ^ #(D.S v) * N)) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (D.g_mem Q v s).1
            rw [inv_eq_one_div, div_le_div_iff₀ h4 h2]; linarith
        _ = _ := by field_simp
    have h5 : ∑ v, D.g Q v s / α ^ #(D.S v) ≤ |H s| + N := by
      have h6 : ∑ v, D.g Q v s / α ^ #(D.S v) =
          H s + Fintype.card V * ((if s ∈ Q then 1 else 0) / α) := by
        simp only [H, Finset.sum_sub_distrib]; simp
      have h7 : (Fintype.card V : ℝ) * ((if s ∈ Q then 1 else 0) / α) ≤ N := by
        split_ifs
        · rw [mul_one_div, div_le_iff₀ hα]; linarith
        · simp
      rw [h6]; linarith [le_abs_self (H s)]
    have h8 : D.ld Q X s ≤ (1 + η) / N * (|H s| + N) :=
      h1.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    have h9 : (1 + η) / N * (|H s| + N) = (1 + η) / N * |H s| + (1 + η) := by field_simp
    have h10 : (1 + η) / N * |H s| ≤ 2 / N * |H s| := by gcongr; linarith
    linarith
  calc _ ≤ ∑ s, (η + 2 / N * |H s|) := Finset.sum_le_sum fun s _ => hpt s
    _ = η * N + 2 / N * ∑ s, |H s| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [ZMod.card, mul_comm]
    _ ≤ η * N + 2 / N * (ζ * N * N) := by gcongr
    _ = _ := by field_simp

theorem link_vertex {c : ℝ} (hc : 0 ≤ c) (hw : ∀ e : D.Edge Q X, D.w e ≤ c) (i : I) (s : ZMod N) :
    ∑ e : D.Edge Q X, (if e.1.1 = i ∧ s ∈ D.pos e then D.w e else 0) ≤ K0 * c := by
  have h1 : #(univ.filter fun e : D.Edge Q X => e.1.1 = i ∧ s ∈ D.pos e) ≤ K0 := by
    have : (univ.filter fun e : D.Edge Q X => e.1.1 = i ∧ s ∈ D.pos e) ⊆
        (univ.filter fun v => D.own v = i).biUnion fun v =>
          univ.filter fun e : D.Edge Q X => e.1.1 = i ∧ ev (D.x v) e.1.2 = s := by
      intro e he
      obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
      obtain ⟨v, hv, h3⟩ := D.mem_pos.1 h2
      exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv.trans h1⟩,
        mem_filter.2 ⟨mem_univ _, h1, h3⟩⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 1 ?_).trans
      (by rw [mul_one]; exact D.size i))
    intro v _
    refine Finset.card_le_one.2 fun e he f hf => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    obtain ⟨h3, h4⟩ := (mem_filter.1 hf).2
    exact Subtype.ext (Prod.ext (h1.trans h3.symm) (D.ev_x_inj v (h2.trans h4.symm)))
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_card_nsmul _ _ c fun e _ => hw e).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc

/-- No comparison takes one value more than `t` times, if `t² ≥` the number of equal pairs. -/
theorem cmp_count {t : ℝ} (ht : 0 ≤ t) (h : (#D.eqPairs : ℝ) ≤ t ^ 2) (a : Fin 13 × ZMod N) :
    (#(univ.filter fun q : V × V => D.own q.1 = D.own q.2 ∧ q.1 ≠ q.2 ∧ D.cmp q.1 q.2 = a) : ℝ) ≤ t := by
  let A := univ.filter fun q : V × V => D.own q.1 = D.own q.2 ∧ q.1 ≠ q.2 ∧ D.cmp q.1 q.2 = a
  have h1 : A ×ˢ A ⊆ D.eqPairs := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    obtain ⟨p1, p2, p3⟩ := (mem_filter.1 hp).2
    obtain ⟨q1, q2, q3⟩ := (mem_filter.1 hq).2
    exact mem_filter.2 ⟨mem_univ _, ⟨p1, p2⟩, ⟨q1, q2⟩, p3.trans q3.symm⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_product] at h2
  have h3 : (#A : ℝ) * #A ≤ t ^ 2 := le_trans (by exact_mod_cast h2) h
  exact le_of_sq_le_sq (by rw [pow_two]; exact h3) ht

theorem link_pos {c t : ℝ} (hc : 0 ≤ c) (hw : ∀ e : D.Edge Q X, D.w e ≤ c) (ht : 0 ≤ t)
    (h : (#D.eqPairs : ℝ) ≤ t ^ 2) {s s' : ZMod N} (hs : s ≠ s') :
    ∑ e : D.Edge Q X, (if s ∈ D.pos e ∧ s' ∈ D.pos e then D.w e else 0) ≤ 2 * t * c := by
  let A : Fin 13 × ZMod N → Finset (V × V) := fun a =>
    univ.filter fun q : V × V => D.own q.1 = D.own q.2 ∧ q.1 ≠ q.2 ∧ D.cmp q.1 q.2 = a
  let W := A (7, s' - s) ∪ A (5, s' + s)
  have hW : (#W : ℝ) ≤ 2 * t := by
    have h1 : (#W : ℝ) ≤ #(A (7, s' - s)) + #(A (5, s' + s)) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith [D.cmp_count ht h (7, s' - s), D.cmp_count ht h (5, s' + s)]
  have h1 : #(univ.filter fun e : D.Edge Q X => s ∈ D.pos e ∧ s' ∈ D.pos e) ≤ #W := by
    have : (univ.filter fun e : D.Edge Q X => s ∈ D.pos e ∧ s' ∈ D.pos e) ⊆
        W.biUnion fun q => univ.filter fun e : D.Edge Q X =>
          D.own q.1 = e.1.1 ∧ ev (D.x q.1) e.1.2 = s := by
      intro e he
      obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
      obtain ⟨v, hv, h3⟩ := D.mem_pos.1 h1
      obtain ⟨u, hu, h4⟩ := D.mem_pos.1 h2
      refine mem_biUnion.2 ⟨(v, u), ?_, mem_filter.2 ⟨mem_univ _, hv, h3⟩⟩
      have hvu : v ≠ u := by rintro rfl; exact hs (h3.symm.trans h4)
      have h5 := D.ev_cmp v u e.1.2
      rw [h3, h4] at h5
      have hown := hv.trans hu.symm
      by_cases hc : (D.x u).1 = (D.x v).1
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hown, hvu, ?_⟩)
        simp only [cmp, if_pos hc] at h5 ⊢
        refine Prod.ext rfl ?_
        simp only [ev, s7] at h5 ⊢
        push_cast at h5; linear_combination h5
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, hown, hvu, ?_⟩)
        simp only [cmp, if_neg hc] at h5 ⊢
        refine Prod.ext rfl ?_
        simp only [ev, s5] at h5 ⊢
        push_cast at h5; linear_combination h5
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 1 ?_).trans
      (by rw [mul_one]))
    intro q _
    refine Finset.card_le_one.2 fun e he f hf => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
    obtain ⟨h3, h4⟩ := (mem_filter.1 hf).2
    exact Subtype.ext (Prod.ext (h1.symm.trans h3) (D.ev_x_inj q.1 (h2.trans h4.symm)))
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_card_nsmul _ _ c fun e _ => hw e).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast h1) hW) hc

end Batch
end CubeTiling
