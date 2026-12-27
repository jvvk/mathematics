import LeanProofs.CubeTiling.State
import LeanProofs.CubeTiling.Batch1

/-!
# Assigning a list of variables
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {N : ℕ} [NeZero N] {ι W Δ : Type} [Fintype ι] [Fintype W] [Fintype Δ]

/-- The index of a coefficient. -/
def idx (a : ℤ) (h : |a| ≤ 6) : Fin 13 := ⟨(a + 6).toNat, by have := abs_le.1 h; omega⟩

theorem slope_idx {a : ℤ} (h : |a| ≤ 6) : slope (idx a h) = a := by
  have := abs_le.1 h; simp only [slope, idx]; omega

/-- The number of values that put the new cells into `Q`. -/
theorem spread_count {c : W → ι → ℤ} (hc : ∀ w i, |c w i| ≤ 6) {A : Finset ι} {t : ι → ZMod N}
    (hS : St c A t) {i : ι} {Q : Finset (ZMod N)} {α ω : ℝ} {L : ℕ} (hQ : Spread Q α ω L)
    (hL : #(grp c A i) ≤ L) :
    α ^ #(grp c A i) * N - ω * N ≤ #(univ.filter fun z : ZMod N =>
      ∀ w ∈ grp c A i, (c w i : ZMod N) * z + val t (c w) ∈ Q) := by
  let f : W → Fin 13 × ZMod N := fun w => (idx (c w i) (hc w i), val t (c w))
  have hin : ∀ w ∈ grp c A i, In (insert i A) (c w) ∧ ¬ In A (c w) := fun w hw =>
    ⟨mem_placed.1 (mem_sdiff.1 hw).1, fun h => (mem_sdiff.1 hw).2 (mem_placed.2 h)⟩
  have hinj : Set.InjOn f (grp c A i) := by
    intro w hw w' hw' h
    by_contra hne
    have h1 : c w i = c w' i := by
      rw [← slope_idx (hc w i), ← slope_idx (hc w' i)]; exact congrArg slope (Prod.ext_iff.1 h).1
    exact hS.inj w w' hne (insert_in ((hin w hw).1.sub (hin w' hw').1) (by simp [h1]))
      (Prod.ext_iff.1 h).2
  have h1 := hQ ((grp c A i).image f) (by rwa [Finset.card_image_of_injOn hinj]) (by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
    simp only [f, slope_idx]
    exact fun h0 => (hin w hw).2 (insert_in (hin w hw).1 h0))
  rw [Finset.card_image_of_injOn hinj] at h1
  have h2 : (univ.filter fun z => ∀ a ∈ (grp c A i).image f, ev a z ∈ Q) =
      univ.filter fun z : ZMod N => ∀ w ∈ grp c A i, (c w i : ZMod N) * z + val t (c w) ∈ Q := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ev, f, slope_idx]
  rw [h2] at h1
  linarith [(abs_le.1 h1).1]

/-- **A greedy run.** -/
theorem greedy_run {c : W → ι → ℤ} (hc : ∀ w i, |c w i| ≤ 6) {d : Δ → ι → ℤ}
    (hd : ∀ δ i, |d δ i| ≤ 24) {A0 : Finset ι} {t0 : ι → ZMod N} (hS : St c A0 t0)
    {Q : Finset (ZMod N)} {α ω a u0 : ℝ} {L : ℕ} (hQ : Spread Q α ω L) (ha : 0 < a)
    (hu0 : (#((placed c A0).filter fun w => val t0 (c w) ∈ Q) : ℝ) ≤ u0) (l : List ι)
    (hl : l.Nodup) (hl0 : ∀ i ∈ l, i ∉ A0)
    (hroom : ∀ l1 i l2, l = l1 ++ i :: l2 → #(grp c (A0 ∪ l1.toFinset) i) ≤ L ∧
      12 * (#(prs c (A0 ∪ l1.toFinset) i) : ℝ) + 6 * #(grp c (A0 ∪ l1.toFinset) i) *
        (u0 + (#(placed c (A0 ∪ l1.toFinset)) - #(placed c A0))) + a ≤
        α ^ #(grp c (A0 ∪ l1.toFinset) i) * N - ω * N) :
    ∃ t, St c (A0 ∪ l.toFinset) t ∧ (∀ i ∈ A0, t i = t0 i) ∧
      (∀ w ∈ placed c (A0 ∪ l.toFinset), w ∉ placed c A0 → val t (c w) ∈ Q) ∧
      a * #(coll d (A0 ∪ l.toFinset) t) + 24 * (#(dec d A0) : ℝ) ≤
        a * #(coll d A0 t0) + 24 * #(dec d (A0 ∪ l.toFinset)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨t0, by simpa using hS, fun _ _ => rfl, fun w hw hw' => absurd (by simpa using hw) hw', ?_⟩
    simp
  | append_singleton l i ih =>
    have hnd := List.nodup_append.1 hl
    obtain ⟨t, hSt, h0, hloc, hcol⟩ := ih hnd.1 (fun j hj => hl0 j (by simp [hj]))
      (fun l1 j l2 h => hroom l1 j (l2 ++ [i]) (by rw [h]; simp))
    obtain ⟨hr1, hr2⟩ := hroom l i [] rfl
    have hil : i ∉ A0 ∪ l.toFinset := by
      simp only [mem_union, List.mem_toFinset, not_or]
      refine ⟨hl0 i (by simp), fun h => hnd.2.2 i h i (by simp) rfl⟩
    have hU : (#((placed c (A0 ∪ l.toFinset)).filter fun w => val t (c w) ∈ Q) : ℝ) ≤
        u0 + (#(placed c (A0 ∪ l.toFinset)) - #(placed c A0)) := by
      have h1 : (placed c (A0 ∪ l.toFinset)).filter (fun w => val t (c w) ∈ Q) ⊆
          ((placed c A0).filter fun w => val t0 (c w) ∈ Q) ∪
            (placed c (A0 ∪ l.toFinset) \ placed c A0) := by
        intro w hw
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        by_cases h3 : w ∈ placed c A0
        · refine mem_union_left _ (mem_filter.2 ⟨h3, ?_⟩)
          rwa [val_congr fun j hj => h0 j (by_contra fun h => hj (mem_placed.1 h3 j h))] at h2
        · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h3⟩)
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have h3 := Finset.card_sdiff_add_card_eq_card (placed_mono c (subset_union_left :
        A0 ⊆ A0 ∪ l.toFinset))
      have h2' : (#((placed c (A0 ∪ l.toFinset)).filter fun w => val t (c w) ∈ Q) : ℝ) ≤
        #((placed c A0).filter fun w => val t0 (c w) ∈ Q) +
          #(placed c (A0 ∪ l.toFinset) \ placed c A0) := by exact_mod_cast h2
      have h3' : (#(placed c (A0 ∪ l.toFinset) \ placed c A0) : ℝ) + #(placed c A0) =
        #(placed c (A0 ∪ l.toFinset)) := by exact_mod_cast h3
      linarith
    obtain ⟨z, g1, g2, g3⟩ := greedy_step hc hd hSt hil Q ha (spread_count hc hSt hQ hr1) (by
      refine le_trans ?_ hr2
      gcongr)
    have hset : A0 ∪ (l ++ [i]).toFinset = insert i (A0 ∪ l.toFinset) := by
      ext j; simp only [List.toFinset_append, mem_union, mem_insert, List.mem_toFinset]
      simp; tauto
    rw [hset]
    refine ⟨_, g1, fun j hj => ?_, fun w hw hw' => ?_, by linarith⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hil (mem_union_left _ hj)), h0 j hj]
    · by_cases h : w ∈ placed c (A0 ∪ l.toFinset)
      · rw [val_update_of_eq z (mem_placed.1 h i hil)]; exact hloc w h hw'
      · exact g2 w (mem_sdiff.2 ⟨hw, h⟩)

end CubeTiling
