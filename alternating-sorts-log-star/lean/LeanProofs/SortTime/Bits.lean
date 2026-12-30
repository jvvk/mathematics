import LeanProofs.SortTime.Detection

/-! Probabilities of prescribed patterns in fair-bit vectors. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {m k : ℕ}

theorem pattern_prob (f : Fin k → Fin m) (hf : Function.Injective f) (v : Fin k → Bool) :
    prob (fun x : Fin m → Bool => x ∘ f = v) = (1 / 2 : ℝ) ^ k := by
  let s := univ.image f
  let u := Function.extend f v (fun _ => false)
  let D := fun i t => if i ∈ s then (if t = u i then (1 : ℝ) else 0) else 1
  have he (x : Fin m → Bool) : (∏ i, D i (x i)) =
      @ite ℝ (x ∘ f = v) (Classical.propDecidable _) 1 0 := by
    unfold D
    rw [Fintype.prod_ite_mem]
    have iff : (∀ j ∈ s, x j = u j) ↔ x ∘ f = v := by
      constructor
      · intro h
        funext i
        exact (h _ (mem_image_of_mem f (mem_univ i))).trans (hf.extend_apply v _ i)
      · intro h j hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact (congrFun h i).trans (hf.extend_apply v _ i).symm
    split
    · next h => exact prod_eq_one fun j hj => ite_eq_left (iff.mpr h j hj)
    · next h =>
        have hn := mt iff.mp h
        push Not at hn
        obtain ⟨j, hj, hne⟩ := hn
        exact prod_eq_zero hj (ite_eq_right hne)
  have hd (i) : (∑ t, D i t) / 2 = if i ∈ s then (1 / 2 : ℝ) else 1 := by
    unfold D
    by_cases hi : i ∈ s <;> simp [hi]
  unfold prob avg
  change (∑ x, @ite ℝ (x ∘ f = v) (Classical.propDecidable _) 1 0) / _ = _
  simp_rw [← he]
  rw [← Fintype.prod_sum D]
  have hc : (Fintype.card (Fin m → Bool) : ℝ) = ∏ _ : Fin m, (2 : ℝ) := by simp
  rw [hc, ← prod_div_distrib]
  simp_rw [hd]
  rw [Fintype.prod_ite_mem, prod_const]
  simp [s, card_image_of_injective _ hf]

theorem pattern_types {δ : Type} (f : Fin k → Fin m) (hf : Function.Injective f)
    (v : δ → Fin k → Bool) (hv : Function.Injective v) :
    Types (fun j x => x ∘ f = v j) ((1 / 2 : ℝ) ^ k) :=
  ⟨fun _ => pattern_prob f hf _, fun _ _ _ h h' => hv (h.symm.trans h')⟩

end
end SortTime
