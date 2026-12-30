import LeanProofs.SortTime.First
import LeanProofs.SortTime.Atom

/-! Bounds for identical keys and all-zero keys. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical

theorem collision {α β γ : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : β → γ) (p : ℝ) (hp : ∀ y, prob (fun t => f t = y) = p)
    {i j : α} (hij : i ≠ j) :
    prob (fun x : α → β => f (x i) = f (x j)) = p := by
  have hinv : Function.Involutive (resample (β := β) i) := by
    rintro ⟨x, y⟩
    simp [resample]
  let e : ((α → β) × β) ≃ ((α → β) × β) := ⟨_, _, hinv, hinv⟩
  let W := fun t y => if f t = f y then (1 : ℝ) else 0
  have hs := Fintype.sum_equiv e
    (fun z => W (z.1 i) (z.1 j)) (fun z => W z.2 (z.1 j))
    (by rintro ⟨x, y⟩; change _ = W (x i) (Function.update x i y j)
        rw [Function.update_of_ne hij.symm])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  have hc : (Fintype.card β : ℝ) ≠ 0 := by positivity
  have he (x : α → β) : ∑ y, W y (x j) = p * Fintype.card β :=
    (div_eq_iff hc).mp (hp (f (x j)))
  simp_rw [he] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul,← mul_sum] at hs
  have hcard : (Fintype.card (α → β) : ℝ) ≠ 0 := by positivity
  rw [prob, avg, div_eq_iff hcard]
  apply mul_left_cancel₀ hc
  exact hs.trans (by ring)

theorem collision_bound {α β γ : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : β → γ) (p : ℝ) (hp : ∀ y, prob (fun t => f t = y) = p) (hn : 0 ≤ p) :
    prob (fun x : α → β => ¬ Function.Injective (f ∘ x)) ≤
    (Fintype.card α : ℝ) ^ 2 * p := by
  let bad := fun ij : α × α => fun x : α → β => ij.1 ≠ ij.2 ∧ f (x ij.1) = f (x ij.2)
  have h : ∀ ij, prob (bad ij) ≤ p := by
    rintro ⟨i, j⟩
    by_cases he : i = j
    · subst j
      simpa [prob, avg, bad] using hn
    · refine le_trans ?_ (collision f p hp he).le
      exact prob_mono fun x hx => hx.2
  refine le_trans (prob_mono (Q := fun x => ∃ ij, bad ij x) ?_) ((union_bound bad).trans ?_)
  · intro x hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i, j, he, hne⟩ := hx
    exact ⟨(i, j), hne, he⟩
  · refine (sum_le_sum (fun i _ => h i)).trans ?_
    simp [sq]

theorem duplicate_keys {m n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    prob (fun M : Mat m n => ¬ Function.Injective (fun i => M i ∘ f)) ≤
      (m : ℝ) ^ 2 * (1 / 2) ^ k := by
  have h := collision_bound (α := Fin m) (fun x : Fin n → Bool => x ∘ f)
    ((1 / 2) ^ k) (pattern_prob f hf) (by positivity)
  rw [Fintype.card_fin] at h
  exact prob_change_instance h

theorem zero_key {m n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    prob (fun M : Mat m n => ∃ i, M i ∘ f = fun _ => false) ≤
      m * (1 / 2 : ℝ) ^ k := by
  let P := fun x : Fin n → Bool => x ∘ f = fun _ => false
  apply le_trans (union_bound (fun (i : Fin m) (M : Mat m n) => P (M i)))
  have he (i : Fin m) : prob (fun M : Mat m n => P (M i)) = (1 / 2 : ℝ) ^ k :=
    (prob_eval P i).trans (pattern_prob f hf _)
  refine le_trans (sum_le_sum (fun i _ => (he i).le)) ?_
  simp

end
end SortTime
