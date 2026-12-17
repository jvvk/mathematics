import Orbit84
import Sum84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem span_dual {a b p : G n → ℚ} {F : G n → G n → ℚ}
    (hr : ∀ g, Span2 a b (F g)) (hs : ∀ g h, F g h = F h g) :
    Span2 a b (fun g => dot (F g) p) := by
  unfold Span2 at hr
  choose x y h using hr
  refine ⟨∑ i, x i * p i, ∑ i, y i * p i, ?_⟩
  intro g
  unfold dot
  have : ∀ i, F g i * p i = (x i * p i) * a g + (y i * p i) * b g := by
    intro i
    rw [hs g i, h i g]
    ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem span_scale {a b f : G n → ℚ} (hf : Span2 a b f) (c : ℚ) :
    Span2 a b (fun i => c * f i) := by
  obtain ⟨x, y, h⟩ := hf
  exact ⟨c * x, c * y, fun i => by dsimp only; rw [h i]; ring⟩

theorem span_sub {a b f h : G n → ℚ} (hf : Span2 a b f) (hh : Span2 a b h) :
    Span2 a b (fun i => f i - h i) := by
  obtain ⟨x, y, h1⟩ := hf
  obtain ⟨z, w, h2⟩ := hh
  exact ⟨x - z, y - w, fun i => by dsimp only; rw [h1 i, h2 i]; ring⟩

theorem span_det {a b f h p : G n → ℚ} (ha : dot a p ≠ 0) (hf : Span2 a b f) (hh : Span2 a b h)
    (hfp : dot f p = 0) (hhp : dot h p = 0) (i j : G n) : f i * h j = f j * h i := by
  obtain ⟨x, y, h1⟩ := hf
  obtain ⟨z, w, h2⟩ := hh
  have e1 : dot f p = x * dot a p + y * dot b p := by
    unfold dot
    simp_rw [h1, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e2 : dot h p = z * dot a p + w * dot b p := by
    unfold dot
    simp_rw [h2, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1] at hfp
  rw [e2] at hhp
  have k : dot a p * (x * w - z * y) = 0 := by
    linear_combination w * hfp - y * hhp
  have key : x * w - z * y = 0 := by
    rcases mul_eq_zero.mp k with h0 | h0
    · exact absurd h0 ha
    · exact h0
  rw [h1 i, h1 j, h2 i, h2 j]
  linear_combination (a i * b j - a j * b i) * key

end Long
