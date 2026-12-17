import PathDefs
import PathScan
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem scan_min (L : ℕ) (w : Rows) (z : ℤ) (k : ℕ) :
    let s := scan L w z k
    s.first ≤ k ∧ s.last ≤ k ∧ ht L w s.first = s.low ∧ ht L w s.last = s.low ∧
    (∀ i ≤ k, s.low ≤ ht L w i) ∧
    (∀ i < s.first, s.low < ht L w i) ∧
    (∀ i, s.last < i → i ≤ k → s.low < ht L w i) := by
  induction k with
  | zero =>
    have h0 : ht L w 0 = 0 := by simp [ht, H]
    dsimp only
    simp only [scan]
    refine ⟨le_refl _, le_refl _, h0, h0, ?_, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      omega
    · intro i hi; omega
    · intro i h1 h2; omega
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    have step : (scan L w z k).height + (w.1 (k % L) - w.2 k) = ht L w (k+1) := by
      rw [scan_height]; simp only [ht, H, sum_range_succ]
    simp only [scan, step, min_def]
    split_ifs <;>
    refine ⟨by omega, by omega, by omega, by omega,
      fun i hi => ?_, fun i hi => ?_, fun i hi hi2 => ?_⟩ <;>
    (by_cases e : i = k+1
     · subst i; omega
     · have a := h5 i (by omega)
       by_cases b : i < (scan L w z k).first
       · have c := h6 i b
         omega
       · first | omega | have d := h7 i (by omega) (by omega); omega)
end KN
