import Sum84
open Finset
namespace Long
noncomputable def detector {n : ℕ} (g : G n) : ℚ := ∑ k ∈ range n, (-1 : ℚ)^k * hook n k g
def tally {n : ℕ} (g : G n) : ℚ := ∑ u : G n, if cg u (finRotate n) = g then (1:ℚ) else 0
def cm {n : ℕ} (g h : G n) := g*h*g⁻¹*h⁻¹
end Long
