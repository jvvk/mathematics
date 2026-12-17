import Orbit84
open Classical Finset Equiv Equiv.Perm
noncomputable section
namespace Long
variable {n : ℕ}
def corr (A B : Sub n) : ℚ := ∑ g : G n, valS A g * valS B g
def fixPair (g : G n) (p : Sub n × Sub n) := (act g p.1, act g p.2)
def mass (A B : Sub n) : ℚ := ∑ g : G n, if fixPair g (A,B) = (A,B) then (1:ℚ) else 0
def Total (s : Finset (Sub n × Sub n)) : ℚ := ∑ p ∈ s, corr p.1 p.2
def dot (f h : G n → ℚ) := ∑ g, f g * h g
def hook (n : ℕ) : ℕ → G n → ℚ
  | 0 => chi 0
  | k+1 => fun g => chi (k+1) g - hook n k g
def dim (n k : ℕ) : ℚ := (n-1).choose k
def av (f : G n → ℚ) (g h : G n) := ∑ u : G n, f (g * cg u h)
def ClassFn (f : G n → ℚ) := ∀ u g, f (cg u g) = f g
def Row (A : Sub n) (g h : G n) := ∑ u : G n, valS A (g * cg u h)
def Span2 {ι : Type} (a b f : ι → ℚ) := ∃ x y : ℚ, ∀ i, f i = x * a i + y * b i
theorem gcard (n : ℕ) : (Fintype.card (G n) : ℚ) = fact n := by
  simp [G, fact, Fintype.card_perm]
theorem fact_pos (n : ℕ) : 0 < fact n := by unfold fact; positivity
end Long
