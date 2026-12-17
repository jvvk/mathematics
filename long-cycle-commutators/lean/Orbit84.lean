import Mathlib
open Classical Finset Equiv Equiv.Perm
noncomputable section
namespace Long
abbrev G (n : ℕ) := Perm (Fin n)
abbrev Sub (n : ℕ) := Finset (Fin n)
variable {n : ℕ}
def act (g : G n) (A : Sub n) := A.map g.toEmbedding
def Stable (A : Sub n) (g : G n) := act g A = A
def cut (A : Sub n) (g : G n) (h : Stable A g) : G n :=
  Equiv.Perm.ofSubtype (g.subtypePerm (p := fun x => x ∈ A) (by
    intro x
    change act g A = A at h
    conv => lhs; rw [← h]
    simp [act]))
def valS (A : Sub n) (g : G n) : ℚ :=
  if h : Stable A g then ((sign (cut A g h) : ℤ) : ℚ) else 0
def sets (n k : ℕ) : Finset (Sub n) := (univ : Sub n).powersetCard k
def chi (k : ℕ) (g : G n) : ℚ := ∑ A ∈ sets n k, valS A g
def cg (u g : G n) := u*g*u⁻¹
def ker (k : ℕ) (g h : G n) : ℚ := ∑ u : G n, chi k (g * cg u h)
def fact (n : ℕ) := (n.factorial : ℚ)
end Long
