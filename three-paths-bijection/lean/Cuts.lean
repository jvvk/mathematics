import PathDefs
open Rooted
namespace KN
abbrev D (m n : ℕ) := Pairs (len m n) n (2*n+1)
abbrev P (m n : ℕ) := Pairs (len m n) (n+1) (2*n)
abbrev Source (m n : ℕ) := {w : Rows // SrcW m n w.1 w.2}
abbrev Target (m n : ℕ) := {w : Rows // TgtW m n w.1 w.2}
abbrev Opposite (m n : ℕ) := {w : Rows // Opp m n w}
abbrev Marked (L x y : ℕ) (F : Rows → Prop) :=
  {z : Pairs L x y × Fin (2*L) // F (turn L z.2.val z.1.val)}
abbrev Star (m n : ℕ) := Marked (len m n) (n+1) (2*n) (fun w => TgtP (len m n) w.1 w.2)
def surplus (m n : ℕ) (z : Star m n) :=
  extra (len m n) z.val.1.val z.val.2.val
end KN
