import Exchange
import ThreePaths
import TwoStarts
open Finset Rooted
namespace KN
abbrev Row := ℕ → ℤ
abbrev Rows := Row × Row
abbrev len (m n : ℕ) := m+n+1

def Word (s k : ℕ) (a : Row) : Prop :=
  Bits a ∧ (∀ i, s ≤ i → a i = 0) ∧ (∑ i ∈ range s, a i) = (k : ℤ)
abbrev W (s k : ℕ) := {a // Word s k a}
def Pair (L x y : ℕ) (w : Rows) := Word L x w.1 ∧ Word (2*L) y w.2
abbrev Pairs (L x y : ℕ) := {w // Pair L x y w}
def shift (s r : ℕ) (a : Row) : Row := fun i => if i < s then a ((r+i)%s) else 0
def turn (L r : ℕ) (w : Rows) : Rows := (shift L r w.1, shift (2*L) r w.2)
def ht (L : ℕ) (w : Rows) := H L w.1 w.2
def pos (L : ℕ) (w : Rows) (r : ℕ) := TwoStarts.Good (ht L w) (2*L) r
def eligible (L : ℕ) (w : Rows) (r : ℕ) :=
  r < 2*L ∧ TgtP L (turn L r w).1 (turn L r w).2
def extra (L : ℕ) (w : Rows) (r : ℕ) :=
  L ≤ r ∧ ht L (turn L r w) L = 1
def below (a b : Row) (d : ℕ) :=
  ∀ k ≤ d, (∑ i ∈ range k, b i) ≤ ∑ i ∈ range k, a i
abbrev Trio := Row × Row × Row
def Paths (m n : ℕ) (t : Trio) :=
  Word (m+n) n t.1 ∧ Word (m+n) n t.2.1 ∧ Word (m+n) n t.2.2 ∧
  below t.1 t.2.1 (m+n) ∧ below t.1 t.2.2 (m+n)
abbrev X (m n : ℕ) := {t // Paths m n t}
def block (d start : ℕ) (a : Row) : Row := fun i => if i < d then a (start+i) else 0
def unpack (d : ℕ) (w : Rows) : Trio :=
  (block d 1 w.1, block d 1 w.2, block d (d+2) w.2)
def pack (d : ℕ) (t : Trio) : Rows :=
  (fun i => if i = 0 then 1 else t.1 (i-1),
   fun i => if i = 0 then 0 else if i ≤ d then t.2.1 (i-1)
            else if i = d+1 then 0 else t.2.2 (i-(d+2)))
def Opp (m n : ℕ) (w : Rows) := TgtW m n w.1 w.2 ∧ ht (len m n) w (len m n) = 1
end KN
