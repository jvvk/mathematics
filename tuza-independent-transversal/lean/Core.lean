import Mathlib
noncomputable section
open Classical Finset
namespace TC

/-- A split presentation of the graph. V are the outside vertices, C the
independent transversal. E indexes the outside edges, L the spokes. -/
structure Net (V E C : Type) where
  a : E → V
  b : E → V
  L : V → Finset C
  loop : ∀ e, a e ≠ b e

variable {V E C : Type} (G : Net V E C)
def Inc (x : V) (e : E) := x = G.a e ∨ x = G.b e
def Meet (e f : E) := ∃ x, Inc G x e ∧ Inc G x f
/-- For an edge x--y, the other edges at x and y are disjoint.
This encodes simplicity and triangle-freeness of the outside graph. -/
def Sparse : Prop := ∀ e x y, Inc G x e → Inc G y e → x ≠ y →
  ∀ f g, f ≠ e → g ≠ e → Inc G x f → Inc G y g → ¬ Meet G f g
def Both (e : E) (i : C) := ∀ x, Inc G x e → i ∈ G.L x
def Multi (e : E) := ∃ i j, i ≠ j ∧ Both G e i ∧ Both G e j
abbrev Paint (E C : Type) := E → Option C
structure OK (p : Paint E C) : Prop where
  elig : ∀ e i, p e = some i → Both G e i
  inj : ∀ e f i, p e = some i → p f = some i → Meet G e f → e = f

variable (p : Paint E C)
def Used (x : V) (i : C) := ∃ e, Inc G x e ∧ p e = some i
def Free (x : V) (i : C) := i ∈ G.L x ∧ ¬ Used G p x i
def D (e : E) := ∃ i, ∀ x, Inc G x e → Free G p x i
def On (e : E) := p e ≠ none
def Hit (x : V) (e : E) := Inc G x e ∧ D G p e

inductive R (x : V) : C → Prop
| root {i} : Free G p x i → R x i
| step {i j e y} : Inc G x e → Inc G y e → x ≠ y → p e = some j →
    R x i → Free G p y i → R x j

def A (x : V) (e : E) := Inc G x e ∧ ∃ i, p e = some i ∧ R G p x i
def B (e : E) := (∃ i, R G p (G.a e) i ∧ R G p (G.b e) i) ∧
  ¬ A G p (G.a e) e ∧ ¬ A G p (G.b e) e
def BI (x : V) (e : E) := Inc G x e ∧ B G p e
def ind (P : Prop) := if P then 1 else 0
def num {α : Type} [Fintype α] (P : α → Prop) := (univ.filter P).card
variable [Fintype E]
def Local := ∀ x, (G.L x).card ≤ 4 ∨ num (fun e => Inc G x e ∧ Multi G e) ≤ 3
def degD (x : V) := num (Hit G p x)
def degB (x : V) := num (BI G p x)
def Heavy (x : V) := 2 ≤ degD G p x
def Mark (x : V) := ∃ e y, Hit G p x e ∧ Inc G y e ∧ x ≠ y ∧ Heavy G p y
structure Best : Prop extends OK G p where
  maxOn : ∀ q, OK G q → num (On q) ≤ num (On p)
  maxD : ∀ q, OK G q → (∀ e, On q e ↔ On p e) → num (D G q) ≤ num (D G p)
end TC
