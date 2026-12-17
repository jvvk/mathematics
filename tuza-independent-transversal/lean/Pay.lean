import Core
open Finset Classical
noncomputable section
namespace TC
variable {V E C : Type} (G : Net V E C) (p : Paint E C)
def slot (T : V → Bool) (x : V) (i : C) := Used G p x i ∧ ¬ (T x = true ∧ R G p x i)
def bill (T : V → Bool) (e : E) := ∃ i, Both G e i ∧ ∀ x, Inc G x e → ¬ slot G p T x i
def save (T : V → Bool) (x : V) (e : E) := T x = true ∧ A G p x e
def inside (T : V → Bool) (e : E) := B G p e ∧ T (G.a e) = true ∧ T (G.b e) = true
def outstanding (T : V → Bool) (x : V) (e : E) := save G p T x e ∧ ¬ D G p e
def target [Fintype V] [Fintype E] [Fintype C] (T : V → Bool) :=
  num (bill G p T) + ∑ x, num (slot G p T x)
end TC
