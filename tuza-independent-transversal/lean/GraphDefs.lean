import Core
open Classical Finset
noncomputable section
namespace TC
variable {V : Type} (J : SimpleGraph V) (S : Finset V)

def Independent : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y
def Transversal : Prop := ∀ x y z, J.Adj x y → J.Adj y z → J.Adj z x →
  x ∈ S ∨ y ∈ S ∨ z ∈ S
def hubs (x : V) := S.filter (J.Adj x)
def LocalCondition [Fintype V] := ∀ x ∉ S, (hubs J S x).card ≤ 4 ∨
  num (fun y => y ∉ S ∧ J.Adj x y ∧ 2 ≤ ((hubs J S x) ∩ (hubs J S y)).card) ≤ 3

def Tri (t : V × V × V) := J.Adj t.1 t.2.1 ∧ J.Adj t.2.1 t.2.2 ∧ J.Adj t.2.2 t.1
def sides (t : V × V × V) : Finset (Sym2 V) :=
  {s(t.1,t.2.1), s(t.2.1,t.2.2), s(t.2.2,t.1)}
def Packing (P : Finset (V × V × V)) :=
  (∀ t ∈ P, Tri J t) ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Disjoint (sides t) (sides u)
def Cover (F : Finset (Sym2 V)) :=
  (∀ e ∈ F, e ∈ J.edgeSet) ∧ ∀ x y z, J.Adj x y → J.Adj y z → J.Adj z x →
    s(x,y) ∈ F ∨ s(y,z) ∈ F ∨ s(z,x) ∈ F
def packingNumber := sSup {n : ℕ | ∃ P, Packing J P ∧ P.card = n}
def coverNumber := sInf {n : ℕ | ∃ F, Cover J F ∧ F.card = n}

variable [LinearOrder V]
abbrev Outside := {e : V × V // e.1 < e.2 ∧ J.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S}
def splitNet : Net V (Outside J S) V :=
  ⟨fun e => e.val.1, fun e => e.val.2, hubs J S, fun e => e.property.1.ne⟩
end TC
