import Core
import Count
open Finset Classical
noncomputable section
namespace TC
variable {V E C : Type} (G : Net V E C) (p : Paint E C)
def link (x y : V) := ∃ e, B G p e ∧ Inc G x e ∧ Inc G y e ∧ x ≠ y
def Low (S : Finset V) (x : V) := ∀ y ∈ S, ∀ z ∈ S, link G p x y → link G p x z → y = z
def RingSet (S : Finset V) := S.Nonempty ∧ ∀ x ∈ S, ¬Low G p S x
def Proper (S : Finset V) (c : V → Bool) := ∀ x ∈ S, ∀ y ∈ S, link G p x y → c x ≠ c y
def bad (S : Finset V) (c : V → Bool) (e : E) := B G p e ∧ G.a e ∈ S ∧ G.b e ∈ S ∧ c (G.a e) = c (G.b e)
def marks [Fintype E] (S : Finset V) := (S.filter (Mark G p)).card
variable {G p}
theorem link_sym {x y} (h : link G p x y) : link G p y x := by
  obtain ⟨e,h,i,j,k⟩ := h
  exact ⟨e,h,j,i,k.symm⟩
theorem get_two {S : Finset V} {x} (h : ¬Low G p S x) :
    ∃ y ∈ S, ∃ z ∈ S, link G p x y ∧ link G p x z ∧ y ≠ z := by
  unfold Low at h
  push Not at h
  exact h
theorem be_link {e} (h : B G p e) : link G p (G.a e) (G.b e) :=
 ⟨e,h,Or.inl rfl,Or.inr rfl,G.loop e⟩
end TC
