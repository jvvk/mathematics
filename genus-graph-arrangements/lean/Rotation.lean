import Walk

/-! Explicit finite model. Edge directions are reference orientations.
The order on the half-edges at each vertex is a cut of its cyclic order.
We use twice the intersection form to avoid a factor of one half. -/
namespace Genus
open LinearMap Module Submodule

variable {ι X E V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

theorem pullback_rank [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V)
    (f : W →ₗ[ℚ] V) :
    finrank ℚ (LinearMap.range (B.comp f f)) ≤ finrank ℚ (LinearMap.range B) := by
  let q := f.dualMap
  change finrank ℚ (LinearMap.range (LinearMap.comp q (LinearMap.comp B f))) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le q _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem ambient_witness [LinearOrder ι] [Fintype ι] [FiniteDimensional ℚ V]
    {A : Arcs ι X V} (C : Cover A) (r : ι)
    {D : LinearMap.BilinForm ℚ V} (alt : D.IsAlt) (h : ℕ)
    (large : 2*h ≤ finrank ℚ (LinearMap.range (D.restrict (cycles A Finset.univ)))) :
    ∃ s : Finset ι, s.card ≤ 4*h ∧
      2*h ≤ finrank ℚ (LinearMap.range (D.restrict (cycles A s))) := by
  obtain ⟨s,hs,hr⟩ := C.witness r (B := D.restrict (cycles A Finset.univ))
    (fun x => alt x) h large
  let j : localCycles A s →ₗ[ℚ] cycles A s :=
    ((cycles A Finset.univ).subtype.comp (localCycles A s).subtype).codRestrict
      (cycles A s) (fun x => x.property)
  exact ⟨s,hs,hr.trans (pullback_rank (D.restrict (cycles A s)) j)⟩

structure Rotation (ι X E : Type) where
  tail : E → X
  head : E → X
  member : ι → E → Prop
  pos : E × Bool → ℕ
  unique : Function.Injective pos

namespace Rotation
noncomputable section
variable (G : Rotation ι X E)

def vertex (a : E × Bool) : X := if a.2 then G.head a.1 else G.tail a.1

/-- A single positive traversal. Walk.rev supplies the reverse. -/
def arcs [DecidableEq E] : Arcs ι X (E → ℚ) :=
  fun i u v x => ∃ e, G.member i e ∧ u = G.tail e ∧ v = G.head e ∧
    x = Pi.single e (1 : ℚ)

/-- Outgoing flow at a half-edge. -/
def germ (a : E × Bool) : (E → ℚ) →ₗ[ℚ] ℚ :=
  if a.2 then -(LinearMap.proj a.1) else LinearMap.proj a.1

variable [Fintype E] [DecidableEq X]

def upper : LinearMap.BilinForm ℚ (E → ℚ) :=
  ∑ a : E × Bool, ∑ b : E × Bool,
    if G.vertex a = G.vertex b ∧ G.pos a < G.pos b then
      (germ a).smulRight (germ b)
    else 0

def skew : LinearMap.BilinForm ℚ (E → ℚ) := G.upper - G.upper.flip

theorem alt : G.skew.IsAlt := by
  intro x
  change G.upper x x - G.upper x x = 0
  exact sub_self _

variable [DecidableEq E]

/-- Intrinsic algebraic genus on the selected edges. Every omitted edge
has zero flow, so the same ambient ordered sum can be used for all s. -/
def algebraicGenus (s : Finset ι) : ℕ :=
  finrank ℚ (LinearMap.range (G.skew.restrict (cycles G.arcs s))) / 2

theorem witness [LinearOrder ι] [Fintype ι] (C : Cover G.arcs) (r : ι)
    (g : ℕ) (large : g < G.algebraicGenus Finset.univ) :
    ∃ s : Finset ι, s.card ≤ 4*g + 4 ∧ g < G.algebraicGenus s := by
  unfold algebraicGenus at *
  obtain ⟨s,hs,hr⟩ := ambient_witness C r G.alt (g+1) (by omega)
  exact ⟨s,by omega,by omega⟩

end
end Rotation
end Genus
#print axioms Genus.Rotation.witness
