import Rotation
import Mathlib.LinearAlgebra.Dual.Lemmas

/- The annihilator of closed walks consists of gradients on the selected
edges, with arbitrary values on unused edges. Isolates are retained. -/
namespace Genus.Rotation
open LinearMap Module Submodule
noncomputable section
variable {ι X E : Type} (G : Rotation ι X E) (s : Finset ι)
def live (e : E) := ∃ i ∈ s, G.member i e
abbrev Off := {e // ¬G.live s e}
abbrev Pot := (X → ℚ) × (G.Off s → ℚ)
abbrev Z [DecidableEq E] := cycles G.arcs s
variable [Fintype E] [DecidableEq E]

def value (e : E) : G.Pot s →ₗ[ℚ] ℚ := by
  classical
  let coord (v : X) : Dual ℚ (X → ℚ) := LinearMap.proj v
  exact if h : G.live s e then
    LinearMap.comp (coord (G.head e) - coord (G.tail e) : Dual ℚ (X → ℚ)) (LinearMap.fst ℚ _ _)
    else (LinearMap.proj (⟨e,h⟩ : G.Off s) : Dual ℚ (G.Off s → ℚ)).comp (LinearMap.snd ℚ _ _)

def grad : G.Pot s →ₗ[ℚ] Dual ℚ (E → ℚ) :=
  ∑ e, (G.value s e).smulRight (LinearMap.proj e)

def unit (e : E) : E → ℚ := Pi.single e 1

theorem grad_unit (p : G.Pot s) (e : E) :
    G.grad s p (unit e) = G.value s e p := by
  simp [grad,LinearMap.sum_apply,unit,Pi.single_apply,smul_eq_mul, mul_ite]

theorem grad_active (p : G.Pot s) (e : E) (h : G.live s e) :
    G.grad s p (unit e) = p.1 (G.head e) - p.1 (G.tail e) := by
  rw [G.grad_unit, value, dite_eq_left h]; rfl

theorem grad_off (p : G.Pot s) (e : E) (h : ¬G.live s e) :
    G.grad s p (unit e) = p.2 ⟨e,h⟩ := by
  rw [G.grad_unit, value, dite_eq_right h]; rfl

theorem telescopes (p : G.Pot s) {u v x} (w : Walk G.arcs s u v x) :
    G.grad s p x = p.1 v - p.1 u := by
  induction w with
  | nil => simp
  | @edge i u v x hi e =>
    obtain ⟨a,ha,rfl,rfl,rfl⟩ := e
    exact G.grad_active s p a ⟨i,hi,ha⟩
  | join _ _ a b => rw [map_add,a,b]; abel
  | rev _ a => rw [map_neg,a]; abel

omit [Fintype E] in
theorem potential (f : Dual ℚ (E → ℚ)) (hf : f ∈ (G.Z s).dualAnnihilator) :
    ∃ p : X → ℚ, ∀ e, G.live s e → f (unit e) = p (G.head e) - p (G.tail e) := by
  classical
  let reach (v : X) : Set X := {u | ∃ x, Walk G.arcs s u v x}
  have yes (v : X) : ∃ u, u ∈ reach v := ⟨v,0,.nil v⟩
  let root (v : X) := Classical.choose (yes v)
  have acc (v : X) : ∃ x, Walk G.arcs s (root v) v x := Classical.choose_spec (yes v)
  choose q hq using acc
  refine ⟨fun v => f (q v),?_⟩
  rintro e ⟨i,hi,he⟩
  have step : Walk G.arcs s (G.tail e) (G.head e) (unit e) :=
    .edge hi ⟨e,he,rfl,rfl,rfl⟩
  have eq : reach (G.tail e) = reach (G.head e) := by
    ext u
    constructor
    · rintro ⟨x,w⟩; exact ⟨_,w.join step⟩
    · rintro ⟨x,w⟩; exact ⟨_,w.join step.rev⟩
  have er : root (G.tail e) = root (G.head e) := by
    have aux (S T : Set X) (h : S = T) (a : ∃ u, u ∈ S) (b : ∃ u, u ∈ T) :
        Classical.choose a = Classical.choose b := by subst T; rfl
    exact aux _ _ eq (yes _) (yes _)
  have w := (hq (G.tail e)).join step
  rw [er] at w
  have z := (Submodule.mem_dualAnnihilator f).mp hf _ (w.join (hq (G.head e)).rev).closed
  simp only [map_add,map_neg] at z
  linarith

theorem grad_range : LinearMap.range (G.grad s) = (G.Z s).dualAnnihilator := by
  classical
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    change G.Z s ≤ LinearMap.ker (G.grad s p)
    apply span_le.mpr
    rintro x ⟨v,w⟩
    exact LinearMap.mem_ker.mpr ((G.telescopes s p w).trans (sub_self _))
  · intro f hf
    obtain ⟨p,hp⟩ := G.potential s f hf
    refine ⟨(p,fun e => f (unit e.val)),?_⟩
    apply (Pi.basisFun ℚ E).ext
    intro e
    rw [Pi.basisFun_apply]
    by_cases h : G.live s e
    · exact (G.grad_active s _ e h).trans (hp e h).symm
    · exact G.grad_off s _ e h

def components := finrank ℚ (LinearMap.ker (G.grad s))
def edges := Fintype.card E - Nat.card (G.Off s)

theorem dimension [Fintype X] :
    finrank ℚ (G.Z s) + Fintype.card X = G.edges s + G.components s := by
  classical
  have a := (G.grad s).finrank_range_add_finrank_ker
  rw [G.grad_range, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at a
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (G.Z s)
  rw [Module.finrank_pi] at b
  have c : Fintype.card (G.Off s) ≤ Fintype.card E :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold edges components
  rw [Nat.card_eq_fintype_card]
  omega

end
end Genus.Rotation
