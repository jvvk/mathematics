import Boundary
namespace Genus.Rotation
open Module Submodule LinearMap
noncomputable section
variable {ι X E : Type} (G : Rotation ι X E) (s : Finset ι)

def Adj (u v : X) := ∃ e, G.live s e ∧ G.tail e = u ∧ G.head e = v
abbrev Component := Quot (G.Adj s)
def compOf (v : X) : G.Component s := Quot.mk _ v

instance [Fintype X] : Finite (G.Component s) :=
  Finite.of_surjective (G.compOf s) (by intro q; induction q using Quot.ind; exact ⟨_,rfl⟩)

theorem same (e : E) (h : G.live s e) :
    G.compOf s (G.tail e) = G.compOf s (G.head e) :=
  Quot.sound (show G.Adj s _ _ from ⟨e,h,rfl,rfl⟩)

def colours (p : X → ℚ) (h : ∀ e, G.live s e → p (G.head e) = p (G.tail e)) :
    G.Component s → ℚ :=
  Quot.lift p (by rintro a b ⟨e,he,rfl,rfl⟩; exact (h e he).symm)

def constantMap : (G.Component s → ℚ) →ₗ[ℚ] G.Pot s where
  toFun p := (p ∘ G.compOf s,0)
  map_add' _ _ := by simp [Function.comp_def]; rfl
  map_smul' _ _ := by simp [Function.comp_def]; rfl

def owner : G.Face s → G.Component s :=
  Quot.lift (fun a => G.compOf s a.1) (by
    intro a b h
    cases h with
    | skip => rfl
    | wrap => rfl
    | left e he | right e he => exact G.same s e he)

def constantDye : (G.Component s → ℚ) →ₗ[ℚ] G.Dye s where
  toFun p := p ∘ G.owner s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype E] [DecidableEq E]

theorem component_count [Fintype X] : G.components s = Nat.card (G.Component s) := by
  classical
  let := Fintype.ofFinite (G.Component s)
  have inj : Function.Injective (G.constantMap s) := by
    intro a b e
    funext q
    induction q using Quot.ind with
    | _ v => exact congrArg (fun p : G.Pot s => p.1 v) e
  have eq : LinearMap.ker (G.grad s) = LinearMap.range (G.constantMap s) := by
    apply le_antisymm
    · intro p h
      have z := LinearMap.mem_ker.mp h
      have ps (e) (he : G.live s e) : p.1 (G.head e) = p.1 (G.tail e) := by
        rw [← sub_eq_zero, ← G.grad_active s p e he,z]; rfl
      refine ⟨G.colours s p.1 ps,Prod.ext rfl ?_⟩
      funext e
      change 0 = p.2 e
      rw [← G.grad_off s p e.val e.property,z]; rfl
    · rintro _ ⟨f,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (Pi.basisFun ℚ E).ext
      intro e
      rw [Pi.basisFun_apply]
      by_cases h : G.live s e
      · rw [show Pi.single e (1:ℚ) = unit e from rfl, G.grad_active s _ e h]
        exact sub_eq_zero.mpr (congrArg f (G.same s e h).symm)
      · exact G.grad_off s _ e h
  unfold components
  rw [eq,finrank_range_of_inj inj, Module.finrank_pi, Nat.card_eq_fintype_card]

variable [DecidableEq X] [Fintype X]

theorem trace_closed (f : G.Dye s) : G.traceMap s f ∈ G.Z s := by
  refine (G.cycle_iff s _).mpr ⟨G.trace_off s f,fun v => ?_⟩
  have h := G.recover s f v G.height
  have e : G.corner s v G.height = G.corner s v 0 :=
    Quot.sound (.wrap v _ G.below)
  rw [G.pre_end _ _ _ G.below,e] at h
  exact (add_eq_left.mp h.symm)

def boundary : G.Dye s →ₗ[ℚ] G.Z s :=
  (G.traceMap s).codRestrict (G.Z s) (G.trace_closed s)

theorem boundary_ker : finrank ℚ (LinearMap.ker (G.boundary s)) =
    Nat.card (G.Component s) := by
  let := Fintype.ofFinite (G.Component s)
  have inj : Function.Injective (G.constantDye s) := by
    intro a b e
    funext q
    induction q using Quot.ind with
    | _ v => exact congrFun e (G.corner s v 0)
  have eq : LinearMap.ker (G.boundary s) = LinearMap.range (G.constantDye s) := by
    apply le_antisymm
    · intro f hf
      have z : G.traceMap s f = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
      let p := fun v => f (G.corner s v 0)
      have fixed (v k) : f (G.corner s v k) = p v := by
        rw [G.recover s f v k, z]; simp [pre,p]
      have ps (e) (he : G.live s e) : p (G.head e) = p (G.tail e) := by
        rw [← fixed (G.head e) (G.pos (e,true)), ← fixed (G.tail e) (G.pos (e,false)+1)]
        exact congrArg f (Quot.sound (.left e he)).symm
      refine ⟨G.colours s p ps,?_⟩
      funext d
      induction d using Quot.ind with
      | _ a => exact (fixed a.1 a.2).symm
    · rintro _ ⟨q,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      funext e
      exact sub_self (q (G.compOf s (G.tail e)))
  rw [eq,finrank_range_of_inj inj,Module.finrank_pi,Nat.card_eq_fintype_card]

abbrev form := G.skew.restrict (G.Z s)

theorem radical (x : G.Z s) :
    x ∈ LinearMap.ker (G.form s) ↔
    ∃ p : X → ℚ, ∀ e, G.live s e → G.jump x e = p (G.head e) - p (G.tail e) := by
  classical
  have eq : x ∈ LinearMap.ker (G.form s) ↔ G.skew x ∈ (G.Z s).dualAnnihilator := by
    rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
    exact ⟨fun h y hy => LinearMap.congr_fun h (⟨y,hy⟩ : G.Z s),
      fun h => LinearMap.ext (fun y => h _ y.property)⟩
  rw [eq]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := G.potential s _ h
    refine ⟨fun v => p v / 2,fun e he => ?_⟩
    linarith [G.edge_formula s x.property e, hp e he]
  · rintro ⟨p,hp⟩
    rw [← G.grad_range s]
    refine ⟨(fun v => 2*p v,fun e => G.skew x (unit e.val)),?_⟩
    apply (Pi.basisFun ℚ E).ext
    intro e
    rw [Pi.basisFun_apply]
    by_cases h : G.live s e
    · simp only [show Pi.single e (1:ℚ) = unit e from rfl,G.grad_active s _ e h,
        G.edge_formula s x.property, hp e h, mul_sub]
    · exact G.grad_off s _ e h

theorem exact_boundary : LinearMap.range (G.boundary s) = LinearMap.ker (G.form s) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    apply (G.radical s _).mpr
    refine ⟨fun v => f (G.corner s v 0),fun e he => ?_⟩
    have eq : G.corner s (G.tail e) (G.pos (e,false)+1) =
        G.corner s (G.head e) (G.pos (e,true)) := Quot.sound (.left e he)
    have a := G.recover s f (G.tail e) (G.pos (e,false)+1)
    have b := G.recover s f (G.head e) (G.pos (e,true))
    have c := G.pre_inc (G.traceMap s f) (e,false)
    simp only [vertex,germ,Bool.false_eq_true,ite_false,proj_apply] at c
    rw [eq,c] at a
    change G.jump (G.traceMap s f) e = _
    unfold jump
    linarith
  · intro x h
    obtain ⟨p,hp⟩ := (G.radical s x).mp h
    obtain ⟨supp,closed⟩ := (G.cycle_iff s _).mp x.property
    let q (a : X × ℕ) := p a.1 + G.pre x a.1 a.2
    have ok (a b) (link : G.Link s a b) : q a = q b := by
      cases link with
      | skip v k free => exact congrArg (p v + ·) (G.pre_gap s _ supp v k free).symm
      | wrap v k bound => simp [q,G.pre_end _ _ _ bound,closed,show G.pre x v 0 = 0 by simp [pre]]
      | left e he =>
        have z := G.pre_inc x (e,false)
        have t := hp e he
        simp [vertex,germ] at z
        unfold jump at t
        simp only [q]
        linarith
      | right e he =>
        have z := G.pre_inc x (e,true)
        have t := hp e he
        simp [vertex,germ] at z
        unfold jump at t
        simp only [q]
        linarith
    refine ⟨Quot.lift q ok,?_⟩
    apply Subtype.ext
    funext e
    change p (G.tail e) + G.pre x (G.tail e) (G.pos (e,false)+1) -
      (p (G.tail e) + G.pre x (G.tail e) (G.pos (e,false))) = x.val e
    have z := G.pre_inc x (e,false)
    simp [vertex,germ] at z
    linarith

theorem euler_rank :
    finrank ℚ (LinearMap.range (G.form s)) + Fintype.card X + Nat.card (G.Face s) =
      G.edges s + 2 * Nat.card (G.Component s) := by
  let := Fintype.ofFinite (G.Face s)
  have a := (G.boundary s).finrank_range_add_finrank_ker
  rw [G.exact_boundary,G.boundary_ker,Module.finrank_pi] at a
  have b := (G.form s).finrank_range_add_finrank_ker
  have c := G.dimension s
  rw [G.component_count] at c
  rw [Nat.card_eq_fintype_card (α := G.Face s)]
  omega

def ribbonGenus :=
  (G.edges s + 2 * Nat.card (G.Component s) - (Fintype.card X + Nat.card (G.Face s))) / 2

theorem bridge : G.algebraicGenus s = G.ribbonGenus s := by
  unfold ribbonGenus algebraicGenus
  rw [← G.euler_rank s, add_assoc, Nat.add_sub_cancel]

theorem ribbon_witness [LinearOrder ι] [Fintype ι] (C : Cover G.arcs) (r : ι)
    (g : ℕ) (large : g < G.ribbonGenus Finset.univ) :
    ∃ s : Finset ι, s.card ≤ 4*g + 4 ∧ g < G.ribbonGenus s := by
  rw [← G.bridge] at large
  obtain ⟨t,a,b⟩ := G.witness C r g large
  exact ⟨t,a,by rwa [← G.bridge]⟩
end
end Genus.Rotation
#print axioms Genus.Rotation.ribbon_witness
