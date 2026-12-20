import Incidence
namespace Genus.Rotation
open LinearMap Module Submodule
noncomputable section
variable {ι X E : Type} (G : Rotation ι X E) (s : Finset ι)
variable [Fintype E] [DecidableEq E] [DecidableEq X]

def total (x : E → ℚ) (v : X) :=
  ∑ a : E × Bool, if G.vertex a = v then germ a x else 0

def pre (x : E → ℚ) (v : X) (k : ℕ) :=
  ∑ a : E × Bool, if G.vertex a = v ∧ G.pos a < k then germ a x else 0

def post (x : E → ℚ) (b : E × Bool) :=
  ∑ a : E × Bool, if G.vertex b = G.vertex a ∧ G.pos b < G.pos a then germ a x else 0

theorem split (x : E → ℚ) (b : E × Bool) :
    G.pre x (G.vertex b) (G.pos b) + G.post x b + germ b x = G.total x (G.vertex b) := by
  have h : germ b x = ∑ a : E × Bool, if a = b then germ a x else 0 := by simp
  unfold total pre post
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rcases lt_trichotomy (G.pos a) (G.pos b) with l|e|g
  · simp [l,not_lt.mpr l.le,show a ≠ b from fun h => l.ne (congrArg G.pos h)]
  · rw [G.unique e]
    simp
  · simp [g,not_lt.mpr g.le,show a ≠ b from fun h => g.ne (congrArg G.pos h.symm),
          eq_comm (a := G.vertex b)]

theorem skew_unit (x : E → ℚ) (e : E) :
    G.skew x (unit e) =
    (G.pre x (G.tail e) (G.pos (e,false)) - G.pre x (G.head e) (G.pos (e,true))) -
    (G.post x (e,false) - G.post x (e,true)) := by
  have ev (f : E × Bool → ℚ) :
      ∑ b, f b * germ b (unit e) = f (e,false) - f (e,true) := by
    simp [Fintype.sum_prod_type, germ, unit, Pi.single_apply,
      mul_ite, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
  change G.upper x (unit e) - G.upper (unit e) x = _
  congr 1
  · rw [show G.pre x (G.tail e) (G.pos (e,false)) - G.pre x (G.head e) (G.pos (e,true)) =
        ∑ b, G.pre x (G.vertex b) (G.pos b) * germ b (unit e) from
          (ev (fun b => G.pre x (G.vertex b) (G.pos b))).symm]
    unfold upper pre
    simp only [LinearMap.BilinForm.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  · rw [← ev (G.post x)]
    unfold upper post
    simp only [LinearMap.BilinForm.sum_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [mul_comm]

omit [DecidableEq E] in
theorem total_sum [Fintype X] (x : E → ℚ) (p : X → ℚ) :
    ∑ v, G.total x v * p v = ∑ e, (p (G.tail e) - p (G.head e)) * x e := by
  unfold total
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type,vertex,germ,mul_add,
    mul_comm,sub_eq_add_neg,add_comm]

omit [Fintype E] [DecidableEq X] in
theorem supported {x} (h : x ∈ G.Z s) (e : E) (he : ¬G.live s e) : x e = 0 := by
  have a : G.Z s ≤ LinearMap.ker (LinearMap.proj e : Dual ℚ (E → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,w⟩
    change _ = (0 : ℚ)
    suffices ∀ {u v y}, Walk G.arcs s u v y → y e = 0 from this w
    intro u v y w
    induction w with
    | nil => rfl
    | @edge i u v x hi arc =>
      obtain ⟨d,hd,_,_,rfl⟩ := arc
      simp [show e ≠ d from fun a => he ⟨i,hi,a.symm ▸ hd⟩]
    | join _ _ a b => simp [a,b]
    | rev _ a => simp [a]
  exact LinearMap.mem_ker.mp (a h)

theorem grad_sum [Fintype X] (x : E → ℚ) (sx : ∀ e, ¬G.live s e → x e = 0)
    (p : G.Pot s) : G.grad s p x = -∑ v, G.total x v * p.1 v := by
  classical
  rw [G.total_sum, ← Finset.sum_neg_distrib]
  simp only [grad, LinearMap.sum_apply, LinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.live s e
  · rw [← G.grad_unit, G.grad_active _ _ _ h, ← neg_mul, neg_sub]; rfl
  · simp [sx e h]

theorem cycle_iff [Fintype X] (x : E → ℚ) :
    x ∈ G.Z s ↔ (∀ e, ¬G.live s e → x e = 0) ∧ ∀ v, G.total x v = 0 := by
  constructor
  · intro hx
    refine ⟨G.supported s hx,fun v => ?_⟩
    let p : G.Pot s := (Pi.single v 1,0)
    have q : G.grad s p ∈ (G.Z s).dualAnnihilator := by
      rw [← G.grad_range s]; exact ⟨_,rfl⟩
    have h := (Submodule.mem_dualAnnihilator _).mp q x hx
    rw [G.grad_sum s x (G.supported s hx)] at h
    simpa [p,Pi.single_apply,mul_ite] using h
  · rintro ⟨sx,h⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (G.Z s) x).mp
    rw [← G.grad_range s]
    rintro _ ⟨p,rfl⟩
    simp [G.grad_sum s x sx p, h]

def jump (x : E → ℚ) (e : E) :=
  G.pre x (G.tail e) (G.pos (e,false)) + x e - G.pre x (G.head e) (G.pos (e,true))

theorem edge_formula [Fintype X] {x} (hx : x ∈ G.Z s) (e : E) :
    G.skew x (unit e) = 2 * G.jump x e := by
  have h := ((G.cycle_iff s x).mp hx).2
  have a := (G.split x (e,false)).trans (h _)
  have b := (G.split x (e,true)).trans (h _)
  simp [vertex,germ] at a b
  rw [G.skew_unit]
  unfold jump
  linarith

end
end Genus.Rotation
