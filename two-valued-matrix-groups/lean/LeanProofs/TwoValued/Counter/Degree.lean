import LeanProofs.TwoValued.Basic

/-!
# A lower bound for permutation degrees

`X = 𝔽₂⁴` with a symplectic form. Suppose a group contains a central involution `z`, elements `h w` for `w ∈ X × X` that
multiply like signed translations and modulations (`z` is the sign), an element `c` of order three acting on the labels by
`(u, v) ↦ (u + v, u)`, and elements `s p q` of order three acting by the rotation of the plane `⟨p, q⟩`. Then in every action
on fewer than 96 points `z` acts trivially (`Config.fixed`).

If `z` moves `x`, the labels whose `h w` fix `x` up to `z` form an isotropic subspace `L`, so the `h`-orbit of `x` has at least
32 points. An element of order three permuting these orbits must keep the orbit of `x`, as there is no room for three. So it
keeps `L`. Applied to `c` and one rotation this produces two labels in `L` that do not commute.
-/

namespace TwoValued.Counter

/-- `𝔽₂⁴`. -/
abbrev X := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

instance : DecidableEq X := inferInstance
instance : Fintype X := inferInstance

theorem add_self (x : X) : x + x = 0 := by revert x; decide

theorem add_self' (w : X × X) : w + w = 0 := Prod.ext (add_self _) (add_self _)

theorem card_labels : Fintype.card ((X × X) × Bool) = 512 := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]

/-- The symplectic form on `X`. -/
def br (x y : X) : ZMod 2 := x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1

theorem br_add_left (x y t : X) : br (x + y) t = br x t + br y t := by simp only [br, Prod.fst_add, Prod.snd_add]; ring
theorem br_add_right (x y t : X) : br t (x + y) = br t x + br t y := by simp only [br, Prod.fst_add, Prod.snd_add]; ring
theorem br_comm (x y : X) : br x y = br y x := by simp only [br]; ring
theorem br_smul_left (a : ZMod 2) (x t : X) : br (a • x) t = a * br x t := by
  simp only [br, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem br_smul_right (a : ZMod 2) (x t : X) : br t (a • x) = a * br t x := by rw [br_comm, br_smul_left, br_comm]
theorem br_self (x : X) : br x x = 0 := by revert x; decide

theorem br_zero (x : X) : br 0 x = 0 := by simp [br]

/-- Rotation `p → q → p + q → p` of the plane `⟨p, q⟩`, the identity on its orthogonal complement when `br p q = 1`. -/
def rot (p q y : X) : X := y + br y q • (p + q) + br y p • p

/-- The label form: `h w` and `h t` commute up to the sign `B w t`. -/
def B (w t : X × X) : ZMod 2 := br w.2 t.1 + br t.2 w.1

/-- `B` as a bilinear form. -/
def Bf : LinearMap.BilinForm (ZMod 2) (X × X) :=
  LinearMap.mk₂ (ZMod 2) B
    (fun w w' t ↦ by simp only [B, Prod.fst_add, Prod.snd_add, br_add_left, br_add_right]; ring)
    (fun a w t ↦ by simp only [B, Prod.smul_fst, Prod.smul_snd, br_smul_left, smul_eq_mul, br_comm t.2]; ring)
    (fun w t t' ↦ by simp only [B, Prod.fst_add, Prod.snd_add, br_add_left, br_add_right]; ring)
    (fun a w t ↦ by simp only [B, Prod.smul_fst, Prod.smul_snd, br_smul_left, smul_eq_mul, br_comm w.2]; ring)

theorem Bf_apply (w t : X × X) : Bf w t = B w t := rfl

theorem B_comm (w t : X × X) : B w t = B t w := by simp only [B]; ring

theorem br_nondeg (x : X) (h : ∀ y, br x y = 0) : x = 0 := by revert x; decide

theorem Bf_isRefl : Bf.IsRefl := fun w t h ↦ by rw [Bf_apply] at *; rw [B_comm]; exact h

theorem Bf_nondeg : Bf.Nondegenerate := by
  refine (Bf_isRefl.nondegenerate_iff_separatingLeft).2 fun w hw ↦ ?_
  refine Prod.ext (br_nondeg _ fun y ↦ ?_) (br_nondeg _ fun y ↦ ?_)
  · have := hw (0, y)
    rw [Bf_apply, B, br_comm w.2, br_comm y, br_zero, zero_add] at this
    exact this
  · have := hw (y, 0)
    rw [Bf_apply, B, br_zero, add_zero] at this
    exact this

/-- An isotropic subspace of the eight-dimensional label space has at most sixteen elements. -/
theorem card_isotropic (L : Submodule (ZMod 2) (X × X)) (h : ∀ w ∈ L, ∀ t ∈ L, B w t = 0) : Nat.card L ≤ 16 := by
  have h1 : L ≤ Bf.orthogonal L := fun t ht w hw ↦ h w hw t ht
  have h2 := LinearMap.BilinForm.finrank_orthogonal Bf_nondeg L
  have h3 := Submodule.finrank_mono h1
  have h4 : Module.finrank (ZMod 2) (X × X) = 8 := by simp
  have h5 : Module.finrank (ZMod 2) L ≤ 4 := by omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L), Nat.card_zmod]
  calc 2 ^ Module.finrank (ZMod 2) L ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h5
    _ = 16 := by norm_num

/-- The relations used by the bound. -/
structure Config {G : Type*} [Group G] (z : G) (h : X × X → G) (c : G) (s : X → X → G) : Prop where
  zz : z * z = 1
  zcomm : ∀ g, z * g = g * z
  mul : ∀ w t, h w * h t = h (w + t) ∨ h w * h t = z * h (w + t)
  anti : ∀ w t, B w t = 1 → h w * h t = z * (h t * h w)
  c3 : c * c * c = 1
  ch : ∀ u v, c * h (u, v) = h (u + v, u) * c ∨ c * h (u, v) = z * (h (u + v, u) * c)
  s3 : ∀ p q, br p q = 1 → s p q * s p q * s p q = 1
  sh : ∀ p q, br p q = 1 → ∀ u v, s p q * h (u, v) = h (rot p q u, rot p q v) * s p q ∨
    s p q * h (u, v) = z * (h (rot p q u, rot p q v) * s p q)

namespace Config

variable {G : Type*} [Group G] {z : G} {h : X × X → G} {c : G} {s : X → X → G} {Ω : Type*} [MulAction G Ω]

theorem h_zero (C : Config z h c s) : h 0 = 1 ∨ h 0 = z := by
  rcases C.mul 0 0 with e | e <;> rw [add_zero] at e
  · exact Or.inl (mul_eq_left.1 e)
  · exact Or.inr (mul_right_cancel e)

/-- The signed `h w` form a subgroup. -/
def H (C : Config z h c s) : Subgroup G where
  carrier := {g | ∃ w, g = h w ∨ g = z * h w}
  mul_mem' := by
    rintro _ _ ⟨w, rfl | rfl⟩ ⟨t, rfl | rfl⟩ <;> refine ⟨w + t, ?_⟩ <;>
      rcases C.mul w t with e | e
    · exact Or.inl e
    · exact Or.inr e
    · right; rw [← mul_assoc, ← C.zcomm, mul_assoc, e]
    · left; rw [← mul_assoc, ← C.zcomm, mul_assoc, e, ← mul_assoc, C.zz, one_mul]
    · right; rw [mul_assoc, e]
    · left; rw [mul_assoc, e, ← mul_assoc, C.zz, one_mul]
    · left; rw [mul_assoc, ← mul_assoc (h w), ← C.zcomm (h w), mul_assoc, e, ← mul_assoc, C.zz, one_mul]
    · right; rw [mul_assoc, ← mul_assoc (h w), ← C.zcomm (h w), mul_assoc, e, ← mul_assoc, C.zz, one_mul]
  one_mem' := by
    refine ⟨0, ?_⟩
    rcases C.h_zero with e | e
    · exact Or.inl e.symm
    · right; rw [e, C.zz]
  inv_mem' := by
    have key : ∀ w, (h w)⁻¹ = h w ∨ (h w)⁻¹ = z * h w := fun w ↦ by
      have e := C.mul w w
      rw [add_self' w] at e
      have : h w * h w = 1 ∨ h w * h w = z := by
        rcases e with e | e <;> rcases C.h_zero with e' | e' <;> rw [e'] at e
        · exact Or.inl e
        · exact Or.inr e
        · right; rw [e, mul_one]
        · left; rw [e, C.zz]
      rcases this with e | e
      · exact Or.inl (inv_eq_of_mul_eq_one_left e)
      · right; refine inv_eq_of_mul_eq_one_left ?_; rw [mul_assoc, e, C.zz]
    have zi : z⁻¹ = z := inv_eq_of_mul_eq_one_left C.zz
    rintro _ ⟨w, rfl | rfl⟩ <;> refine ⟨w, ?_⟩
    · exact key w
    · rw [mul_inv_rev, zi, ← C.zcomm]
      rcases key w with e | e <;> rw [e]
      · exact Or.inr rfl
      · left; rw [← mul_assoc, C.zz, one_mul]

theorem zz_smul (C : Config z h c s) (x : Ω) : z • z • x = x := by rw [smul_smul, C.zz, one_smul]

theorem z_smul_comm (C : Config z h c s) (g : G) (x : Ω) : g • z • x = z • g • x := by
  rw [smul_smul, smul_smul, C.zcomm]

/-- The labels whose elements fix `x` up to `z`. -/
def L (C : Config z h c s) (x : Ω) : Submodule (ZMod 2) (X × X) where
  carrier := {w | h w • x = x ∨ h w • x = z • x}
  add_mem' := by
    intro w t hw ht
    have e : h (w + t) = h w * h t ∨ h (w + t) = z * (h w * h t) := by
      rcases C.mul w t with e | e
      · exact Or.inl e.symm
      · right; rw [e, ← mul_assoc, C.zz, one_mul]
    simp only [Set.mem_ofPred_eq] at *
    rcases e with e | e <;> rcases hw with hw | hw <;> rcases ht with ht | ht <;>
      simp only [e, mul_smul, ht, hw, C.z_smul_comm, C.zz_smul, true_or, or_true]
  zero_mem' := by
    rcases C.h_zero with e | e
    · left; rw [e, one_smul]
    · right; rw [e]
  smul_mem' := by
    intro a w hw
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · rw [zero_smul]
      rcases C.h_zero with e | e
      · left; rw [e, one_smul]
      · right; rw [e]
    · rwa [one_smul]

theorem mem_L (C : Config z h c s) {x : Ω} {w : X × X} : w ∈ C.L x ↔ h w • x = x ∨ h w • x = z • x := Iff.rfl

/-- If `z` moves `x`, the labels fixing `x` up to sign commute. -/
theorem isotropic (C : Config z h c s) {x : Ω} (hx : z • x ≠ x) : ∀ w ∈ C.L x, ∀ t ∈ C.L x, B w t = 0 := by
  intro w hw t ht
  by_contra hne
  have h1 : B w t = 1 := by revert hne; generalize B w t = b; revert b; decide
  have e := congrArg (· • x) (C.anti w t h1)
  rw [C.mem_L] at hw ht
  rcases hw with hw | hw <;> rcases ht with ht | ht <;>
    simp only [mul_smul, ht, hw, C.z_smul_comm, C.zz_smul] at e
  all_goals first | exact hx e | exact hx e.symm

/-- Counting a map whose fibres inject into `Γ`. -/
theorem card_le_of_fibres {α Γ : Type*} [Finite α] [Finite Γ] [Finite Ω] (f : α → Ω) (T : Set Ω) (hT : ∀ a, f a ∈ T)
    (hf : ∀ a₀, ∃ ψ : {a // f a = f a₀} → Γ, Function.Injective ψ) : Nat.card α ≤ Nat.card Γ * T.ncard := by
  classical
  have := Fintype.ofFinite α
  have hfib : ∀ y ∈ Finset.univ.image f, (Finset.univ.filter fun a ↦ f a = y).card ≤ Nat.card Γ := by
    intro y hy
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ψ, hψ⟩ := hf a₀
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective ψ hψ
  have hsub : (Finset.univ.image f).card ≤ T.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hT a
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_le_mul_card_image Finset.univ _ hfib).trans (Nat.mul_le_mul_left _ hsub)

/-- If `z` moves `x`, the orbit of `x` under the signed `h w` has at least `512 / |L|` points. -/
theorem orbit_mul (C : Config z h c s) [Finite Ω] {x : Ω} (hx : z • x ≠ x) :
    512 ≤ Nat.card (C.L x) * (MulAction.orbit C.H x).ncard := by
  let f : (X × X) × Bool → Ω := fun w ↦ if w.2 then z • h w.1 • x else h w.1 • x
  have hmem : ∀ w, f w ∈ MulAction.orbit C.H x := by
    rintro ⟨w, _ | _⟩
    · exact ⟨⟨h w, w, Or.inl rfl⟩, rfl⟩
    · exact ⟨⟨z * h w, w, Or.inr rfl⟩, mul_smul _ _ _⟩
  have hzy : ∀ w, z • h w • x ≠ h w • x := fun w e ↦ hx (by
    rw [← C.z_smul_comm] at e; exact MulAction.injective (h w) e)
  -- two labels with the same image up to sign differ by an element of `L`
  have hdiff : ∀ w t, (h w • x = h t • x ∨ h w • x = z • h t • x) → w + t ∈ C.L x := by
    intro w t e
    have e1 : h t • h w • x = h t • h t • x ∨ h t • h w • x = z • h t • h t • x := by
      rcases e with e | e
      · left; rw [e]
      · right; rw [e, C.z_smul_comm]
    have e2 : h t • h t • x = x ∨ h t • h t • x = z • x := by
      have h0 := (C.L x).zero_mem
      rw [C.mem_L] at h0
      have e3 := C.mul t t
      rw [add_self' t] at e3
      rw [smul_smul]
      rcases e3 with e3 | e3 <;> rcases h0 with h0 | h0 <;> simp only [e3, mul_smul, h0, C.zz_smul, true_or, or_true]
    have e4 : h (w + t) = h t * h w ∨ h (w + t) = z * (h t * h w) := by
      rw [add_comm]
      rcases C.mul t w with e | e
      · exact Or.inl e.symm
      · right; rw [e, ← mul_assoc, C.zz, one_mul]
    rw [C.mem_L]
    rcases e4 with e4 | e4 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
      simp only [e4, mul_smul, e1, e2, C.zz_smul, true_or, or_true]
  have hl : ∀ w w₀ : (X × X) × Bool, f w = f w₀ → w.1 + w₀.1 ∈ C.L x := by
    rintro ⟨w, b⟩ ⟨w₀, b₀⟩ e
    refine hdiff w w₀ ?_
    cases b <;> cases b₀ <;> simp only [f, ite_true, ite_false, Bool.false_eq_true] at e
    · exact Or.inl e
    · exact Or.inr e
    · right; rw [← e, C.zz_smul]
    · exact Or.inl (MulAction.injective z e)
  rw [← card_labels, ← Nat.card_eq_fintype_card]
  refine card_le_of_fibres f _ hmem fun w₀ ↦ ⟨fun w ↦ ⟨w.1.1 + w₀.1, hl _ _ w.2⟩, ?_⟩
  rintro ⟨⟨w, b⟩, hw⟩ ⟨⟨t, d⟩, ht⟩ e
  have e1 : w = t := add_right_cancel (Subtype.ext_iff.1 e)
  subst e1
  have e2 : f (w, b) = f (w, d) := hw.trans ht.symm
  have e3 : b = d := by
    cases b <;> cases d <;> simp only [f, ite_true, ite_false, Bool.false_eq_true] at e2 ⊢
    · exact (hzy w e2.symm).elim
    · exact (hzy w e2).elim
  subst e3; rfl

/-- If `z` moves `x`, that orbit has at least 32 points. -/
theorem orbit_ge (C : Config z h c s) [Finite Ω] {x : Ω} (hx : z • x ≠ x) : 32 ≤ (MulAction.orbit C.H x).ncard := by
  have h1 := C.orbit_mul hx
  have h2 := Nat.mul_le_mul_right (MulAction.orbit C.H x).ncard (card_isotropic (C.L x) (C.isotropic hx))
  omega

/-- On fewer than 96 points an element of order three normalising the subgroup keeps each orbit moved by `z`. -/
theorem keeps_orbit (C : Config z h c s) [Finite Ω] (hΩ : Nat.card Ω < 96) {x : Ω} (hx : z • x ≠ x) {n : G}
    (n3 : n * n * n = 1) (hn : ∀ g ∈ C.H, n * g * n⁻¹ ∈ C.H) : ∃ g ∈ C.H, n • x = g • x := by
  by_contra hno
  have move : ∀ g : G, z • g • x ≠ g • x := fun g e ↦ hx (by
    rw [← C.z_smul_comm] at e; exact MulAction.injective g e)
  have hni : n⁻¹ = n * n := inv_eq_of_mul_eq_one_left n3
  have d1 : Disjoint (MulAction.orbit C.H x) (MulAction.orbit C.H (n • x)) := by
    refine (MulAction.orbit.eq_or_disjoint x (n • x)).resolve_left fun e ↦ hno ?_
    obtain ⟨g, hg⟩ := MulAction.orbit_eq_iff.1 e.symm
    exact ⟨g, g.2, hg.symm⟩
  have d2 : Disjoint (MulAction.orbit C.H x) (MulAction.orbit C.H ((n * n) • x)) := by
    refine (MulAction.orbit.eq_or_disjoint x ((n * n) • x)).resolve_left fun e ↦ hno ?_
    obtain ⟨g, hg⟩ := MulAction.orbit_eq_iff.1 e
    change g.1 • (n * n) • x = x at hg
    refine ⟨n * g.1 * n⁻¹, hn _ g.2, ?_⟩
    rw [hni, mul_smul, mul_smul, hg]
  have d3 : Disjoint (MulAction.orbit C.H (n • x)) (MulAction.orbit C.H ((n * n) • x)) := by
    refine (MulAction.orbit.eq_or_disjoint (n • x) ((n * n) • x)).resolve_left fun e ↦ hno ?_
    obtain ⟨g, hg⟩ := MulAction.orbit_eq_iff.1 e.symm
    change g.1 • n • x = (n * n) • x at hg
    refine ⟨n * (n * g.1 * n⁻¹) * n⁻¹, hn _ (hn _ g.2), ?_⟩
    have : n * (n * g.1 * n⁻¹) * n⁻¹ = n * n * (g.1 * n) := by
      have : n⁻¹ * n⁻¹ = n := by rw [← mul_inv_rev, ← hni, inv_inv]
      calc _ = n * n * g.1 * (n⁻¹ * n⁻¹) := by group
        _ = _ := by rw [this, mul_assoc]
    rw [this, mul_smul, mul_smul g.1, hg, smul_smul, show n * n * (n * n) = n * n * n * n by group, n3, one_mul]
  have c1 := C.orbit_ge hx
  have c2 := C.orbit_ge (move n)
  have c3 := C.orbit_ge (move (n * n))
  have u1 := Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _)
  have u2 := Set.ncard_union_eq (d2.union_left d3) (Set.toFinite _) (Set.toFinite _)
  have u3 := Set.ncard_le_ncard (Set.subset_univ
    (MulAction.orbit C.H x ∪ MulAction.orbit C.H (n • x) ∪ MulAction.orbit C.H ((n * n) • x))) (Set.toFinite _)
  rw [Set.ncard_univ] at u3
  omega

/-- Such an element keeps `L`. -/
theorem keeps_L (C : Config z h c s) [Finite Ω] (hΩ : Nat.card Ω < 96) {x : Ω} (hx : z • x ≠ x) {n : G}
    (n3 : n * n * n = 1) (σ : X × X → X × X) (hσ : ∀ w, n * h w = h (σ w) * n ∨ n * h w = z * (h (σ w) * n))
    {w : X × X} (hw : w ∈ C.L x) : σ w ∈ C.L x := by
  have hn : ∀ g ∈ C.H, n * g * n⁻¹ ∈ C.H := by
    rintro _ ⟨w, rfl | rfl⟩ <;> refine ⟨σ w, ?_⟩ <;> rcases hσ w with e | e
    · left; rw [e]; group
    · right; rw [e]; group
    · right; rw [← mul_assoc, ← C.zcomm, mul_assoc z, e]; group
    · left; rw [← mul_assoc, ← C.zcomm, mul_assoc z, e, ← mul_assoc, C.zz]; group
  obtain ⟨g, ⟨t, hg⟩, hgx⟩ := C.keeps_orbit hΩ hx n3 hn
  -- `h (σ w)` fixes `n • x` up to sign
  have e1 : h (σ w) • n • x = n • x ∨ h (σ w) • n • x = z • n • x := by
    rw [C.mem_L] at hw
    have e0 : h (σ w) * n = n * h w ∨ h (σ w) * n = z * (n * h w) := by
      rcases hσ w with e | e
      · exact Or.inl e.symm
      · right; rw [e, ← mul_assoc, C.zz, one_mul]
    rw [smul_smul]
    rcases e0 with e | e <;> rcases hw with hw | hw <;>
      simp only [e, mul_smul, hw, C.z_smul_comm, C.zz_smul, true_or, or_true]
  -- so it fixes `h t • x` up to sign
  have e2 : h (σ w) • h t • x = h t • x ∨ h (σ w) • h t • x = z • h t • x := by
    rw [hgx] at e1
    rcases hg with rfl | rfl
    · exact e1
    · simp only [mul_smul, C.z_smul_comm] at e1
      rcases e1 with e | e
      · exact Or.inl (MulAction.injective z e)
      · exact Or.inr (MulAction.injective z e)
  -- and commuting up to sign brings this back to `x`
  have e3 : h t * h (σ w) = h (σ w) * h t ∨ h t * h (σ w) = z * (h (σ w) * h t) := by
    rcases C.mul t (σ w) with e | e <;> rcases C.mul (σ w) t with e' | e' <;> rw [add_comm] at e' <;> rw [e, e']
    · exact Or.inl rfl
    · right; rw [← mul_assoc, C.zz, one_mul]
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [C.mem_L]
  have e4 : h t • h (σ w) • x = h t • x ∨ h t • h (σ w) • x = h t • z • x := by
    rw [smul_smul, C.z_smul_comm]
    rcases e3 with e | e <;> rcases e2 with e' | e' <;> simp only [e, mul_smul, e', C.zz_smul, true_or, or_true]
  exact e4.imp (fun e ↦ MulAction.injective _ e) (fun e ↦ MulAction.injective _ e)

/-- A plane containing neither `u` nor `v` orthogonally: its rotation fixes `u` and moves `v`. -/
theorem exists_plane : ∀ u v : X, v ≠ 0 → v ≠ u → br u v = 0 → ∃ p q, br p q = 1 ∧ br u p = 0 ∧ br u q = 0 ∧ br v p = 1 := by
  decide +kernel

theorem B_rot (u v p q : X) (hp : br u p = 0) (hq : br u q = 0) (hv : br v p = 1) (huv : br u v = 0) :
    B (u + v, u) (rot p q u, rot p q v) = 1 := by
  have h1 : rot p q u = u := by rw [rot, hp, hq, zero_smul, zero_smul, add_zero, add_zero]
  have h2 : ∀ y, br y (rot p q v) = br y v + br v q * (br y p + br y q) + br y p := by
    intro y; simp only [rot, br_add_right, br_smul_right, hv]; ring
  simp only [B, h1]
  rw [br_comm (rot p q v), h2, br_self, br_add_left, br_add_left, br_add_left, hp, hq, hv, huv, br_self]
  generalize br v q = a; revert a; decide

/-- **The bound.** On fewer than 96 points `z` acts trivially. -/
theorem fixed (C : Config z h c s) [Finite Ω] (hΩ : Nat.card Ω < 96) (x : Ω) : z • x = x := by
  by_contra hx
  have hc : ∀ {u v}, (u, v) ∈ C.L x → (u + v, u) ∈ C.L x := fun hw ↦
    C.keeps_L hΩ hx C.c3 (fun w ↦ (w.1 + w.2, w.1)) (fun w ↦ C.ch w.1 w.2) hw
  have hs : ∀ {p q u v}, br p q = 1 → (u, v) ∈ C.L x → (rot p q u, rot p q v) ∈ C.L x := fun hpq hw ↦
    C.keeps_L hΩ hx (C.s3 _ _ hpq) (fun w ↦ (rot _ _ w.1, rot _ _ w.2)) (fun w ↦ C.sh _ _ hpq w.1 w.2) hw
  have main : ∀ {u v}, (u, v) ∈ C.L x → v ≠ 0 → v ≠ u → False := by
    intro u v hw h0 h1
    have huv : br u v = 0 := by
      have := C.isotropic hx _ (hc hw) _ hw
      simp only [B, br_add_right, br_self] at this
      simpa [br_comm] using this
    obtain ⟨p, q, hpq, hp, hq, hv⟩ := exists_plane u v h0 h1 huv
    have := C.isotropic hx _ (hc hw) _ (hs hpq hw)
    rw [B_rot u v p q hp hq hv huv] at this
    exact one_ne_zero this
  -- `L` is not zero, as the orbit would have 512 points
  have hL : ∃ w ∈ C.L x, w ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun e ↦ ?_
    have h1 := C.orbit_mul hx
    rw [e, Nat.card_unique, one_mul] at h1
    have h2 := Set.ncard_le_ncard (Set.subset_univ (MulAction.orbit C.H x)) (Set.toFinite _)
    rw [Set.ncard_univ] at h2
    omega
  obtain ⟨⟨u, v⟩, hw, hne⟩ := hL
  by_cases h0 : v = 0
  · subst h0
    have hu : u ≠ 0 := fun e ↦ hne (by rw [e]; rfl)
    have := hc (hc hw)
    rw [add_zero, add_self] at this
    exact main this hu hu
  by_cases h1 : v = u
  · subst h1
    have := hc hw
    rw [add_self] at this
    exact main this h0 h0
  exact main hw h0 h1

end Config

end TwoValued.Counter
