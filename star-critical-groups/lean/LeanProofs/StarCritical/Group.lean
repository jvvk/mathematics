/-
# Arithmetical structures and critical groups; the star

The critical group of `(d, r)` on a graph `G` is `ker(rᵀ) / im(diag d - A)`. For the star with
leaf entries `D i` and centre value `L` of `r` we prove `|K| · L² = ∏ D i`, and that a cyclic `K`
leaves no prime dividing four entries.
-/
import Mathlib

namespace StarCritical
open Finset

section Defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `(d, r)` is an arithmetical structure on `G`: positive integer vectors with
`(diag d - A) r = 0` and `r` primitive. -/
structure IsArith (d r : V → ℕ) : Prop where
  dpos : ∀ v, 0 < d v
  rpos : ∀ v, 0 < r v
  eq : ∀ v, d v * r v = ∑ w ∈ G.neighborFinset v, r w
  prim : univ.gcd r = 1

/-- `diag d - A`. -/
def lap (d : V → ℕ) : Matrix V V ℤ := Matrix.diagonal (fun v => (d v : ℤ)) - G.adjMatrix ℤ

/-- `x ↦ rᵀ x`. -/
def rho (r : V → ℕ) : (V → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ v, (r v : ℤ) * x v
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
                      exact sum_congr rfl fun _ _ => by ring

/-- The critical group `ker(rᵀ) / im(diag d - A)`. -/
abbrev CriticalGroup (d r : V → ℕ) : Type _ :=
  ↥(LinearMap.ker (rho r)) ⧸
    (LinearMap.range (lap G d).mulVecLin).submoduleOf (LinearMap.ker (rho r))

theorem lap_apply (d : V → ℕ) (w : V → ℤ) (v : V) :
    (lap G d).mulVecLin w v = d v * w v - ∑ u ∈ G.neighborFinset v, w u := by
  simp [lap, Matrix.mulVec_diagonal]

theorem bezout {V : Type*} [DecidableEq V] (r : V → ℕ) (s : Finset V) :
    ∃ u : V → ℤ, ∑ v ∈ s, (r v : ℤ) * u v = (s.gcd r : ℕ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨fun v => if v = b then Nat.gcdA (r b) (s.gcd r) else Nat.gcdB (r b) (s.gcd r) * u v, ?_⟩
    rw [sum_insert hb, gcd_insert]
    have : ∑ v ∈ s, (r v : ℤ) * (if v = b then Nat.gcdA (r b) (s.gcd r)
        else Nat.gcdB (r b) (s.gcd r) * u v) = Nat.gcdB (r b) (s.gcd r) * (s.gcd r : ℕ) := by
      rw [← hu, mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [ite_eq_right (by rintro rfl; exact hb hv)]; ring
    rw [this]
    simp only [ite_true]
    change _ = ((Nat.gcd (r b) (s.gcd r) : ℕ) : ℤ)
    rw [Nat.gcd_eq_gcd_ab]; ring

end Defs

/-- The star with `n` leaves; the centre is `none`. -/
abbrev Star (n : ℕ) : SimpleGraph (Option (Fin n)) := SimpleGraph.starGraph none

variable {n : ℕ}

theorem star_nbr_none : (Star n).neighborFinset none = univ.map Function.Embedding.some := by
  ext v; cases v <;> simp

theorem star_nbr_some (i : Fin n) : (Star n).neighborFinset (some i) = {none} := by
  ext v; cases v <;> simp

/-- Star data: leaves `D, r`, centre `D₀, L`. -/
structure SD (D r : Fin n → ℕ) (D₀ L : ℕ) : Prop where
  Dpos : ∀ i, 0 < D i
  D0pos : 0 < D₀
  Lpos : 0 < L
  eq : ∀ i, D i * r i = L
  sum : D₀ * L = ∑ i, r i
  prim : univ.gcd r = 1

def el {α : Type*} (c : α) (f : Fin n → α) (v : Option (Fin n)) : α := v.elim c f

@[simp] theorem el_none {α : Type*} (c : α) (f : Fin n → α) : el c f none = c := rfl
@[simp] theorem el_some {α : Type*} (c : α) (f : Fin n → α) (i) : el c f (some i) = f i := rfl

theorem el_eta {α : Type*} (f : Option (Fin n) → α) : el (f none) (fun i => f (some i)) = f := by
  funext v; cases v <;> rfl

theorem isArith_iff {D r : Fin n → ℕ} {D₀ L : ℕ} (hn : 0 < n) :
    IsArith (Star n) (el D₀ D) (el L r) ↔ SD D r D₀ L := by
  constructor
  · intro h
    have eq : ∀ i, D i * r i = L := fun i => by
      have := h.eq (some i); rw [star_nbr_some] at this; simpa using this
    refine ⟨fun i => h.dpos (some i), h.dpos none, h.rpos none, eq, ?_, ?_⟩
    · have := h.eq none; rw [star_nbr_none, sum_map] at this; simpa using this
    · refine Nat.dvd_one.mp (h.prim ▸ dvd_gcd fun v _ => ?_)
      cases v with
      | none => rw [el_none, ← eq ⟨0, hn⟩]; exact (gcd_dvd (mem_univ _)).mul_left _
      | some i => exact gcd_dvd (mem_univ i)
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · cases v; exacts [h.D0pos, h.Dpos _]
    · cases v with
      | none => exact h.Lpos
      | some i =>
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have h1 := h.eq i
        have h2 := h.Lpos
        rw [el_some] at h0
        rw [h0, mul_zero] at h1
        omega
    · cases v with
      | none => rw [star_nbr_none, sum_map]; simpa using h.sum
      | some i => rw [star_nbr_some]; simpa using h.eq i
    · refine Nat.dvd_one.mp (h.prim ▸ dvd_gcd fun i _ => ?_)
      exact gcd_dvd (f := el L r) (mem_univ (some i))

namespace SD
variable {D r : Fin n → ℕ} {D₀ L : ℕ}

theorem rho_eq (x : Option (Fin n) → ℤ) :
    rho (el L r) x = L * x none + ∑ i, (r i : ℤ) * x (some i) := by
  simp [rho, Fintype.sum_option]

theorem lap_some (w : Option (Fin n) → ℤ) (i : Fin n) :
    (lap (Star n) (el D₀ D)).mulVecLin w (some i) = D i * w (some i) - w none := by
  rw [lap_apply, star_nbr_some]; simp

theorem lap_none (w : Option (Fin n) → ℤ) :
    (lap (Star n) (el D₀ D)).mulVecLin w none = D₀ * w none - ∑ i, w (some i) := by
  rw [lap_apply, star_nbr_none, sum_map]; simp

/-- Membership in the image, for `x` with `rᵀ x = 0`. -/
theorem mem_range_iff (h : SD D r D₀ L) {x : Option (Fin n) → ℤ} (hx : rho (el L r) x = 0) :
    x ∈ LinearMap.range (lap (Star n) (el D₀ D)).mulVecLin ↔
      ∃ t : ℤ, ∀ i, (D i : ℤ) ∣ x (some i) + t := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w none, fun i => ⟨w (some i), by rw [lap_some]; ring⟩⟩
  · rintro ⟨t, ht⟩
    choose w hw using ht
    refine ⟨el t w, ?_⟩
    funext v
    cases v with
    | some i => rw [lap_some]; simp only [el_some, el_none]; linarith [hw i]
    | none =>
      rw [lap_none]; simp only [el_some, el_none]
      rw [rho_eq] at hx
      have e : ∀ i, (r i : ℤ) * x (some i) = L * w i - r i * t := fun i => by
        have : ((D i : ℤ)) * r i = L := by exact_mod_cast h.eq i
        rw [← this]; linear_combination (r i : ℤ) * hw i
      rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum, ← sum_mul] at hx
      have s : (D₀ : ℤ) * L = ∑ i, (r i : ℤ) := by exact_mod_cast h.sum
      rw [← s] at hx
      have L' : (L : ℤ) ≠ 0 := by exact_mod_cast h.Lpos.ne'
      refine mul_left_cancel₀ L' ?_
      linear_combination -hx

/-- **The order**: `|K| · L² = ∏ D i`. -/
theorem card (h : SD D r D₀ L) :
    Nat.card (CriticalGroup (Star n) (el D₀ D) (el L r)) * L ^ 2 = ∏ i, D i := by
  have : ∀ i, NeZero (D i) := fun i => ⟨(h.Dpos i).ne'⟩
  have : NeZero L := ⟨h.Lpos.ne'⟩
  let H := (i : Fin n) → ZMod (D i)
  -- `χ (x) = ∑ r i x i` mod `L`
  let g : (i : Fin n) → ZMod (D i) →+ ZMod L := fun i =>
    ZMod.lift (D i) ⟨(AddMonoidHom.mulLeft ((r i : ℕ) : ZMod L)).comp (Int.castAddHom (ZMod L)), by
      simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
      have := h.eq i
      rw [Int.cast_natCast, ← Nat.cast_mul, mul_comm, this, ZMod.natCast_self]⟩
  let χ : H →+ ZMod L := ∑ i, (g i).comp (Pi.evalAddMonoidHom (fun i => ZMod (D i)) i)
  have χval : ∀ x : Fin n → ℤ, χ (fun i => (x i : ZMod (D i))) = ((∑ i, (r i : ℤ) * x i : ℤ) : ZMod L) := by
    intro x
    simp only [χ, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    change (ZMod.lift (D i) _) ((x i : ℤ) : ZMod (D i)) = _
    rw [ZMod.lift_coe]
    simp
  have lift : ∀ y : H, ∃ x : Fin n → ℤ, (fun i => (x i : ZMod (D i))) = y := fun y => by
    choose x hx using fun i => ZMod.intCast_surjective (y i)
    exact ⟨x, funext hx⟩
  have χsurj : Function.Surjective χ := by
    intro z
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨u, hu⟩ := bezout r univ
    refine ⟨fun i => ((m * u i : ℤ) : ZMod (D i)), ?_⟩
    rw [χval, show ∑ i, (r i : ℤ) * (m * u i) = m * ∑ i, (r i : ℤ) * u i by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, hu, h.prim]
    simp
  have one_mem : χ 1 = 0 := by
    have := χval 1
    simp only [Pi.one_apply, Int.cast_one, mul_one] at this
    change χ (fun _ => 1) = 0
    rw [this, ← Nat.cast_sum, ← h.sum]; simp
  have ord : addOrderOf (1 : H) = L := by
    refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ?_) ?_
    · funext i
      simp only [Pi.smul_apply, Pi.one_apply, nsmul_eq_mul, mul_one, Pi.zero_apply]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨r i, (h.eq i).symm⟩
    · have hk := addOrderOf_nsmul_eq_zero (1 : H)
      set k := addOrderOf (1 : H)
      have : ∀ i, L ∣ k * r i := fun i => by
        have := congrFun hk i
        simp only [Pi.smul_apply, Pi.one_apply, nsmul_eq_mul, mul_one, Pi.zero_apply] at this
        rw [← h.eq i]
        exact Nat.mul_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).mp this) _
      have h2 := dvd_gcd (s := univ) (f := fun i => k * r i) fun i _ => this i
      rw [Finset.gcd_mul_left, h.prim] at h2
      simpa using h2
  let Z := AddSubgroup.zmultiples (1 : H)
  let χ' : H ⧸ Z →+ ZMod L := QuotientAddGroup.lift Z χ (by
    intro y hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [AddMonoidHom.mem_ker, map_zsmul, one_mem, smul_zero])
  have χ'surj : Function.Surjective χ' := fun z => by
    obtain ⟨y, hy⟩ := χsurj z; exact ⟨QuotientAddGroup.mk y, hy⟩
  -- the comparison map
  let Q : (Option (Fin n) → ℤ) →+ H :=
    { toFun := fun x i => (x (some i) : ZMod (D i))
      map_zero' := by funext i; exact Int.cast_zero
      map_add' := fun x y => by funext i; exact Int.cast_add _ _ }
  let θ : ↥(LinearMap.ker (rho (el L r))) →+ H ⧸ Z :=
    ((QuotientAddGroup.mk' Z).comp Q).comp (LinearMap.ker (rho (el L r))).subtype.toAddMonoidHom
  have θapp : ∀ x, θ x = QuotientAddGroup.mk (Q x.1) := fun _ => rfl
  have kerθ : θ.ker = ((LinearMap.range (lap (Star n) (el D₀ D)).mulVecLin).submoduleOf
      (LinearMap.ker (rho (el L r)))).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, θapp, QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply, h.mem_range_iff (LinearMap.mem_ker.mp x.2),
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, fun i => ?_⟩
      have := congrFun hk i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change k • (1 : ZMod (D i)) = ((x.1 (some i) : ℤ) : ZMod (D i)) at this
      rw [zsmul_one] at this
      push_cast; rw [← this]; ring
    · rintro ⟨t, ht⟩
      refine ⟨-t, funext fun i => ?_⟩
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (ht i)
      push_cast at this
      change (-t) • (1 : ZMod (D i)) = ((x.1 (some i) : ℤ) : ZMod (D i))
      rw [zsmul_one]
      push_cast
      exact (eq_neg_of_add_eq_zero_left this).symm
  have rangeθ : θ.range = χ'.ker := by
    ext y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := lift y
    rw [AddMonoidHom.mem_ker]
    change _ ↔ χ _ = 0
    rw [χval, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨z, hz⟩
      rw [θapp] at hz
      have h1 : χ (Q z.1) = χ (fun i => (x i : ZMod (D i))) := congrArg χ' hz
      rw [χval, show Q z.1 = fun i => ((z.1 (some i) : ℤ) : ZMod (D i)) from rfl, χval] at h1
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
      have h3 := LinearMap.mem_ker.mp z.2
      rw [rho_eq] at h3
      have h4 : (L : ℤ) ∣ ∑ i, (r i : ℤ) * z.1 (some i) :=
        ⟨-z.1 none, by linear_combination h3⟩
      simpa using dvd_add h2 h4
    · rintro ⟨m, hm⟩
      refine ⟨⟨el (-m) x, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
      rw [rho_eq]; simp only [el_none, el_some]; rw [hm]; ring
  have c1 : Nat.card (CriticalGroup (Star n) (el D₀ D) (el L r)) = Nat.card χ'.ker := by
    rw [← rangeθ]
    refine Nat.card_congr (Equiv.trans ?_ (QuotientAddGroup.quotientKerEquivRange θ).toEquiv)
    exact Quotient.congr (Equiv.refl _) fun x y => by
      change (Submodule.quotientRel _).r x y ↔ (QuotientAddGroup.leftRel θ.ker).r x y
      rw [kerθ]; rfl
  have c2 : Nat.card (H ⧸ Z) = L * Nat.card χ'.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup χ'.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective χ' χ'surj).toEquiv, Nat.card_zmod]
  have c3 : Nat.card H = Nat.card (H ⧸ Z) * L := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Z, Nat.card_zmultiples, ord]
  have c4 : Nat.card H = ∏ i, D i := by simp [H]
  rw [← c4, c3, c2, c1]; ring

/-- A cyclic critical group: no prime divides four leaf entries. -/
theorem noFour (h : SD D r D₀ L) [hc : IsAddCyclic (CriticalGroup (Star n) (el D₀ D) (el L r))]
    {p : ℕ} (hp : p.Prime) (e : Fin 4 → Fin n) (he : Function.Injective e)
    (hd : ∀ j, p ∣ D (e j)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (Option (Fin n) → ℤ) →+ (Fin 3 → ZMod p) :=
    { toFun := fun x j => (x (some (e j.castSucc)) : ZMod p) - (x (some (e (Fin.last 3))) : ZMod p)
      map_zero' := by funext j; simp
      map_add' := fun x y => by funext j; simp; ring }
  have f0 : ∀ w, f ((lap (Star n) (el D₀ D)).mulVecLin w) = 0 := by
    intro w; funext j
    have z : ∀ j, ((D (e j) : ℤ) : ZMod p) = 0 := fun j => by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (hd j)
    change (((lap (Star n) (el D₀ D)).mulVecLin w (some (e j.castSucc)) : ℤ) : ZMod p) -
      (((lap (Star n) (el D₀ D)).mulVecLin w (some (e (Fin.last 3))) : ℤ) : ZMod p) = 0
    rw [lap_some, lap_some, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul, z, z]; ring
  obtain ⟨u, hu⟩ := bezout r univ
  rw [h.prim] at hu
  let b : Option (Fin n) → ℤ := el 0 u
  have hb : rho (el L r) b = 1 := by rw [rho_eq]; simpa [b] using hu
  obtain ⟨γ, hγ⟩ := hc.exists_generator
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  have span : ∀ x, ∃ s t : ZMod p, f x = s • f b + t • f c.1 := by
    intro x
    have hx : x - rho (el L r) x • b ∈ LinearMap.ker (rho (el L r)) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hb]; simp
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ (Submodule.Quotient.mk ⟨_, hx⟩))
    rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, Submodule.submoduleOf,
      Submodule.mem_comap] at hk
    obtain ⟨w, hw⟩ := hk
    have := f0 w
    rw [hw] at this
    simp only [Submodule.subtype_apply, AddSubgroupClass.coe_sub, Submodule.coe_smul, map_sub,
      map_zsmul] at this
    refine ⟨((rho (el L r) x : ℤ) : ZMod p), (k : ZMod p), ?_⟩
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    have h2 := sub_eq_zero.mp this
    rw [← h2]; abel
  have surj : Function.Surjective f := by
    intro y
    choose y' hy' using fun j => ZMod.intCast_surjective (y j)
    refine ⟨el 0 fun i => ∑ j : Fin 3, if i = e j.castSucc then y' j else 0, funext fun j => ?_⟩
    change (((∑ l : Fin 3, if e j.castSucc = e l.castSucc then y' l else 0 : ℤ)) : ZMod p) -
      (((∑ l : Fin 3, if e (Fin.last 3) = e l.castSucc then y' l else 0 : ℤ)) : ZMod p) = y j
    have h1 : ∀ l : Fin 3, (e j.castSucc = e l.castSucc) ↔ (j = l) := fun l =>
      ⟨fun h => Fin.castSucc_injective _ (he h), fun h => by rw [h]⟩
    have h2 : ∀ l : Fin 3, ¬ (e (Fin.last 3) = e l.castSucc) := fun l h =>
      (Fin.castSucc_lt_last l).ne' (he h)
    simp only [h1, h2, ite_false, sum_const_zero, sum_ite_eq, mem_univ, ite_true, hy']
    simp
  have sg : Function.Surjective fun q : ZMod p × ZMod p => q.1 • f b + q.2 • f c.1 := by
    intro y
    obtain ⟨x, rfl⟩ := surj y
    obtain ⟨s, t, hst⟩ := span x
    exact ⟨(s, t), hst.symm⟩
  have := Fintype.card_le_of_surjective _ sg
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin] at this
  have := hp.two_le
  nlinarith [Nat.mul_le_mul this this]

end SD
end StarCritical
