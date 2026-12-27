import LeanProofs.CubeTiling.Groups
import LeanProofs.CubeTiling.Tiling

/-!
# Changing the partners of the leaves `y i`

`cj opp π` is the pairing carried along by the permutation `π`. If `π` moves only leaves `y i` then
the positions of all other cells do not change. Also: two rollings of one tree differ by a linear map.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {ι : Type} [DecidableEq ι]

/-- The pairing carried along by a permutation. -/
def cj (opp : V → V) (π : Equiv.Perm V) (v : V) : V := π (opp (π.symm v))

theorem cj_pairing {opp : V → V} (h : IsPairing opp) (π : Equiv.Perm V) : IsPairing (cj opp π) where
  invol v := by simp [cj, h.invol]
  ne v e := h.ne (π.symm v) (π.injective (by simpa [cj] using e))

theorem cj_frame {opp : V → V} {u : V} {f : V → ι → ℤ} (hf : IsFrame opp u f) {π : Equiv.Perm V}
    (hu : π u = u) : IsFrame (cj opp π) u (f ∘ π.symm) := by
  have hu' : π.symm u = u := by rw [Equiv.symm_apply_eq, hu]
  have h1 : ∀ v, v ≠ u → π.symm v ≠ u := fun v h e => h (by rw [Equiv.symm_apply_eq, hu] at e; exact e)
  have h2 : ∀ v, v ≠ cj opp π u → π.symm v ≠ opp u := fun v h e => h (by
    rw [Equiv.symm_apply_eq] at e; rw [e, cj, hu'])
  refine ⟨by simp [hu', hf.self], fun v => by simp [cj, hf.neg], fun v a b => hf.axis _ (h1 v a) (h2 v b),
    fun v w a b h => π.symm.injective (hf.inj _ _ (h1 v a) (h2 v b) h)⟩

theorem turn_cj {opp : V → V} {u v : V} {f : V → ι → ℤ} {π : Equiv.Perm V} (hu : π u = u)
    (hv : π v = v) : turn (cj opp π) (f ∘ π.symm) u v = turn opp f u v ∘ π.symm := by
  have hu' : π.symm u = u := by rw [Equiv.symm_apply_eq, hu]
  have hv' : π.symm v = v := by rw [Equiv.symm_apply_eq, hv]
  funext w
  have h1 : (w = u) = (π.symm w = u) := by rw [Equiv.symm_apply_eq, hu]
  have h2 : (w = cj opp π u) = (π.symm w = opp u) := by rw [Equiv.symm_apply_eq, cj, hu']
  have h3 : (w = v) = (π.symm w = v) := by rw [Equiv.symm_apply_eq, hv]
  have h4 : (w = cj opp π v) = (π.symm w = opp v) := by rw [Equiv.symm_apply_eq, cj, hv']
  simp only [turn, Function.comp, h1, h2, h3, h4, hv']

/-- Positions do not change when the permutation moves only vertices without children. -/
theorem exists_swapped {p : V → Option V} {o : V} (H : RT p o) {opp : V → V} (hopp : IsPairing opp)
    (R : Rolling opp (gr p) ι) (h0 : R.pos o = 0) {π : Equiv.Perm V}
    (hπ : ∀ v u, p v = some u → π u = u) (ho : π o = o) (hL : Legal (cj opp π) (gr p)) :
    ∃ R' : Rolling (cj opp π) (gr p) ι, R'.pos o = 0 ∧ ∀ v, π v = v → R'.pos v = R.pos v := by
  obtain ⟨R', h1, h2⟩ := exists_rolling (cj_pairing hopp π) hL o _ (cj_frame (R.frame o) ho)
  have key : ∀ v, π v = v → R'.face v = R.face v ∘ π.symm ∧ R'.pos v = R.pos v := by
    refine H.induct (P := fun v => π v = v → R'.face v = R.face v ∘ π.symm ∧ R'.pos v = R.pos v)
      (fun _ => ⟨h1, by rw [h2, h0]⟩) ?_
    intro v u h ih hv
    have hu := hπ v u h
    obtain ⟨g1, g2⟩ := ih hu
    have hadj := H.adj.2 (Or.inr h)
    have hv' : π.symm v = v := by rw [Equiv.symm_apply_eq, hv]
    refine ⟨?_, ?_⟩
    · rw [R'.roll u v hadj, R.roll u v hadj, g1, turn_cj hu hv]
    · rw [R'.step u v hadj, R.step u v hadj, g1, g2]; simp [hv']
  exact ⟨R', h2, fun v hv => (key v hv).2⟩

/-- Two frames at the same facet differ by a linear map. -/
theorem frame_map {opp : V → V} {u : V} {f f' : V → ι → ℤ} [Fintype ι] (hf : IsFrame opp u f)
    (hf' : IsFrame opp u f') : ∃ B : (ι → ℤ) →+ (ι → ℤ), ∀ v, B (f' v) = f v := by
  let g : ι → ι → ℤ := fun j => if h : ∃ v, f' v = Pi.single j 1 then f h.choose else 0
  let B : (ι → ℤ) →+ (ι → ℤ) :=
    { toFun := fun x => ∑ j, x j • g j
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib] }
  have hB : ∀ j (s : ℤ), B (Pi.single j s) = s • g j := by
    intro j s
    change ∑ i, (Pi.single j s : ι → ℤ) i • g i = _
    rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp),
      Pi.single_eq_same]
  have hou : f' (opp u) = 0 := by rw [hf'.neg, hf'.self, neg_zero]
  have hou2 : f (opp u) = 0 := by rw [hf.neg, hf.self, neg_zero]
  have key : ∀ v j, f' v = Pi.single j 1 → g j = f v := by
    intro v j h
    have h' : ∃ v, f' v = Pi.single j 1 := ⟨v, h⟩
    have ne : ∀ w, f' w = Pi.single j 1 → w ≠ u ∧ w ≠ opp u := fun w hw => by
      have : (Pi.single j 1 : ι → ℤ) ≠ 0 := by simp
      constructor <;> rintro rfl
      · rw [hf'.self] at hw; exact this hw.symm
      · rw [hou] at hw; exact this hw.symm
    have e : h'.choose = v := hf'.inj _ _ (ne _ h'.choose_spec).1 (ne _ h'.choose_spec).2
      (h'.choose_spec.trans h.symm)
    simp only [g]; rw [dif_pos h', e]
  refine ⟨B, fun v => ?_⟩
  by_cases h1 : v = u
  · rw [h1, hf'.self, hf.self, map_zero]
  by_cases h2 : v = opp u
  · rw [h2, hou, hou2, map_zero]
  obtain ⟨j, s, hs, h⟩ := hf'.axis v h1 h2
  rw [h, hB]
  rcases hs with rfl | rfl
  · rw [one_smul, key v j h]
  · have := key (opp v) j (by rw [hf'.neg, h, Pi.single_neg, neg_neg])
    rw [this, hf.neg]; simp

/-- Two rollings of one tree have the same labellings. -/
theorem slotOnce_transfer [Fintype ι] {p : V → Option V} {o : V} (H : RT p o) {opp : V → V}
    (R R' : Rolling opp (gr p) ι) {M : ℕ}
    (h : ∃ (c : ZMod M) (φ : (ι → ℤ) →+ ZMod M), SlotOnce fun v => c + φ (R.pos v)) :
    ∃ (c : ZMod M) (φ : (ι → ℤ) →+ ZMod M), SlotOnce fun v => c + φ (R'.pos v) := by
  obtain ⟨c, φ, h⟩ := h
  obtain ⟨B, hB⟩ := frame_map (R.frame o) (R'.frame o)
  have key : ∀ v, (∀ w, B (R'.face v w) = R.face v w) ∧
      B (R'.pos v) - R.pos v = B (R'.pos o) - R.pos o := by
    refine H.induct (P := fun v => (∀ w, B (R'.face v w) = R.face v w) ∧
      B (R'.pos v) - R.pos v = B (R'.pos o) - R.pos o) ⟨hB, rfl⟩ ?_
    rintro v u h ⟨h1, h2⟩
    have hadj := H.adj.2 (Or.inr h)
    refine ⟨fun w => ?_, ?_⟩
    · rw [R'.roll u v hadj, R.roll u v hadj]
      unfold turn
      split_ifs <;> simp [h1]
    · rw [R'.step u v hadj, R.step u v hadj, map_add, h1, ← h2]; abel
  refine ⟨c - φ (B (R'.pos o) - R.pos o), φ.comp B, ?_⟩
  convert h using 2 with v
  have := (key v).2
  rw [AddMonoidHom.comp_apply, ← this, map_sub]; abel

end CubeTiling
