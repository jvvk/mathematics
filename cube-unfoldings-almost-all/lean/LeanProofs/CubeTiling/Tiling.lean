import LeanProofs.CubeTiling.Geometry

set_option linter.unusedSectionVars false

/-!
# From labels to tilings (Lemma 2.3)

`Tiles pos` says that the polycube with cells `pos v + [0,1]^ι` tiles `ℝ^ι` by translates of itself
and of its point reflection: the tiles cover the space and have pairwise disjoint interiors.
-/

namespace CubeTiling

open Pointwise

variable {V ι : Type*} [Fintype ι]

/-- The closed unit cube with lowest corner `p`. -/
def unitCube (p : ι → ℤ) : Set (ι → ℝ) := {y | ∀ i, (p i : ℝ) ≤ y i ∧ y i ≤ p i + 1}

/-- The polycube with the given cells. -/
def body (pos : V → ι → ℤ) : Set (ι → ℝ) := ⋃ v, unitCube (pos v)

/-- The tile `t + P` (for `false`) or `t - P` (for `true`). -/
def tile (P : Set (ι → ℝ)) (a : (ι → ℝ) × Bool) : Set (ι → ℝ) :=
  a.1 +ᵥ (if a.2 then -P else P)

/-- `ℝ^ι` is tiled by translates of the polycube and of its point reflection. -/
def Tiles (pos : V → ι → ℤ) : Prop :=
  ∃ S : Set ((ι → ℝ) × Bool), (⋃ a ∈ S, tile (body pos) a) = Set.univ ∧
    S.Pairwise fun a b => Disjoint (interior (tile (body pos) a)) (interior (tile (body pos) b))

/-- The lattice version: every integer point is covered exactly once by the cells of the tiles
`t + pos` (`false`) and `t - pos` (`true`), `t` running over integer vectors. -/
def LatticeTiles (pos : V → ι → ℤ) : Prop :=
  ∃ S : Set ((ι → ℤ) × Bool), ∀ x : ι → ℤ, ∃! a : ((ι → ℤ) × Bool) × V,
    a.1 ∈ S ∧ x = a.1.1 + (if a.1.2 then - pos a.2 else pos a.2)

/-- `w` takes exactly one value in each slot `{z, -1 - z}`. -/
def SlotOnce {M : ℕ} (w : V → ZMod M) : Prop :=
  ∀ z : ZMod M, ∃! v, w v = z ∨ w v = -1 - z

theorem latticeTiles_of_slotOnce {M : ℕ} (hM : Even M) (pos : V → ι → ℤ) (c : ZMod M)
    (φ : (ι → ℤ) →+ ZMod M) (h : SlotOnce fun v => c + φ (pos v)) : LatticeTiles pos := by
  have hodd : ∀ z : ZMod M, z ≠ -1 - z := by
    intro z hz
    have h2 : (2 : ZMod M) * z + 1 = 0 := by linear_combination hz
    have := congrArg (ZMod.castHom hM.two_dvd (ZMod 2)) h2
    simp only [map_add, map_mul, map_one, map_zero, map_ofNat] at this
    have e : (2 : ZMod 2) = 0 := rfl
    rw [e, zero_mul, zero_add] at this
    exact one_ne_zero this
  by_cases ht : ∃ t, φ t = -1 - 2 * c
  · obtain ⟨t, ht⟩ := ht
    refine ⟨{a | φ a.1 = if a.2 then -1 - 2 * c else 0}, fun x => ?_⟩
    obtain ⟨v, hv, hu⟩ := h (c + φ x)
    rcases hv with hv | hv
    · refine ⟨((x - pos v, false), v), ⟨?_, by simp⟩, ?_⟩
      · have : φ (pos v) = φ x := by simpa using hv
        simp [this]
      · rintro ⟨⟨a, b⟩, u⟩ ⟨ha, hx⟩
        cases b with
        | false =>
          simp only [Set.mem_setOf_eq, Bool.false_eq_true, if_false] at ha hx
          have : u = v := hu u (Or.inl (by simp [hx, ha]))
          subst this
          simp [hx]
        | true =>
          simp only [Set.mem_setOf_eq, if_true] at ha hx
          have e : c + φ (pos u) = -1 - (c + φ x) := by
            rw [hx, map_add, map_neg, ha]; ring
          have : u = v := hu u (Or.inr e)
          subst this
          exact absurd (hv.symm.trans e) (hodd _)
    · refine ⟨((x + pos v, true), v), ⟨?_, by simp⟩, ?_⟩
      · simp only [Set.mem_setOf_eq, if_true, map_add]
        linear_combination hv
      · rintro ⟨⟨a, b⟩, u⟩ ⟨ha, hx⟩
        cases b with
        | false =>
          simp only [Set.mem_setOf_eq, Bool.false_eq_true, if_false] at ha hx
          have e : c + φ (pos u) = c + φ x := by simp [hx, ha]
          have : u = v := hu u (Or.inl e)
          subst this
          exact absurd (e.symm.trans hv) (hodd _)
        | true =>
          simp only [Set.mem_setOf_eq, if_true] at ha hx
          have e : c + φ (pos u) = -1 - (c + φ x) := by
            rw [hx, map_add, map_neg, ha]; ring
          have : u = v := hu u (Or.inr e)
          subst this
          simp [hx]
  · refine ⟨{a | φ a.1 = 0 ∧ a.2 = false}, fun x => ?_⟩
    obtain ⟨v, hv, hu⟩ := h (c + φ x)
    rcases hv with hv | hv
    · refine ⟨((x - pos v, false), v), ⟨?_, by simp⟩, ?_⟩
      · have : φ (pos v) = φ x := by simpa using hv
        simp [this]
      · rintro ⟨⟨a, b⟩, u⟩ ⟨⟨ha, hb⟩, hx⟩
        simp only at hb ha; subst hb
        simp only [Bool.false_eq_true, if_false] at hx
        have : u = v := hu u (Or.inl (by simp [hx, ha]))
        subst this
        simp [hx]
    · refine absurd ⟨x + pos v, ?_⟩ ht
      rw [map_add]; linear_combination hv

/-- A nonempty open set contains a point without integer coordinates. -/
theorem exists_generic {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i, ∀ n : ℤ, y i ≠ n := by
  have hd : Dense (Set.univ.pi fun _ : ι => {x : ℝ | Irrational x}) :=
    dense_pi _ fun _ _ => dense_irrational
  obtain ⟨y, hyU, hy⟩ := hd.inter_open_nonempty U hU hne
  exact ⟨y, hyU, fun i n h => (hy i (Set.mem_univ i)).ne_int n h⟩

theorem mem_unitCube_floor {y : ι → ℝ} (hy : ∀ i, ∀ n : ℤ, y i ≠ n) (p : ι → ℤ) :
    y ∈ unitCube p ↔ p = fun i => ⌊y i⌋ := by
  constructor
  · intro h; funext i
    symm; rw [Int.floor_eq_iff]
    refine ⟨(h i).1, lt_of_le_of_ne (h i).2 ?_⟩
    have := hy i (p i + 1); push_cast at this; exact this
  · rintro rfl i
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- The real translation vector that corresponds to an integer one. A reflected unit cube has its
lowest corner shifted by one in every coordinate. -/
def realShift (a : (ι → ℤ) × Bool) : (ι → ℝ) × Bool :=
  (fun i => (a.1 i : ℝ) + if a.2 then 1 else 0, a.2)

theorem mem_tile_realShift (pos : V → ι → ℤ) (a : (ι → ℤ) × Bool) (y : ι → ℝ) :
    y ∈ tile (body pos) (realShift a) ↔
      ∃ v, y ∈ unitCube (a.1 + if a.2 then - pos v else pos v) := by
  obtain ⟨a, b⟩ := a
  cases b with
  | false =>
    simp only [tile, realShift, Set.mem_vadd_set_iff_neg_vadd_mem, body, Set.mem_iUnion,
      Bool.false_eq_true, if_false, add_zero]
    refine exists_congr fun v => forall_congr' fun i => ?_
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Int.cast_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  | true =>
    simp only [tile, realShift, Set.mem_vadd_set_iff_neg_vadd_mem, body, Set.mem_iUnion,
      if_true, Set.mem_neg]
    refine exists_congr fun v => forall_congr' fun i => ?_
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem LatticeTiles.tiles {pos : V → ι → ℤ} (h : LatticeTiles pos) : Tiles pos := by
  obtain ⟨S, hS⟩ := h
  refine ⟨realShift '' S, ?_, ?_⟩
  · rw [Set.eq_univ_iff_forall]; intro y
    obtain ⟨⟨a, v⟩, ⟨ha, hx⟩, -⟩ := hS fun i => ⌊y i⌋
    rw [Set.mem_iUnion₂]
    refine ⟨realShift a, ⟨a, ha, rfl⟩, (mem_tile_realShift pos a y).2 ⟨v, ?_⟩⟩
    simp only at hx
    rw [← hx]
    exact fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := exists_generic (isOpen_interior.inter isOpen_interior)
      (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨v, hv⟩ := (mem_tile_realShift pos a y).1 (interior_subset hy1)
    obtain ⟨u, hu⟩ := (mem_tile_realShift pos b y).1 (interior_subset hy2)
    rw [mem_unitCube_floor hy] at hv hu
    have := (hS fun i => ⌊y i⌋).unique (y₁ := (a, v)) (y₂ := (b, u)) ⟨ha, hv.symm⟩ ⟨hb, hu.symm⟩
    exact hab (congrArg realShift (congrArg Prod.fst this))

/-- Lemma 2.3: a labelling with one label in each slot gives a tiling. -/
theorem tiles_of_slotOnce {M : ℕ} (hM : Even M) (pos : V → ι → ℤ) (c : ZMod M)
    (φ : (ι → ℤ) →+ ZMod M) (h : SlotOnce fun v => c + φ (pos v)) : Tiles pos :=
  (latticeTiles_of_slotOnce hM pos c φ h).tiles

end CubeTiling
