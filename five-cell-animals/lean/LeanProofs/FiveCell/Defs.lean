import Mathlib

/-!
# Five-celled animals: tilings by translates of given sets

`TilesBy B` says that an abelian group is a disjoint union of translates of the finite sets `B i`.
`TilesPlane A` is the case of the four rotated copies of a set `A` of cells of `ℤ × ℤ`; reflections
are not allowed. `tilesPlane_iff` restates it literally with disjoint sets and a union.
-/

namespace FiveCell

variable {ι κ G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- `S i` is the set of translations used for `B i`: every `g` lies in exactly one placed copy, and
is hit by exactly one of its cells. -/
def TilesBy (B : ι → Finset G) : Prop :=
  ∃ S : ι → Set G, ∀ g, ∃! p : ι × G, p.2 ∈ B p.1 ∧ g - p.2 ∈ S p.1

/-- The rotations of the square grid about the origin, by `k` quarter-turns. -/
def rot (k : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | 0 => p
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | 3 => (p.2, -p.1)

/-- `A` tiles the plane by translations and rotations. -/
def TilesPlane (A : Finset (ℤ × ℤ)) : Prop := TilesBy fun k : Fin 4 ↦ A.image (rot k)

/-- The copy of `A` turned `s.1` times and moved by `s.2`. -/
def placed (A : Finset (ℤ × ℤ)) (s : Fin 4 × (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {g | ∃ a ∈ A, g = rot s.1 a + s.2}

/-- The definition, spelled out: a set of placed copies, pairwise disjoint, covering the plane. -/
theorem tilesPlane_iff (A : Finset (ℤ × ℤ)) :
    TilesPlane A ↔ ∃ T : Set (Fin 4 × (ℤ × ℤ)),
      T.PairwiseDisjoint (placed A) ∧ ⋃ s ∈ T, placed A s = Set.univ := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨{s | s.2 ∈ S s.1}, ?_, ?_⟩
    · intro s hs t ht hst
      refine Set.disjoint_left.2 ?_
      rintro g ⟨a, ha, rfl⟩ ⟨b, hb, hg⟩
      obtain ⟨p, -, hp⟩ := hS (rot s.1 a + s.2)
      have h1 := hp (s.1, rot s.1 a) ⟨Finset.mem_image_of_mem _ ha, by simpa using hs⟩
      have h2 := hp (t.1, rot t.1 b) ⟨Finset.mem_image_of_mem _ hb, by rw [hg]; simpa using ht⟩
      have h3 := h1.trans h2.symm
      simp only [Prod.mk.injEq] at h3
      refine hst (Prod.ext h3.1 ?_)
      rw [h3.2] at hg
      exact add_left_cancel hg
    · refine Set.eq_univ_of_forall fun g ↦ ?_
      obtain ⟨p, ⟨hp1, hp2⟩, -⟩ := hS g
      obtain ⟨a, ha, hap⟩ := Finset.mem_image.1 hp1
      exact Set.mem_biUnion (x := (p.1, g - p.2)) hp2 ⟨a, ha, by simp [hap]⟩
  · rintro ⟨T, hd, hu⟩
    refine ⟨fun k ↦ {c | (k, c) ∈ T}, fun g ↦ ?_⟩
    have hg : g ∈ ⋃ s ∈ T, placed A s := hu ▸ Set.mem_univ g
    obtain ⟨s, hs, a, ha, hga⟩ := Set.mem_iUnion₂.1 hg
    refine ⟨(s.1, rot s.1 a), ⟨Finset.mem_image_of_mem _ ha, by simpa [hga] using hs⟩, ?_⟩
    rintro ⟨k, b⟩ ⟨hb, hbT⟩
    simp only at hb hbT ⊢
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb
    by_contra hne
    have hst : (k, g - rot k a') ≠ s := by
      rintro rfl
      refine hne (Prod.ext rfl ?_)
      have h1 : rot k a' + (g - rot k a') = rot k a + (g - rot k a') := by
        rw [← hga]; abel
      exact add_right_cancel h1
    exact Set.disjoint_left.1 (hd hbT hs hst) ⟨a', ha', by simp⟩ ⟨a, ha, hga⟩

/-- Moving each set by its own translation changes nothing. -/
theorem TilesBy.translate [DecidableEq G] {B : ι → Finset G} (h : TilesBy B) (t : ι → G) :
    TilesBy fun i ↦ (B i).image (· + t i) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨fun i ↦ {c | c + t i ∈ S i}, fun g ↦ ?_⟩
  obtain ⟨p, ⟨h1, h2⟩, hu⟩ := hS g
  refine ⟨(p.1, p.2 + t p.1), ⟨Finset.mem_image_of_mem _ h1, ?_⟩, ?_⟩
  · simpa [sub_add_eq_sub_sub] using h2
  · rintro ⟨i, b⟩ ⟨hb, hc⟩
    simp only at hb hc ⊢
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have := hu (i, a) ⟨ha, by simpa [sub_add_eq_sub_sub] using hc⟩
    rw [← this]

/-- A tiling of a subgroup, repeated in every coset. -/
theorem TilesBy.map [DecidableEq G'] {B : ι → Finset G} (h : TilesBy B) (φ : G →+ G')
    (hφ : Function.Injective φ) : TilesBy fun i ↦ (B i).image φ := by
  obtain ⟨S, hS⟩ := h
  let rep : G' → G' := fun g ↦ (QuotientAddGroup.mk (s := φ.range) g).out
  have hrep : ∀ g, ∃ x, g = rep g + φ x := fun g ↦ by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientAddGroup.mk_out_eq_add φ.range g
    exact ⟨-x, by simp only [rep, hx]; simp⟩
  have hinv : ∀ g x, rep (g - φ x) = rep g := fun g x ↦ by
    have : (QuotientAddGroup.mk (g - φ x) : G' ⧸ φ.range) = QuotientAddGroup.mk g :=
      QuotientAddGroup.eq.2 ⟨x, by abel⟩
    simp only [rep, this]
  refine ⟨fun i ↦ {c | ∃ x ∈ S i, c = rep c + φ x}, fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := hrep g
  obtain ⟨p, ⟨h1, h2⟩, hu⟩ := hS x
  refine ⟨(p.1, φ p.2), ⟨Finset.mem_image_of_mem _ h1, x - p.2, h2, ?_⟩, ?_⟩
  · rw [hinv, map_sub, ← add_sub_assoc, ← hx]
  · rintro ⟨i, b⟩ ⟨hb, y, hy, hc⟩
    simp only at hb hy hc ⊢
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hya : y = x - a := hφ (by
      simp only [hinv] at hc
      rw [map_sub]
      have : φ y = g - φ a - rep g := by rw [hc]; abel
      rw [this]; nth_rewrite 1 [hx]; abel)
    have := hu (i, a) ⟨ha, hya ▸ hy⟩
    rw [← this]

/-- Extra shapes may be left unused. -/
theorem TilesBy.extend {B : ι → Finset G} (h : TilesBy B) (e : ι → κ)
    {B' : κ → Finset G} (hB : ∀ i, B' (e i) = B i) : TilesBy B' := by
  obtain ⟨S, hS⟩ := h
  refine ⟨fun k ↦ {c | ∃ i, e i = k ∧ c ∈ S i}, fun g ↦ ?_⟩
  obtain ⟨p, ⟨h1, h2⟩, hu⟩ := hS g
  refine ⟨(e p.1, p.2), ⟨by simpa [hB] using h1, p.1, rfl, h2⟩, ?_⟩
  rintro ⟨k, b⟩ ⟨hb, i, rfl, hc⟩
  have := hu (i, b) ⟨by simpa [hB] using hb, hc⟩
  rw [← this]

end FiveCell
