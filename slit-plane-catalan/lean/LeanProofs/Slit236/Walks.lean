import LeanProofs.Slit236.Count

/-!
# Stanley's Problems 236–237: marking one step of a cycle (Lemma 6, first step)

Steps have heights `f : α → ℤ`. For a walk `w` of length `m` that returns to height `0`, `zeros w` is the number of
times `t < m` at height `0` (the number of atoms when the walk is a word of atoms), and `lev w` is the set of heights
visited.

The note marks one step of a cycle of atoms: an atom rotation never fixes a marked step, so marked cycles number
`(number of markable steps) × (cyclic weight)`, and the marked step fixes an origin. Here a marked cycle is represented
by its reading from the marked step together with the height of the axis in that reading, which can be any visited
height. **`mark_count`**:
`∑_w (#marked positions of w) φ(w) / zeros(w) = ∑_{u starting with a markable step} |lev u| φ(u)`
over closed walks of length `m`, for any rotation-invariant weight `φ`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)

/-- The heights visited at times `t < m`. -/
def lev (w : List α) : Finset ℤ := (range w.length).image fun t => ps f w t

variable {f}

/-- Summing `1/(size of the class)` over a finite set counts the classes. -/
lemma sum_inv_fiber {ι β : Type*} [DecidableEq β] (s : Finset ι) (g : ι → β) :
    ∑ q ∈ s, ((s.filter fun x => g x = g q).card : ℚ)⁻¹ = (s.image g).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun x hx => Finset.mem_image_of_mem g hx)
    (f := fun q => ((s.filter fun x => g x = g q).card : ℚ)⁻¹), Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hc : ∀ x ∈ s.filter fun x => g x = y, ((s.filter fun x' => g x' = g x).card : ℚ)⁻¹ =
      ((s.filter fun x' => g x' = y).card : ℚ)⁻¹ := by
    intro x hx; rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have : ((s.filter fun x' => g x' = g x).card : ℚ) ≠ 0 := by
    have h := (Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩ :
      0 < (s.filter fun x' => g x' = g x).card)
    exact_mod_cast h.ne'
  rw [mul_inv_cancel₀ this, Nat.cast_one]

/-- Each closed walk of positive length: `∑_{q < m} 1/zeros(rotate q) = |lev|`. -/
lemma sum_inv_zeros_rotate {u : List α} (hu : inc f u = 0) :
    ∑ q ∈ range u.length, ((zeros f (u.rotate q) : ℕ) : ℚ)⁻¹ = (lev f u).card := by
  rw [lev, ← sum_inv_fiber]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [zeros_rotate hu (Finset.mem_range.1 hq)]

/-- Closed walks of length `m`. -/
def CW (f : α → ℤ) (m : ℕ) : Finset (List α) := (AW α m).filter fun w => inc f w = 0

lemma mem_CW {m : ℕ} {w : List α} : w ∈ CW f m ↔ w.length = m ∧ inc f w = 0 := by
  rw [CW, Finset.mem_filter, mem_AW]

lemma inc_rotate (w : List α) (r : ℕ) : inc f (w.rotate r) = inc f w := by
  simp only [inc, List.map_rotate]; exact (List.rotate_perm _ r).sum_eq

/-- **Marking one step** (the first step of Lemma 6). -/
theorem mark_count (P : α → Bool) (φ : List α → ℚ) (hφ : ∀ w r, φ (w.rotate r) = φ w) (m : ℕ) :
    ∑ w ∈ CW f m, ((range m).filter fun p => (w[p]?).any P).card * φ w / zeros f w =
      ∑ u ∈ (CW f m).filter (fun u => (u[0]?).any P), ((lev f u).card : ℚ) * φ u := by
  -- expand the left side into a sum over marked pairs
  have hL : ∑ w ∈ CW f m, ((range m).filter fun p => (w[p]?).any P).card * φ w / zeros f w =
      ∑ x ∈ (CW f m ×ˢ range m).filter (fun x => (x.1[x.2]?).any P), φ x.1 / zeros f x.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter (fun p => (w[p]?).any P = true) (fun p => φ w / zeros f w), Finset.sum_const,
      nsmul_eq_mul]; ring
  -- reindex by the reading from the marked step
  have hR : ∑ x ∈ (CW f m ×ˢ range m).filter (fun x => (x.1[x.2]?).any P), φ x.1 / zeros f x.1 =
      ∑ y ∈ ((CW f m).filter (fun u => (u[0]?).any P)) ×ˢ range m, φ y.1 / zeros f (y.1.rotate y.2) := by
    refine Finset.sum_nbij' (fun x => (x.1.rotate x.2, (m - x.2) % m)) (fun y => (y.1.rotate y.2, (m - y.2) % m))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨w, p⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_CW] at hx ⊢
      obtain ⟨⟨⟨hl, hw⟩, hp⟩, hm⟩ := hx
      refine ⟨⟨⟨by rw [List.length_rotate, hl], by rw [inc_rotate, hw]⟩, ?_⟩, Nat.mod_lt _ (by omega)⟩
      rw [List.getElem?_rotate (by rw [hl]; omega), zero_add, hl, Nat.mod_eq_of_lt hp]; exact hm
    · rintro ⟨u, q⟩ hy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_CW] at hy ⊢
      obtain ⟨⟨⟨hl, hu⟩, hm⟩, hq⟩ := hy
      refine ⟨⟨⟨by rw [List.length_rotate, hl], by rw [inc_rotate, hu]⟩, Nat.mod_lt _ (by omega)⟩, ?_⟩
      rw [List.getElem?_rotate (by rw [hl]; exact Nat.mod_lt _ (by omega)), hl]
      have : ((m - q) % m + q) % m = 0 := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : m - q < m), show m - q + q = m by omega, Nat.mod_self]
      rw [this]; exact hm
    · rintro ⟨w, p⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_CW] at hx
      obtain ⟨⟨⟨hl, _⟩, hp⟩, _⟩ := hx
      simp only [Prod.mk.injEq, List.rotate_rotate]
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : m - p < m), show p + (m - p) = w.length by omega, List.rotate_length]
        exact ⟨rfl, by rw [show m - (m - p) = p by omega, Nat.mod_eq_of_lt hp]⟩
    · rintro ⟨u, q⟩ hy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_CW] at hy
      obtain ⟨⟨⟨hl, _⟩, _⟩, hq⟩ := hy
      simp only [Prod.mk.injEq, List.rotate_rotate]
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : m - q < m), show q + (m - q) = u.length by omega, List.rotate_length]
        exact ⟨rfl, by rw [show m - (m - q) = q by omega, Nat.mod_eq_of_lt hq]⟩
    · rintro ⟨w, p⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_CW] at hx
      obtain ⟨⟨⟨hl, _⟩, hp⟩, _⟩ := hx
      simp only [List.rotate_rotate, hφ]
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : m - p < m), show p + (m - p) = w.length by omega, List.rotate_length]
  rw [hL, hR, Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨hl, hu0⟩ := mem_CW.1 (Finset.mem_filter.1 hu).1
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum, ← hl, sum_inv_zeros_rotate hu0]; ring

end Slit236
