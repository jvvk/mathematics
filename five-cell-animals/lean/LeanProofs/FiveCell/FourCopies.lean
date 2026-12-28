import LeanProofs.FiveCell.Gaussian

/-!
# Type T with quarter-turns (Proposition 11 of the paper)

The centres of the four rotated copies all lie in the kernel of `f`. A colouring `α` (reduction
modulo a power of `1 + i`) separates `±B` from `±J B`; then `β` separates `B` from `-B`, and `β'`
separates `J B` from `-J B`. One lemma, `row_filled`, fills the four rows other than row zero.
-/

namespace FiveCell

variable {G : Type*} [AddCommGroup G]

/-- A row is filled by the triples of one copy (centres `x`, `x - U`, `x - V`) and the single cells
of the opposite copy (centre `x + W`). -/
theorem row_filled (α β : G → ZMod 2) (U V W : G) (aU : ∀ g, α (g + U) = α g + 1)
    (aV : ∀ g, α (g + V) = α g + 0) (aW : ∀ g, α (g + W) = α g + 1)
    (bV : ∀ g, β (g + V) = β g + 1) (bD : ∀ g, β (g + (U + V + W)) = β g + 1) (s t : ZMod 2)
    (x : G) :
    (decide (α x = s) && decide (β x = t)).toNat +
    (decide (α (x - U) = s) && decide (β (x - U) = t)).toNat +
    (decide (α (x - V) = s) && decide (β (x - V) = t)).toNat +
    (decide (α (x + W) = s) && decide (β (x + W) = t + 1)).toNat = 1 := by
  have a1 : α (x - U) = α x + 1 := by rw [sub_eq_add_neg]; exact step_neg aU x
  have a2 : α (x - V) = α x + 0 := by rw [sub_eq_add_neg]; exact step_neg aV x
  have b2 : β (x - V) = β x + 1 := by rw [sub_eq_add_neg]; exact step_neg bV x
  have b3 : β (x + W) = β (x - U) + 1 + 1 := by
    rw [← bD, ← step_neg bV]; congr 1; abel
  rw [a1, a2, aW, b2, b3]
  generalize α x = p
  generalize β x = q
  generalize β (x - U) = r
  revert p q r s t
  decide

/-- Counting form of a tiling of the plane by the four rotated copies of a set of five cells, each
centred at the cell `o`. -/
theorem tilesPlane_of_cells (a : Fin 5 → ℤ × ℤ) (o : ℤ × ℤ) (S : Fin 4 → ℤ × ℤ → Bool)
    (h : ∀ g, ∑ k, ∑ j, (S k (g - rot k (a j - o))).toNat = 1) :
    TilesPlane (Finset.univ.image a) := by
  have key := (tilesBy_of_count (fun k j ↦ rot k (a j - o)) S h).translate fun k ↦ rot k o
  refine key.extend id fun k ↦ ?_
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  have : ∀ (k : Fin 4) (x : ℤ × ℤ), rot k (x - o) + rot k o = rot k x := by
    intro k x
    fin_cases k <;> simp [rot, sub_eq_add_neg, add_comm, add_left_comm]
  exact (this k (a j)).symm

/-- The labels of the cells in the four copies, seen from a point with label `r`. -/
theorem rows : ∀ t s : ZMod 5, t ≠ 0 → (s = 2 ∨ s = -2) → ∀ r : ZMod 5,
    (r = 0 ∧ r + t ≠ 0 ∧ r - t ≠ 0 ∧ r + s * t ≠ 0 ∧ r - s * t ≠ 0) ∨
    (r ≠ 0 ∧ r + t = 0 ∧ r - t ≠ 0 ∧ r + s * t ≠ 0 ∧ r - s * t ≠ 0) ∨
    (r ≠ 0 ∧ r + t ≠ 0 ∧ r - t = 0 ∧ r + s * t ≠ 0 ∧ r - s * t ≠ 0) ∨
    (r ≠ 0 ∧ r + t ≠ 0 ∧ r - t ≠ 0 ∧ r + s * t = 0 ∧ r - s * t ≠ 0) ∨
    (r ≠ 0 ∧ r + t ≠ 0 ∧ r - t ≠ 0 ∧ r + s * t ≠ 0 ∧ r - s * t = 0) := by decide

theorem centre_filled : ∀ a b b' : ZMod 2,
    (decide (a = 0) && decide (b = 0)).toNat + (decide (a = 1) && decide (b' = 0)).toNat +
    (decide (a = 0) && decide (b = 1)).toNat + (decide (a = 1) && decide (b' = 1)).toNat = 1 := by
  decide

/-- Which copies are used, by the label `r` and the three colours of the centre. -/
def mark (k : Fin 4) (r : ZMod 5) (a b b' : ZMod 2) : Bool :=
  decide (r = 0) && match k with
    | 0 => decide (a = 0) && decide (b = 0)
    | 1 => decide (a = 1) && decide (b' = 0)
    | 2 => decide (a = 0) && decide (b = 1)
    | 3 => decide (a = 1) && decide (b' = 1)

theorem mark_of_ne {r : ZMod 5} (h : r ≠ 0) (k : Fin 4) (a b b' : ZMod 2) :
    mark k r a b b' = false := by simp [mark, h]

theorem mark_zero (a b b' : ZMod 2) :
    mark 0 0 a b b' = (decide (a = 0) && decide (b = 0)) ∧
    mark 1 0 a b b' = (decide (a = 1) && decide (b' = 0)) ∧
    mark 2 0 a b b' = (decide (a = 0) && decide (b = 1)) ∧
    mark 3 0 a b b' = (decide (a = 1) && decide (b' = 1)) := ⟨rfl, rfl, rfl, rfl⟩

/-- **Proposition 11.** Type T: `0, U, V` agree modulo `5`; `f` is one of the forms `x ± 2 y`. The
paper also assumes that the cells span modulo `5`; the proof does not use it. -/
theorem proposition_eleven (U V C W : ℤ × ℤ) (hU : red U = 0) (hV : red V = 0) (s : ZMod 5)
    (hs : s = 2 ∨ s = -2) (hC : form (1, s) (red C) ≠ 0)
    (hW : form (1, s) (red W) = 2 * form (1, s) (red C)) (k : ℕ) (kU : nu U = k) (kV : k < nu V)
    (kW : nu (W - 2 • C) = k) (hind : LinearIndependent ℤ ![V, U + V + W - 2 • C]) :
    TilesPlane {0, U, V, C, W} := by
  let f : ℤ × ℤ →+ ZMod 5 := (form (1, s)).comp red
  -- the colourings
  obtain ⟨α, α1, α0⟩ := exists_nu_colouring k
  obtain ⟨β, hβ⟩ := exists_colouring_of_linearIndependent _ hind ![1, 1]
  have hind' : LinearIndependent ℤ ![quarter V, quarter (U + V + W - 2 • C)] := by
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro x y h
    refine hind x y ?_
    rw [← map_zsmul, ← map_zsmul, ← map_add, quarter_apply] at h
    exact Prod.ext (congrArg Prod.snd h) (neg_eq_zero.1 (congrArg Prod.fst h))
  obtain ⟨β', hβ'⟩ := exists_colouring_of_linearIndependent _ hind' ![1, 1]
  -- the four rows of single cells and triples
  have R := row_filled α β U V (W - 2 • C) (α1 _ kU) (fun g ↦ by rw [α0 _ kV, add_zero]) (α1 _ kW)
    (fun g ↦ hβ g 0) (fun g ↦ by rw [← add_sub_assoc]; exact hβ g 1)
  have R' := row_filled α β' (quarter U) (quarter V) (quarter (W - 2 • C))
    (α1 _ ((nu_quarter _).trans kU))
    (fun g ↦ by rw [α0 _ (kV.trans_eq (nu_quarter _).symm), add_zero])
    (α1 _ ((nu_quarter _).trans kW)) (fun g ↦ hβ' g 0)
    (fun g ↦ by rw [← map_add, ← map_add, ← add_sub_assoc]; exact hβ' g 1)
  have flip : ∀ {γ : ℤ × ℤ → ZMod 2} {x : ℤ × ℤ} {e : ZMod 2}, (∀ g, γ (g + x) = γ g + e) →
      ∀ g, γ (g + -x) = γ g + e := fun h ↦ step_neg h
  have Rn := row_filled α β (-U) (-V) (-(W - 2 • C)) (flip (α1 _ kU))
    (flip fun g ↦ by rw [α0 _ kV, add_zero]) (flip (α1 _ kW)) (flip fun g ↦ hβ g 0)
    (fun g ↦ by
      rw [show -U + -V + -(W - 2 • C) = -(U + V + W - 2 • C) by abel]
      exact flip (fun g ↦ hβ g 1) g)
  have Rn' := row_filled α β' (-quarter U) (-quarter V) (-quarter (W - 2 • C))
    (flip (α1 _ ((nu_quarter _).trans kU)))
    (flip fun g ↦ by rw [α0 _ (kV.trans_eq (nu_quarter _).symm), add_zero])
    (flip (α1 _ ((nu_quarter _).trans kW))) (flip fun g ↦ hβ' g 0)
    (fun g ↦ by
      rw [← map_neg, ← map_neg, ← map_neg, ← map_add, ← map_add,
        show -U + -V + -(W - 2 • C) = -(U + V + W - 2 • C) by abel, map_neg]
      exact flip (fun g ↦ hβ' g 1) g)
  -- labels
  have fU : f U = 0 := by change form _ (red U) = 0; rw [hU, map_zero]
  have fV : f V = 0 := by change form _ (red V) = 0; rw [hV, map_zero]
  have fW : f W = 2 * f C := hW
  have fJ : ∀ z, f (quarter z) = s * f z := fun z ↦ by
    change form (1, s) (red (quarter z)) = s * form (1, s) (red z)
    rw [form_red_quarter, form_red]
    have : s * s = -1 := by rcases hs with rfl | rfl <;> decide
    linear_combination -(z.2 : ZMod 5) * this
  have hrot : ∀ z, rot 0 z = z ∧ rot 1 z = quarter z ∧ rot 2 z = -z ∧ rot 3 z = -quarter z :=
    fun z ↦ ⟨rfl, rfl, rfl, by simp [quarter_apply, rot]⟩
  have key := tilesPlane_of_cells ![0, U, V, C, W] C
    (fun k g ↦ mark k (f g) (α g) (β g) (β' g))
    (fun g ↦ by
      have e00 : g - rot 0 (0 - C) = g + C := by
        rw [(hrot _).1]; abel
      have e0U : g - rot 0 (U - C) = g + C - U := by
        rw [(hrot _).1]; abel
      have e0V : g - rot 0 (V - C) = g + C - V := by
        rw [(hrot _).1]; abel
      have e0C : g - rot 0 (C - C) = g := by
        rw [(hrot _).1]; abel
      have e0W : g - rot 0 (W - C) = g - C + -(W - 2 • C) := by
        rw [(hrot _).1]; abel
      have e10 : g - rot 1 (0 - C) = g + quarter C := by
        rw [(hrot _).2.1]; simp only [map_sub, map_zero]; abel
      have e1U : g - rot 1 (U - C) = g + quarter C - quarter U := by
        rw [(hrot _).2.1]; simp only [map_sub]; abel
      have e1V : g - rot 1 (V - C) = g + quarter C - quarter V := by
        rw [(hrot _).2.1]; simp only [map_sub]; abel
      have e1C : g - rot 1 (C - C) = g := by
        rw [(hrot _).2.1]; simp only [map_sub]; abel
      have e1W : g - rot 1 (W - C) = g - quarter C + -quarter (W - 2 • C) := by
        rw [(hrot _).2.1]; simp only [map_sub, map_nsmul]; abel
      have e20 : g - rot 2 (0 - C) = g - C := by
        rw [(hrot _).2.2.1]; abel
      have e2U : g - rot 2 (U - C) = g - C - -U := by
        rw [(hrot _).2.2.1]; abel
      have e2V : g - rot 2 (V - C) = g - C - -V := by
        rw [(hrot _).2.2.1]; abel
      have e2C : g - rot 2 (C - C) = g := by
        rw [(hrot _).2.2.1]; abel
      have e2W : g - rot 2 (W - C) = g + C + (W - 2 • C) := by
        rw [(hrot _).2.2.1]; abel
      have e30 : g - rot 3 (0 - C) = g - quarter C := by
        rw [(hrot _).2.2.2]; simp only [map_sub, map_zero]; abel
      have e3U : g - rot 3 (U - C) = g - quarter C - -quarter U := by
        rw [(hrot _).2.2.2]; simp only [map_sub]; abel
      have e3V : g - rot 3 (V - C) = g - quarter C - -quarter V := by
        rw [(hrot _).2.2.2]; simp only [map_sub]; abel
      have e3C : g - rot 3 (C - C) = g := by
        rw [(hrot _).2.2.2]; simp only [map_sub]; abel
      have e3W : g - rot 3 (W - C) = g + quarter C + quarter (W - 2 • C) := by
        rw [(hrot _).2.2.2]; simp only [map_sub, map_nsmul]; abel
      -- the label of each centre
      have l1 : ∀ x y, f (x - y) = f x - f y := map_sub f
      have l2 : ∀ x y, f (x + y) = f x + f y := map_add f
      have l3 : ∀ x, f (-x) = -f x := map_neg f
      have l4 : f (2 • C) = 2 * f C := by rw [map_nsmul, two_nsmul, two_mul]
      have o0 : (1 : ZMod 2) + 1 = 0 := by decide
      have r0 := centre_filled (α g) (β g) (β' g)
      have r1 := R 0 0 (g + C)
      have r2 := Rn 0 1 (g - C)
      have r3 := R' 1 0 (g + quarter C)
      have r4 := Rn' 1 1 (g - quarter C)
      rw [zero_add] at r1 r3
      rw [o0] at r2 r4
      simp only [Fin.sum_univ_four, Fin.sum_univ_five, Matrix.cons_val,
        e00, e0U, e0V, e0C, e0W, e10, e1U, e1V, e1C, e1W, e20, e2U, e2V, e2C, e2W, e30, e3U,
        e3V, e3C, e3W]
      simp only [l1, l2, l3, l4, fJ, fU, fV, fW, mul_zero, neg_zero, sub_zero, add_zero, sub_self]
      rcases rows (f C) s hC hs (f g) with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
        ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
      · simp only [mark_of_ne h1, mark_of_ne h2, mark_of_ne h3, mark_of_ne h4]
        simp only [h0, mark_zero, Bool.toNat_false, add_zero]
        linarith
      · simp only [h1, mark_of_ne h0, mark_of_ne h2, mark_of_ne h3, mark_of_ne h4, mark_zero,
          Bool.toNat_false, add_zero]
        linarith
      · simp only [h2, mark_of_ne h0, mark_of_ne h1, mark_of_ne h3, mark_of_ne h4, mark_zero,
          Bool.toNat_false, add_zero]
        linarith
      · simp only [h3, mark_of_ne h0, mark_of_ne h1, mark_of_ne h2, mark_of_ne h4, mark_zero,
          Bool.toNat_false, add_zero]
        linarith
      · simp only [h4, mark_of_ne h0, mark_of_ne h1, mark_of_ne h2, mark_of_ne h3, mark_zero,
          Bool.toNat_false, add_zero]
        linarith)
  convert key using 1
  ext x; simp [Fin.exists_fin_succ, eq_comm]

end FiveCell
