import LeanProofs.Commutator84.Telescope

/-!
# Section 4, the last count: from word pairs to `W`

`Φ m` is the signed count of the pairs (marked word `w` of length `m` with `m` marks and orders, two words `U`, `V`
splitting the positions, `V` on the set `Y`), with sign the product of `(-1)^{marks}` over `V`. `W m` is the same with
`V` a final segment of the row (a cut).

`Phi_eq`: `Φ m = m! W m`. The note counts orderings `UV` of the points and a cut; here the same count is made by
symmetry. The signed sum over the marked words of `∏_{i ∈ Y} (-1)^{marks at i}` depends only on `|Y|`
(`sum_prod_congr_card`: relabel the positions by a permutation that carries `Y` onto a final segment), and the
`C(m, j) (m - j)! j! = m!` sets `Y` of each size `j` then give `m!` copies of `W m`. This is a route difference from the
note, recorded here; the count is the same.
-/

namespace Commutator84

open Finset

variable {m : ℕ}

/-- The sign of the marks at one position. -/
def sg (x : Mark) : ℤ := (-1) ^ mk x

lemma na_comp (w : Fin m → Mark) (σ : Equiv.Perm (Fin m)) : na (w ∘ σ) = na w := by
  unfold na; exact Equiv.sum_comp σ (fun i => ma (w i))

lemma nb_comp (w : Fin m → Mark) (σ : Equiv.Perm (Fin m)) : nb (w ∘ σ) = nb w := by
  unfold nb; exact Equiv.sum_comp σ (fun i => mb (w i))

lemma wt_comp (w : Fin m → Mark) (σ : Equiv.Perm (Fin m)) : wt (w ∘ σ) = wt w := by
  unfold wt; rw [na_comp, nb_comp]

/-- **Symmetry.** The signed sum of `∏_{i ∈ Y} sg (w i)` over the marked words depends only on `|Y|`. -/
lemma sum_prod_congr_card {Y Y' : Finset (Fin m)} (h : Y.card = Y'.card) :
    ∑ w : Fin m → Mark, wt w * ∏ i ∈ Y, sg (w i) = ∑ w : Fin m → Mark, wt w * ∏ i ∈ Y', sg (w i) := by
  have hc : Fintype.card {x // x ∈ Y} = Fintype.card {x // x ∈ Y'} := by simpa using h
  let σ : Equiv.Perm (Fin m) := (Fintype.equivOfCardEq hc).extendSubtype
  have hmap : Y.map σ.toEmbedding = Y' := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact Equiv.extendSubtype_mem _ x hx
  let e : (Fin m → Mark) ≃ (Fin m → Mark) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  have he : ∀ v, e v = v ∘ σ := fun v => by funext i; simp [e, Equiv.arrowCongr_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [he, wt_comp, ← hmap, prod_map]
  rfl

/-- The positions from `k` on. -/
def from_ (m k : ℕ) : Finset (Fin m) := univ.filter fun i => k ≤ i.val

lemma card_from (m k : ℕ) : (from_ m k).card = m - k := by
  have : (from_ m k).map Fin.valEmbedding = Finset.Ico k m := by
    ext x; simp only [from_, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map, this, Nat.card_Ico]

lemma neg_one_pow_tail (w : Fin m → Mark) (k : ℕ) : (-1 : ℤ) ^ tail w k = ∏ i ∈ from_ m k, sg (w i) := by
  unfold tail sg from_
  rw [prod_filter, ← prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The signed count of the word pairs. -/
def Phi (m : ℕ) : ℤ :=
  ∑ w : Fin m → Mark, wt w * ∑ Y : Finset (Fin m), ((m - Y.card).factorial * Y.card.factorial : ℕ) * ∏ i ∈ Y, sg (w i)

/-- The signed sum for a final segment of length `j`. -/
def Sj (m j : ℕ) : ℤ := ∑ w : Fin m → Mark, wt w * ∏ i ∈ from_ m (m - j), sg (w i)

lemma W_eq_sum_Sj (m : ℕ) : W m = ∑ j ∈ range (m + 1), Sj m j := by
  unfold W Sj
  simp only [neg_one_pow_tail, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [show m + 1 - 1 - j = m - j by omega]

/-- **The last count.** `Φ m = m! W m`. -/
theorem Phi_eq (m : ℕ) : Phi m = m.factorial * W m := by
  unfold Phi
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hY : ∀ Y : Finset (Fin m), ∑ w : Fin m → Mark,
      wt w * ((((m - Y.card).factorial * Y.card.factorial : ℕ) : ℤ) * ∏ i ∈ Y, sg (w i)) =
      (((m - Y.card).factorial * Y.card.factorial : ℕ) : ℤ) * Sj m Y.card := by
    intro Y
    have hle : Y.card ≤ m := by simpa using card_le_univ Y
    have hsym := sum_prod_congr_card (Y := Y) (Y' := from_ m (m - Y.card)) (by rw [card_from]; omega)
    unfold Sj
    rw [← hsym, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp only [hY]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun j => (((m - j).factorial * j.factorial : ℕ) : ℤ) * Sj m j), card_univ, Fintype.card_fin, W_eq_sum_Sj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have h := Nat.choose_mul_factorial_mul_factorial hj'
  rw [nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← h]; push_cast; ring

end Commutator84
