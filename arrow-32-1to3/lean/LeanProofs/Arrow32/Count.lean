import LeanProofs.Arrow32.Label
import LeanProofs.Arrow32.Perm
import LeanProofs.Arrow32.Series

/-!
# Counting: avoiders of `{k, …, k+m}` by inserting `k` into avoiders of `{k+1, …}`

Every permutation of `{k, …, k+m}` is `σ.insertIdx g k` for exactly one permutation `σ` of
`{k+1, …, k+m}` and one gap `g ≤ m`. With `cont_ins` and `sum_valid` this gives
`|avoiders(n+1)| = walks n [C]`, and with `cubic_Z_nil` the generating function satisfies the cubic.
-/

namespace Arrow32

open L Finset

lemma gd_insertIdx (σ : List ℕ) {g : ℕ} (hg : g ≤ σ.length) (z : ℕ) :
    gd (σ.insertIdx g z) = ins g z (gd σ) := by
  funext i
  have hlen : (σ.insertIdx g z).length = σ.length + 1 := by
    rw [List.length_insertIdx, if_pos hg]
  simp only [gd, ins]
  by_cases hi : i < σ.length + 1
  · rw [List.getD_eq_getElem _ _ (by omega), List.getElem_insertIdx]
    split_ifs with h1 h2
    · rw [List.getD_eq_getElem]
    · rfl
    · rw [List.getD_eq_getElem]
  · rw [List.getD_eq_default _ _ (by omega), if_neg (by omega), if_neg (by omega),
      List.getD_eq_default _ _ (by omega)]

/-- Permutations of `{k, …, k+m-1}` as a finset. -/
def PS (k m : ℕ) : Finset (List ℕ) := (List.range' k m).permutations.toFinset

lemma mem_PS {k m : ℕ} {π : List ℕ} : π ∈ PS k m ↔ π.Perm (List.range' k m) := by
  simp [PS, List.mem_permutations]

lemma sum_PS_insert (F : List ℕ → ℕ) (k m : ℕ) :
    ∑ π ∈ PS k (m + 1), F π = ∑ σ ∈ PS (k + 1) m, ∑ g ∈ range (m + 1), F (σ.insertIdx g k) := by
  rw [← Finset.sum_product']
  symm
  have hnd : ∀ π ∈ PS k (m + 1), π.Nodup := fun π h =>
    (mem_PS.1 h).nodup_iff.2 (List.nodup_range' _)
  refine Finset.sum_bij' (fun x _ => x.1.insertIdx x.2 k)
    (fun π _ => (π.eraseIdx (π.idxOf k), π.idxOf k)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, g⟩ hx
    rw [mem_product, mem_PS, mem_range] at hx
    rw [mem_PS]
    have hl := hx.1.length_eq
    simp only [List.length_range'] at hl
    refine (List.perm_insertIdx k σ (by omega)).trans ?_
    rw [List.range'_succ]
    exact hx.1.cons k
  · intro π hπ
    have hk : k ∈ π := (mem_PS.1 hπ).mem_iff.2 (by simp)
    have hlt := List.idxOf_lt_length_iff.2 hk
    have hl := (mem_PS.1 hπ).length_eq
    simp only [List.length_range'] at hl
    rw [mem_product, mem_PS, mem_range]
    refine ⟨?_, by omega⟩
    have hre := List.insertIdx_eraseIdx_getElem hlt
    rw [List.getElem_idxOf hlt] at hre
    have h1 := (List.perm_insertIdx k (π.eraseIdx (π.idxOf k))
      (by rw [List.length_eraseIdx_of_lt hlt]; omega)).symm.trans (hre ▸ mem_PS.1 hπ)
    rw [List.range'_succ] at h1
    exact h1.cons_inv
  · rintro ⟨σ, g⟩ hx
    rw [mem_product, mem_PS, mem_range] at hx
    have hl := hx.1.length_eq
    simp only [List.length_range'] at hl
    have hin : σ.insertIdx g k ∈ PS k (m + 1) := by
      rw [mem_PS]; refine (List.perm_insertIdx k σ (by omega)).trans ?_
      rw [List.range'_succ]; exact hx.1.cons k
    have hlen : (σ.insertIdx g k).length = σ.length + 1 := by
      rw [List.length_insertIdx, if_pos (by omega)]
    have hidx : (σ.insertIdx g k).idxOf k = g := by
      have := (hnd _ hin).idxOf_getElem g (by omega)
      rwa [List.getElem_insertIdx_self] at this
    simp only [hidx, List.eraseIdx_insertIdx_self]
  · intro π hπ
    have hk : k ∈ π := (mem_PS.1 hπ).mem_iff.2 (by simp)
    have hlt := List.idxOf_lt_length_iff.2 hk
    have hre := List.insertIdx_eraseIdx_getElem hlt
    rwa [List.getElem_idxOf hlt] at hre
  · intro _ _; rfl

/-- Avoiders among the permutations of `{k, …, k+m-1}`. -/
def AV (k m : ℕ) : Finset (List ℕ) := (PS k m).filter fun π => ¬ Contains π

lemma length_of_mem_PS {k m : ℕ} {π : List ℕ} (h : π ∈ PS k m) : π.length = m := by
  simpa using (mem_PS.1 h).length_eq

/-- One insertion step on the avoiders. -/
theorem sum_AV (φ : List L → ℕ) (k m : ℕ) :
    ∑ π ∈ AV k (m + 1), φ (lab (gd π) (m + 1) 0) =
      ∑ σ ∈ AV (k + 1) m, (φ (C :: lab (gd σ) m 0) +
        ∑ j ∈ range (lab (gd σ) m 0).length, φ (rewriteAt (lab (gd σ) m 0) j)) := by
  rw [AV, AV, sum_filter, sum_filter, sum_PS_insert]
  refine sum_congr rfl fun σ hσ => ?_
  have hl := length_of_mem_PS hσ
  have hperm := mem_PS.1 hσ
  have hz : ∀ i < m, k < gd σ i := by
    intro i hi
    have hmem : σ[i]'(by omega) ∈ List.range' (k + 1) m := hperm.mem_iff.1 (List.getElem_mem _)
    simp only [gd, List.getD_eq_getElem _ _ (show i < σ.length by omega)]
    rw [List.mem_range'_1] at hmem; omega
  have hinj : ∀ i < m, ∀ j < m, gd σ i = gd σ j → i = j := by
    intro i hi j hj h
    simp only [gd, List.getD_eq_getElem _ _ (show i < σ.length by omega),
      List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
    exact (hperm.nodup_iff.2 (List.nodup_range' _)).getElem_inj_iff.1 h
  have hstep : ∀ g ∈ range (m + 1), (if ¬ Contains (σ.insertIdx g k)
      then φ (lab (gd (σ.insertIdx g k)) (m + 1) 0) else 0) =
      if ¬ Contains σ then (if Valid (gd σ) m g then φ (lab (ins g k (gd σ)) (m + 1) 0) else 0)
      else 0 := by
    intro g hg
    rw [mem_range] at hg
    have hglen : g ≤ σ.length := by omega
    have hc : Contains (σ.insertIdx g k) ↔ Cont (ins g k (gd σ)) (m + 1) := by
      rw [Contains, gd_insertIdx σ hglen, List.length_insertIdx, if_pos hglen, hl]
    rw [gd_insertIdx σ hglen]
    have := cont_ins (p := gd σ) (n := m) (g := g) (z := k) (by omega) hz hinj
    by_cases h1 : Contains σ
    · have : Contains (σ.insertIdx g k) := hc.2 (this.2 (Or.inl (by rwa [Contains, hl] at h1)))
      simp [h1, this]
    · have h1' : ¬ Cont (gd σ) m := by rwa [Contains, hl] at h1
      by_cases hv : Valid (gd σ) m g
      · have : ¬ Contains (σ.insertIdx g k) := fun h => by
          rcases this.1 (hc.1 h) with h' | h'
          · exact h1' h'
          · exact h' hv
        simp [h1, this, hv]
      · have : Contains (σ.insertIdx g k) := hc.2 (this.2 (Or.inr hv))
        simp [h1, this, hv]
  rw [sum_congr rfl hstep]
  by_cases h1 : Contains σ
  · simp [h1]
  · simp only [h1, not_false_eq_true, if_true]
    exact sum_valid φ hz

lemma AV_one (k : ℕ) : AV k 1 = {[k]} := by
  ext π
  simp only [AV, mem_filter, mem_PS, mem_singleton, List.range'_one, List.perm_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rintro ⟨i, hi, j, hj, hij, -, -⟩
    simp at hi hj
    omega

/-- **`|AV k (m+1)|`-weighted walks.** -/
theorem sum_AV_walks : ∀ (m k t : ℕ),
    ∑ π ∈ AV k (m + 1), walks t (lab (gd π) (m + 1) 0) = walks (t + m) [C]
  | 0, k, t => by
    rw [AV_one, sum_singleton]
    have : lab (gd [k]) 1 0 = [C] := by
      have hR : RL (gd [k]) 1 0 := fun j h1 h2 => absurd h2 (by omega)
      rw [lab_succ _ (by omega), lab_of_le _ le_rfl, if_pos hR]
      simp [ty, LR_zero]
    rw [this, Nat.add_zero]
  | m + 1, k, t => by
    rw [sum_AV (walks t) k (m + 1)]
    rw [show t + (m + 1) = (t + 1) + m by omega, ← sum_AV_walks m (k + 1) (t + 1)]
    rfl

lemma length_avoiders (n : ℕ) : (avoiders n).length = (AV 0 n).card := by
  have hnd := (List.nodup_permutations _ (List.nodup_range (n := n))).filter
    (fun π => decide ¬ Contains π)
  rw [avoiders, AV, PS, ← List.range_eq_range', ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext π
  simp

/-- **Theorem 1 (counting form).** `|avoiders (n+1)| = walks n [C]`. -/
theorem card_avoiders_succ (n : ℕ) : (avoiders (n + 1)).length = walks n [C] := by
  rw [length_avoiders, Finset.card_eq_sum_ones]
  have := sum_AV_walks n 0 0
  simp only [zero_add] at this
  rw [← this]
  rfl

/-- **Theorem 1.** The generating function `F = ∑ |S_n(32; 1→3)| xⁿ` satisfies
`x³F³ + (1 - x)(1 - 2x)F² - (2 - 3x)F + 1 = 0`. -/
theorem cubic_avoiders :
    cubic (PowerSeries.mk fun n => ((avoiders n).length : ℤ)) = 0 := by
  have : (PowerSeries.mk fun n => ((avoiders n).length : ℤ)) = Z [] := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_Z]
    cases n with
    | zero => simp [avoiders, Contains, Cont, walks]
    | succ n => rw [card_avoiders_succ]; rfl
  rw [this]
  exact cubic_Z_nil

end Arrow32
