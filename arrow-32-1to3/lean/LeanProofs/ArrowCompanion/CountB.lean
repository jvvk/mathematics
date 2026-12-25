import LeanProofs.ArrowCompanion.ClassB
import LeanProofs.ArrowCompanion.Identity

/-!
# Zhou-Yu Theorem 5.5 on the literal definition: `|S_n(23; 1→1)| = T55 n`

`π` avoids `(23; 1→1)` iff `θ⁻¹(π)` has no fixed point, or its smallest fixed point `M` is a member of the
family `BQ M` with no fixed point left of `M` (Zhou-Yu, proof of Theorem 5.5). The first case gives `d_n`
(`card_fix`), the second `B (M) (n-1-M)` (`card_BQ` with `f = 0`).
-/

open Finset Arrow32

namespace ArrowCompanion

lemma LR_of_Fx {p : ℕ → ℕ} {n i : ℕ} (h : Fx p n i) : LR p i := by
  unfold Fx hat at h
  split_ifs at h with h1
  · omega
  · rw [← h]; exact LR_bh p i

lemma gd_inj {k m : ℕ} {π : List ℕ} (h : π ∈ PS k m) {i i' : ℕ} (hi : i < m) (hi' : i' < m)
    (he : gd π i = gd π i') : i = i' := by
  have hl := length_of_mem_PS h
  rw [gd_lt (by omega), gd_lt (by omega)] at he
  exact (nodup_of_mem_PS h).getElem_inj_iff.1 he

/-- **Zhou-Yu's description of the class**, at the smallest fixed point `M`. -/
lemma BQ_iff {n M : ℕ} {π : List ℕ} (hπ : π ∈ PS 0 n) (hM : M < n) :
    (BQ M π ∧ fB M π = 0) ↔ (¬ C23 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧
      ∀ i < n, Fx (gd π) n i → M ≤ gd π i) := by
  have hl := length_of_mem_PS hπ
  have hq := idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (by omega)
  have hpq := gd_idxOf hπ (Nat.zero_le M) (show M < 0 + n by omega)
  set q := π.idxOf M
  have hf0 : fB M π = 0 ↔ ∀ i < q, ¬ Fx (gd π) n i := by
    unfold fB; rw [hl]; unfold fixBelow
    rw [sum_eq_zero_iff]
    simp only [mem_range, ite_eq_right_iff, one_ne_zero, imp_false]
    exact Iff.rfl
  unfold BQ; rw [hl, hf0]
  constructor
  · rintro ⟨⟨hF, hD⟩, h0⟩
    have hmin : ∀ i < n, Fx (gd π) n i → M ≤ gd π i := by
      intro i hi hFi
      by_contra hlt
      rcases lt_trichotomy i q with h | rfl | h
      · exact h0 i h hFi
      · omega
      · have := LR_of_Fx hFi q h; omega
    refine ⟨?_, hF, hmin⟩
    rintro ⟨a, ha, b, hb, c, hc, hbc, h1, h2, hFa⟩
    have := hmin a ha hFa
    have := hD b hb c hc hbc (by omega) (by omega)
    omega
  · rintro ⟨hC, hF, hmin⟩
    refine ⟨⟨hF, ?_⟩, ?_⟩
    · intro i hi i' hi' hii h1 h2
      rcases lt_trichotomy (gd π i') (gd π i) with h | h | h
      · exact h
      · exact absurd (gd_inj hπ hi' hi h) (by omega)
      · exact absurd ⟨q, hq, i, hi, i', hi', hii, by omega, h, hF⟩ hC
    · intro i hi hFi
      have := hmin i (by omega) hFi
      have := LR_of_Fx hF i hi
      omega

/-- Each avoider is counted once: with no fixed point, or at its smallest fixed point. -/
lemma av23_split {n : ℕ} {π : List ℕ} (hπ : π ∈ PS 0 n) :
    (if ¬ C23 (gd π) n then 1 else 0) = (if fix π = 0 then 1 else 0) +
      ∑ M ∈ range n, (if BQ M π ∧ fB M π = 0 then 1 else 0) := by
  have hl := length_of_mem_PS hπ
  have hfix : fix π = 0 ↔ NoFix (gd π) n := by
    unfold fix fixBelow NoFix; rw [hl, sum_eq_zero_iff]
    simp only [mem_range, ite_eq_right_iff, one_ne_zero, imp_false]
  have hval : ∀ i < n, gd π i < n := by
    intro i hi
    have := (mem_PS.1 hπ).mem_iff.1 (List.getElem_mem (show i < π.length by omega))
    rw [gd_lt (by omega)]; simp at this; omega
  have hidx : ∀ i < n, π.idxOf (gd π i) = i := fun i hi =>
    idxOf_eq_of_gd (nodup_of_mem_PS hπ) (by omega) rfl
  rw [sum_congr rfl fun M hM => by rw [if_congr (BQ_iff hπ (mem_range.1 hM)) rfl rfl]]
  by_cases hN : NoFix (gd π) n
  · have hC : ¬ C23 (gd π) n := fun ⟨a, ha, _, _, _, _, _, _, _, hFa⟩ => hN a ha hFa
    have hs : ∑ M ∈ range n, (if ¬ C23 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧
        ∀ i < n, Fx (gd π) n i → M ≤ gd π i then 1 else 0) = 0 := by
      refine sum_eq_zero fun M hM => ?_
      rw [if_neg]
      rintro ⟨-, hF, -⟩
      exact hN _ (idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (by simp at hM; omega)) hF
    rw [if_pos hC, if_pos (hfix.2 hN), hs]
  · rw [if_neg (fun h => hN (hfix.1 h)), zero_add]
    -- the smallest fixed value
    have hex : ∃ v, ∃ i < n, Fx (gd π) n i ∧ gd π i = v := by
      unfold NoFix at hN; simp only [not_forall, not_not] at hN
      obtain ⟨i, hi, hF⟩ := hN
      exact ⟨_, i, hi, hF, rfl⟩
    classical
    let M0 := Nat.find hex
    obtain ⟨i0, hi0, hF0, hv0⟩ := Nat.find_spec hex
    have hv0' : gd π i0 = M0 := hv0
    have hmin0 : ∀ i < n, Fx (gd π) n i → M0 ≤ gd π i := fun i hi hF =>
      Nat.find_min' hex ⟨i, hi, hF, rfl⟩
    have hM0 : M0 < n := by rw [← hv0']; exact hval i0 hi0
    rw [sum_eq_single_of_mem M0 (mem_range.2 hM0)]
    · have hq0 : π.idxOf M0 = i0 := by rw [← hv0']; exact hidx i0 hi0
      by_cases hC : C23 (gd π) n
      · simp [hC]
      · rw [if_pos hC, if_pos ⟨hC, by rw [hq0]; exact hF0, hmin0⟩]
    · intro M _ hne
      rw [if_neg]
      rintro ⟨-, hF, hmin⟩
      have hq := idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (show M < 0 + n by simp at *; omega)
      have h1 := hmin i0 hi0 hF0
      have h2 := hmin0 _ hq hF
      rw [gd_idxOf hπ (Nat.zero_le M) (show M < 0 + n by omega)] at h2
      exact hne (by omega)

lemma length_av23 (n : ℕ) : (av23 n).length = ∑ π ∈ PS 0 n, (if ¬ C23 (gd π) n then 1 else 0) := by
  have hnd := (List.nodup_permutations _ (List.nodup_range (n := n))).filter
    (fun π => decide ¬ C23 (gd π) π.length)
  rw [av23, ← List.toFinset_card_of_nodup hnd, card_eq_sum_ones]
  rw [show (List.filter (fun π => decide ¬ C23 (gd π) π.length) (List.range n).permutations).toFinset =
    (PS 0 n).filter (fun π => ¬ C23 (gd π) n) by
      ext π; simp only [List.mem_toFinset, List.mem_filter, mem_filter, PS, List.mem_permutations,
        ← List.range_eq_range', decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.length_eq, List.length_range] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.length_eq, List.length_range]⟩]
  rw [sum_filter]

/-- `B j N` is the `f = 0` part of the label distribution. -/
lemma B_eq_sum_cB (j N : ℕ) : B j N = ∑ a ∈ range (j + 1 + N), (cB N j a 0 : ℤ) := by
  have hz : ∀ a ∈ Ico (j + 1) (j + 1 + N), (cB N j a 0 : ℤ) = 0 := by
    intro a ha; rw [mem_Ico] at ha; simp [cB, Nat.choose_eq_zero_of_lt (show j < a by omega)]
  rw [← sum_range_add_sum_Ico _ (show j + 1 ≤ j + 1 + N by omega), sum_eq_zero hz, add_zero,
    ← sum_range_reflect]
  unfold B cB
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  have hr : ∀ r ∈ range (j + 1), ((j.choose (j - r) * numDerangements (j - r) * N.ascFactorial (j - (j - r))
      : ℕ) : ℤ) = (j.choose r : ℤ) * ((N + r - 1).choose r : ℤ) * r.factorial * d (j - r) := by
    intro r hr
    have hr' : r ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [Nat.choose_symm hr', show j - (j - r) = r by omega, Nat.ascFactorial_eq_factorial_mul_choose', d]
    push_cast; ring
  rw [sum_congr rfl hr]
  split_ifs with hN
  · subst hN
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro r _ hr
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp
  · rfl

/-- The avoiders whose smallest fixed point is `M` number `B M (n-1-M)`. -/
lemma sum_bot23 {n M : ℕ} (hM : M < n) :
    ((∑ π ∈ PS 0 n, (if BQ M π ∧ fB M π = 0 then 1 else 0) : ℕ) : ℤ) = B M (n - 1 - M) := by
  rw [B_eq_sum_cB]
  have hPS : n = M + 1 + (n - 1 - M) := by omega
  have : ∑ π ∈ PS 0 n, (if BQ M π ∧ fB M π = 0 then 1 else 0) =
      ∑ a ∈ range (M + 1 + (n - 1 - M)), ∑ π ∈ PS 0 n,
        (if BQ (0 + M) π ∧ qB (0 + M) π = a ∧ fB (0 + M) π = 0 then 1 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun π hπ => ?_
    rw [zero_add]
    by_cases h : BQ M π ∧ fB M π = 0
    · rw [if_pos h, sum_eq_single_of_mem (qB M π)]
      · simp [h]
      · rw [mem_range, ← hPS]; exact idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (by omega)
      · intro a _ ha; simp [Ne.symm ha]
    · rw [if_neg h]; symm; refine sum_eq_zero fun a _ => ?_
      rw [if_neg]; tauto
  rw [this, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  have hP : PS 0 n = PS 0 (M + 1 + (n - 1 - M)) := by rw [← hPS]
  rw [hP, card_BQ (n - 1 - M) M 0 a 0]

/-- **Zhou-Yu Theorem 5.5**, on the literal definition of the pattern. -/
theorem card_av23 (n : ℕ) : ((av23 n).length : ℤ) = T55 n := by
  rw [length_av23]
  rw [sum_congr rfl fun π hπ => av23_split hπ, sum_add_distrib, sum_comm]
  have h0 := card_fix n 0 0
  rw [Nat.choose_zero_right, one_mul, Nat.sub_zero] at h0
  rw [h0, T55, Nat.cast_add, Nat.cast_sum, d]
  congr 1
  rw [sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  refine sum_congr rfl fun M hM => ?_
  rw [mem_range] at hM
  rw [show 1 + M - 1 = M by omega, show n - (1 + M) = n - 1 - M by omega]
  exact sum_bot23 hM

end ArrowCompanion
