import LeanProofs.ArrowCompanion.ClassA

/-!
# Zhou-Yu Theorem 3.1 on the literal definition: `|S_n(12; 3→3)| = T31 n`

Start (no small value yet) from `M σ`: `M` must come first, and the stretch is all of `σ`, with `fix σ`
fixed points to cover. Inserting the `N` small values one at a time (`sum_AQ_step`) and grouping `σ` by
`fix σ` (`card_fix`) gives `∑_f C(j, f) d_{j-f} C(N - f + j, j) = A j N`. An avoider either has no fixed
point (`d_n`) or is counted at its largest fixed point.
-/

open Finset Arrow32

namespace ArrowCompanion

/-- The start: no small value; `M` must be first. -/
lemma sum_AQ_base (K M j : ℕ) :
    ∑ π ∈ PS M (j + 1), (if AQ M M π then w K (rA M M π) (uA M M π) else 0) =
      ∑ σ ∈ PS (M + 1) j, w K j (fix σ) := by
  rw [sum_PS_insert (fun π => if AQ M M π then w K (rA M M π) (uA M M π) else 0)]
  refine sum_congr rfl fun σ hσ => ?_
  have hl := length_of_mem_PS hσ
  have hz := lt_gd_of_mem_PS hσ
  rw [hl] at hz
  have hidx : ∀ g ≤ j, (σ.insertIdx g M).idxOf M = g := fun g hg =>
    idxOf_eq_of_gd (nodup_of_mem_PS (mem_PS_insertIdx hσ hg)) (by rw [length_insertIdx_PS hσ hg]; omega)
      (by rw [gd_insertIdx σ (by omega), ins_g])
  have hAQ : ∀ g ≤ j, AQ M M (σ.insertIdx g M) ↔ g = 0 := by
    intro g hg
    unfold AQ sA
    rw [hidx g hg, length_insertIdx_PS hσ hg, gd_insertIdx σ (by omega), Fx_ins_g hg hz]
    simp only [lt_irrefl, if_false, Nat.not_lt_zero, false_imp_iff, imp_true_iff, and_true]
    constructor
    · exact fun h => h.2
    · intro h0
      refine ⟨fun i hi i' hi' _ _ h => ?_, h0⟩
      rcases pos_cases hg hi' with rfl | ⟨t, ht, rfl, -⟩
      · rw [ins_g] at h; omega
      · rw [ins_up] at h; have := hz t ht; omega
  rw [sum_eq_single_of_mem 0 (by simp)]
  · rw [if_pos ((hAQ 0 (by omega)).2 rfl)]
    have hs : sA M M (σ.insertIdx 0 M) = 0 := by simp [sA]
    have hp : gd (σ.insertIdx 0 M) = ins 0 M (gd σ) := gd_insertIdx σ (Nat.zero_le _) M
    have hl' : (σ.insertIdx 0 M).length = j + 1 := length_insertIdx_PS hσ (by omega)
    have hsh : ∀ i, ins 0 M (gd σ) (i + 1) = gd σ i := fun i => by simp [ins]
    have hr : rA M M (σ.insertIdx 0 M) = j := by
      unfold rA Rc
      rw [hs, hl', hp, sum_eq_sum_Ico_succ_bot (by omega), ← sum_Ico_add' (c := 1), Nat.Ico_zero_eq_range]
      beta_reduce
      rw [ins_g, if_neg (lt_irrefl M), zero_add]
      rw [sum_congr rfl fun i hi => by rw [hsh, if_pos (hz i (by simp at hi; omega))]]
      simp
    have hu : uA M M (σ.insertIdx 0 M) = fix σ := by
      unfold uA Uc fix fixBelow
      rw [hs, hl', hp, hl, sum_eq_sum_Ico_succ_bot (by omega), ← sum_Ico_add' (c := 1),
        Nat.Ico_zero_eq_range]
      beta_reduce
      rw [ins_g, if_neg (fun h => lt_irrefl M h.1), zero_add]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hF' : Fx (ins 0 M (gd σ)) (j + 1) (i + 1) ↔ Fx (gd σ) j i := by
        have := Fx_ins_up (show 0 ≤ j by omega) hz (z := M) hi
        rw [show up 0 i = i + 1 by simp [up]] at this
        rw [this]; simp
      rw [hsh]
      by_cases hFi : Fx (gd σ) j i
      · rw [if_pos ⟨hz i hi, hF'.2 hFi⟩, if_pos hFi]
      · rw [if_neg (fun h => hFi (hF'.1 h.2)), if_neg hFi]
    rw [hr, hu]
  · intro g hg hg0
    rw [if_neg (fun h => hg0 ((hAQ g (by simp at hg; omega)).1 h))]

/-- **Inserting the `N` small values.** -/
theorem sum_AQ (j : ℕ) : ∀ N k K, ∑ π ∈ PS k (N + 1 + j),
    (if AQ k (k + N) π then w K (rA k (k + N) π) (uA k (k + N) π) else 0) =
      ∑ σ ∈ PS (k + N + 1) j, w (K + N) j (fix σ)
  | 0, k, K => by
    rw [show 0 + 1 + j = j + 1 by omega]
    simp only [Nat.add_zero]
    exact sum_AQ_base K k j
  | N + 1, k, K => by
    rw [show N + 1 + 1 + j = (N + 1 + j) + 1 by omega,
      sum_AQ_step K (k := k) (M := k + (N + 1)) (m := N + 1 + j) (by omega) (by omega),
      show k + (N + 1) = k + 1 + N by omega, sum_AQ j N (k + 1) (K + 1),
      show k + 1 + N + 1 = k + (N + 1) + 1 by omega, show K + 1 + N = K + (N + 1) by omega]

lemma fix_le (σ : List ℕ) : fix σ ≤ σ.length := by
  unfold fix fixBelow
  calc ∑ i ∈ range σ.length, (if Fx (gd σ) σ.length i then 1 else 0) ≤ ∑ i ∈ range σ.length, 1 :=
        sum_le_sum fun i _ => by split_ifs <;> omega
    _ = σ.length := by simp

/-- `A j N` from the fixed-point distribution of `σ` and the gap count. -/
lemma A_eq_sum_fix (j N : ℕ) : A j N = ∑ σ ∈ PS (N + 1) j, (w N j (fix σ) : ℤ) := by
  have hg : ∀ σ ∈ PS (N + 1) j, (w N j (fix σ) : ℤ) =
      ∑ f ∈ range (j + 1), (if fix σ = f then 1 else 0) * (w N j f : ℤ) := by
    intro σ hσ
    rw [sum_eq_single_of_mem (fix σ)]
    · simp
    · have := fix_le σ; rw [length_of_mem_PS hσ] at this; simp; omega
    · intro f _ hf; simp [Ne.symm hf]
  rw [sum_congr rfl hg, sum_comm]
  simp only [← sum_mul]
  have hc : ∀ f ∈ range (j + 1), (∑ σ ∈ PS (N + 1) j, ((if fix σ = f then 1 else 0 : ℕ) : ℤ)) =
      ((j.choose f * numDerangements (j - f) : ℕ) : ℤ) := by
    intro f _; rw [← card_fix j (N + 1) f]; push_cast; rfl
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc
  rw [sum_congr rfl fun f hf => by rw [hc f hf], A, ← sum_range_reflect]
  refine sum_congr rfl fun f hf => ?_
  have hf' : f ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hf)
  rw [show j + 1 - 1 - f = j - f by omega, Nat.choose_symm hf', d, w]
  split_ifs with h
  · rw [show N + (j - f) = N - f + j by omega]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (show N + (j - f) < j by omega)]; simp

/-- **Zhou-Yu's description of the class**, at the largest fixed point `M`. -/
lemma AQ_iff {n M : ℕ} {π : List ℕ} (hπ : π ∈ PS 0 n) (hM : M < n) :
    (AQ 0 M π ∧ uA 0 M π = 0) ↔ (¬ C12 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧
      ∀ i < n, Fx (gd π) n i → gd π i ≤ M) := by
  have hl := length_of_mem_PS hπ
  have hq := idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (by omega)
  have hpq := gd_idxOf hπ (Nat.zero_le M) (show M < 0 + n by omega)
  have hu0 : uA 0 M π = 0 ↔ ∀ i ∈ Ico (sA 0 M π) n, ¬ (M < gd π i ∧ Fx (gd π) n i) := by
    unfold uA Uc; rw [hl, sum_eq_zero_iff]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  have hsn : sA 0 M π ≤ n := by
    unfold sA; split_ifs
    · have := idxOf_lt_of_mem_PS hπ le_rfl (show 0 < 0 + n by omega); omega
    · omega
  unfold AQ; rw [hl, hu0]
  constructor
  · rintro ⟨⟨hS, hF, hc⟩, hu⟩
    have hmax : ∀ i < n, Fx (gd π) n i → gd π i ≤ M := by
      intro i hi hFi
      by_contra hlt
      rcases Nat.lt_or_ge i (sA 0 M π) with h | h
      · exact hc i h (by omega) hFi
      · exact hu i (mem_Ico.2 ⟨h, hi⟩) ⟨by omega, hFi⟩
    refine ⟨?_, hF, hmax⟩
    rintro ⟨a, ha, b, hb, c, hc', hab, h1, h2, hFc⟩
    have := hmax c hc' hFc
    have := hS a ha b hb hab (by omega) (by omega)
    omega
  · rintro ⟨hC, hF, hmax⟩
    refine ⟨⟨fun i hi i' hi' hii a b => ?_, hF, fun i _ hb hFi => ?_⟩, fun i hi h => ?_⟩
    · rcases lt_trichotomy (gd π i') (gd π i) with h | h | h
      · exact h
      · exact absurd (gd_inj hπ hi' hi h) (by omega)
      · exact absurd ⟨i, hi, i', hi', π.idxOf M, hq, hii, h, by omega, hF⟩ hC
    · have := hmax i (by omega) hFi; omega
    · have := hmax i (mem_Ico.1 hi).2 h.2; omega

/-- Each avoider is counted once: with no fixed point, or at its largest fixed point. -/
lemma av12_split {n : ℕ} {π : List ℕ} (hπ : π ∈ PS 0 n) :
    (if ¬ C12 (gd π) n then 1 else 0) = (if fix π = 0 then 1 else 0) +
      ∑ M ∈ range n, (if AQ 0 M π ∧ uA 0 M π = 0 then 1 else 0) := by
  have hl := length_of_mem_PS hπ
  have hfix : fix π = 0 ↔ NoFix (gd π) n := by
    unfold fix fixBelow NoFix; rw [hl, sum_eq_zero_iff]
    simp only [mem_range, ite_eq_right_iff, one_ne_zero, imp_false]
  have hval : ∀ i < n, gd π i < n := by
    intro i hi; have := gd_bounds hπ hi; omega
  have hidx : ∀ i < n, π.idxOf (gd π i) = i := fun i hi =>
    idxOf_eq_of_gd (nodup_of_mem_PS hπ) (by omega) rfl
  rw [sum_congr rfl fun M hM => by rw [if_congr (AQ_iff hπ (mem_range.1 hM)) rfl rfl]]
  by_cases hN : NoFix (gd π) n
  · have hC : ¬ C12 (gd π) n := fun ⟨_, _, _, _, c, hc, _, _, _, hFc⟩ => hN c hc hFc
    have hs : ∑ M ∈ range n, (if ¬ C12 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧
        ∀ i < n, Fx (gd π) n i → gd π i ≤ M then 1 else 0) = 0 := by
      refine sum_eq_zero fun M hM => ?_
      rw [if_neg]
      rintro ⟨-, hF, -⟩
      exact hN _ (idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (by simp at hM; omega)) hF
    rw [if_pos hC, if_pos (hfix.2 hN), hs]
  · rw [if_neg (fun h => hN (hfix.1 h)), zero_add]
    -- the largest fixed value
    let P : ℕ → Prop := fun v => ∃ i < n, Fx (gd π) n i ∧ gd π i = v
    have hex : ∃ i < n, Fx (gd π) n i := by
      unfold NoFix at hN; simp only [not_forall, not_not] at hN
      obtain ⟨i, hi, hF⟩ := hN; exact ⟨i, hi, hF⟩
    obtain ⟨i1, hi1, hF1⟩ := hex
    classical
    let M0 := Nat.findGreatest P n
    have hP0 : P M0 := Nat.findGreatest_spec (P := P) (show gd π i1 ≤ n by have := hval i1 hi1; omega)
      ⟨i1, hi1, hF1, rfl⟩
    obtain ⟨i0, hi0, hF0, hv0⟩ := hP0
    have hmax0 : ∀ i < n, Fx (gd π) n i → gd π i ≤ M0 := fun i hi hF =>
      Nat.le_findGreatest (show gd π i ≤ n by have := hval i hi; omega) ⟨i, hi, hF, rfl⟩
    have hM0 : M0 < n := by rw [← hv0]; exact hval i0 hi0
    rw [sum_eq_single_of_mem M0 (mem_range.2 hM0)]
    · have hq0 : π.idxOf M0 = i0 := by rw [← hv0]; exact hidx i0 hi0
      by_cases hC : C12 (gd π) n
      · simp [hC]
      · rw [if_pos hC, if_pos ⟨hC, by rw [hq0]; exact hF0, hmax0⟩]
    · intro M hMm hne
      rw [mem_range] at hMm
      rw [if_neg]
      rintro ⟨-, hF, hmax⟩
      have hq := idxOf_lt_of_mem_PS hπ (Nat.zero_le M) (show M < 0 + n by omega)
      have h1 := hmax i0 hi0 hF0
      have h2 := hmax0 _ hq hF
      rw [gd_idxOf hπ (Nat.zero_le M) (show M < 0 + n by omega)] at h2
      exact hne (by omega)

lemma length_av12 (n : ℕ) : (av12 n).length = ∑ π ∈ PS 0 n, (if ¬ C12 (gd π) n then 1 else 0) := by
  have hnd := (List.nodup_permutations _ (List.nodup_range (n := n))).filter
    (fun π => decide ¬ C12 (gd π) π.length)
  rw [av12, ← List.toFinset_card_of_nodup hnd, card_eq_sum_ones]
  rw [show (List.filter (fun π => decide ¬ C12 (gd π) π.length) (List.range n).permutations).toFinset =
    (PS 0 n).filter (fun π => ¬ C12 (gd π) n) by
      ext π; simp only [List.mem_toFinset, List.mem_filter, mem_filter, PS, List.mem_permutations,
        ← List.range_eq_range', decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.length_eq, List.length_range] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1.length_eq, List.length_range]⟩]
  rw [sum_filter]

/-- The avoiders whose largest fixed point is `M` number `A (n-1-M) M`. -/
lemma sum_top12 {n M : ℕ} (hM : M < n) :
    ((∑ π ∈ PS 0 n, (if AQ 0 M π ∧ uA 0 M π = 0 then 1 else 0) : ℕ) : ℤ) = A (n - 1 - M) M := by
  rw [A_eq_sum_fix]
  have hP : PS 0 n = PS 0 (M + 1 + (n - 1 - M)) := by congr 1; omega
  have : ∑ π ∈ PS 0 n, (if AQ 0 M π ∧ uA 0 M π = 0 then 1 else 0) =
      ∑ π ∈ PS 0 n, (if AQ 0 (0 + M) π then w 0 (rA 0 (0 + M) π) (uA 0 (0 + M) π) else 0) := by
    refine sum_congr rfl fun π _ => ?_
    rw [zero_add]
    by_cases h : AQ 0 M π
    · by_cases hu : uA 0 M π = 0
      · simp [h, hu, w]
      · simp [h, hu, w]
    · simp [h]
  rw [this, hP, sum_AQ (n - 1 - M) M 0 0, Nat.cast_sum]
  simp only [zero_add]

/-- **Zhou-Yu Theorem 3.1**, on the literal definition of the pattern. -/
theorem card_av12 (n : ℕ) : ((av12 n).length : ℤ) = T31 n := by
  rw [length_av12]
  rw [sum_congr rfl fun π hπ => av12_split hπ, sum_add_distrib, sum_comm]
  have h0 := card_fix n 0 0
  rw [Nat.choose_zero_right, one_mul, Nat.sub_zero] at h0
  rw [h0, T31, Nat.cast_add, Nat.cast_sum, d]
  congr 1
  rw [sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  refine sum_congr rfl fun M hM => ?_
  rw [mem_range] at hM
  rw [show n - (1 + M) = n - 1 - M by omega, show 1 + M - 1 = M by omega]
  exact sum_top12 hM

end ArrowCompanion
