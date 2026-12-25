import LeanProofs.ArrowCompanion.Gaps
import LeanProofs.ArrowCompanion.CountB

/-!
# Zhou-Yu Theorem 3.1: `(12; 3→3)`, by the largest fixed point

Zhou-Yu's description: if `M` is the largest fixed point of `θ⁻¹(π)`, the values below `M` appear in
decreasing order, and they are spread over the gap before `M` and the gaps after the larger values, every
gap after a fixed point of the larger values getting at least one. The family `AQ k M` is the state after
some of the small values have been inserted (all of them `≥ k`, the minimum): small values decreasing, `M`
fixed, and no larger fixed point left of the last small value (once passed, it can never be covered). The
weight `w K (rA) (uA)` counts the ways to finish with `K` more small values (`Gaps`). Inserting a new
minimum moves the weight from `K + 1` to `K` (`sum_AQ_step`).
-/

open Finset Arrow32

namespace ArrowCompanion

/-- The values below `M` appear in decreasing order. -/
def SmDec (M : ℕ) (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ i' < n, i < i' → p i < M → p i' < M → p i' < p i

instance (M : ℕ) (p : ℕ → ℕ) (n : ℕ) : Decidable (SmDec M p n) := by unfold SmDec; infer_instance

/-- The gaps up to and including the one right after the last small value (the minimum `k`, if `k < M`). -/
def sA (k M : ℕ) (π : List ℕ) : ℕ := if k < M then π.idxOf k + 1 else 0

/-- The family: small values decreasing, `M` fixed, no larger fixed point left of the last small value. -/
def AQ (k M : ℕ) (π : List ℕ) : Prop :=
  SmDec M (gd π) π.length ∧ Fx (gd π) π.length (π.idxOf M) ∧
    ∀ i < sA k M π, M < gd π i → ¬ Fx (gd π) π.length i

instance (k M : ℕ) (π : List ℕ) : Decidable (AQ k M π) := by unfold AQ; infer_instance

/-- Larger values right of the last small value. -/
def rA (k M : ℕ) (π : List ℕ) : ℕ := Rc (fun i => M < gd π i) π.length (sA k M π)

/-- Larger fixed points right of the last small value (still to be covered). -/
def uA (k M : ℕ) (π : List ℕ) : ℕ :=
  Uc (fun i => M < gd π i) (fun i => Fx (gd π) π.length i) π.length (sA k M π)

lemma gd_bounds {k m : ℕ} {π : List ℕ} (h : π ∈ PS k m) {i : ℕ} (hi : i < m) :
    k ≤ gd π i ∧ gd π i < k + m := by
  have hl := length_of_mem_PS h
  have := (mem_PS.1 h).mem_iff.1 (List.getElem_mem (show i < π.length by omega))
  rw [gd_lt (by omega)]; rw [List.mem_range'_1] at this; omega

section sigma

variable {k M m : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m) (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m)
include hσ h1 h2

/-- Small values lie left of `sA`. -/
lemma small_lt_sA (hS : SmDec M (gd σ) m) : ∀ i < m, gd σ i < M → i < sA (k + 1) M σ := by
  intro i hi hs
  have hb := gd_bounds hσ hi
  unfold sA
  split_ifs with hk
  · have ht := idxOf_lt_of_mem_PS hσ le_rfl (show k + 1 < k + 1 + m by omega)
    have hpt := gd_idxOf hσ le_rfl (show k + 1 < k + 1 + m by omega)
    by_contra hc
    have := hS _ ht i hi (by omega) (by omega) hs
    omega
  · omega

lemma sA_le : sA (k + 1) M σ ≤ m := by
  unfold sA; split_ifs
  · have := idxOf_lt_of_mem_PS hσ le_rfl (show k + 1 < k + 1 + m by omega); omega
  · omega

/-- The position right before `sA` holds a small value. -/
lemma small_sA_pred (hs : 0 < sA (k + 1) M σ) : gd σ (sA (k + 1) M σ - 1) < M := by
  unfold sA at hs ⊢
  split_ifs at hs ⊢ with hk
  · rw [Nat.add_sub_cancel, gd_idxOf hσ le_rfl (show k + 1 < k + 1 + m by omega)]; exact hk
  · omega

/-- `M` sits at `sA` (no small value after it) or left of the last small value. -/
lemma idxOf_M_cases (hF : Fx (gd σ) m (σ.idxOf M)) (hS : SmDec M (gd σ) m) :
    σ.idxOf M = sA (k + 1) M σ ∨ σ.idxOf M + 1 < sA (k + 1) M σ := by
  have hq := idxOf_lt_of_mem_PS hσ h1 h2
  have hpq := gd_idxOf hσ h1 h2
  have hle : σ.idxOf M ≤ sA (k + 1) M σ := by
    by_contra hc
    have hsm := sA_le hσ h1 h2
    have := LR_of_Fx hF (sA (k + 1) M σ) (by omega)
    rw [hpq] at this
    have := small_lt_sA hσ h1 h2 hS _ (by omega) this
    omega
  rcases hle.eq_or_lt with h | h
  · exact Or.inl h
  · right
    by_contra hc
    have he : σ.idxOf M = sA (k + 1) M σ - 1 := by omega
    have := small_sA_pred hσ h1 h2 (by omega)
    rw [← he, hpq] at this
    omega

/-- Right of `sA`, every position holds `M` or a larger value. -/
lemma big_of_ge_sA (hS : SmDec M (gd σ) m) {i : ℕ} (hi : i < m) (hs : sA (k + 1) M σ ≤ i)
    (hne : i ≠ σ.idxOf M) : M < gd σ i := by
  rcases Nat.lt_trichotomy (gd σ i) M with h | h | h
  · have := small_lt_sA hσ h1 h2 hS i hi h; omega
  · exact absurd (gd_inj hσ hi (idxOf_lt_of_mem_PS hσ h1 h2) (h.trans (gd_idxOf hσ h1 h2).symm)) hne
  · exact h

end sigma

section insert

variable {k M m g : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m) (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m)
  (hg : g ≤ m)
include hσ h1 h2 hg

lemma sA_insertIdx : sA k M (σ.insertIdx g k) = g + 1 := by
  unfold sA
  rw [if_pos (by omega)]
  congr 1
  apply idxOf_eq_of_gd (nodup_of_mem_PS (mem_PS_insertIdx hσ hg))
  · rw [length_insertIdx_PS hσ hg]; omega
  · rw [gd_insertIdx σ (by rw [length_of_mem_PS hσ]; omega), ins_g]

lemma SmDec_ins : SmDec M (ins g k (gd σ)) (m + 1) ↔
    SmDec M (gd σ) m ∧ ∀ i < m, gd σ i < M → i < g := by
  have hz := lt_gd_of_mem_PS hσ
  rw [length_of_mem_PS hσ] at hz
  constructor
  · intro h
    refine ⟨fun i hi i' hi' hii a b => ?_, fun i hi hs => ?_⟩
    · have := h (up g i) (by unfold up; split_ifs <;> omega) (up g i')
        (by unfold up; split_ifs <;> omega) (up_lt_up.2 hii)
      rw [ins_up, ins_up] at this; exact this a b
    · by_contra hc
      have := h g (by omega) (up g i) (by unfold up; split_ifs <;> omega)
        (by unfold up; split_ifs <;> omega)
      rw [ins_g, ins_up] at this
      have := this (by omega) hs
      have := hz i hi
      omega
  · rintro ⟨h, hlt⟩ j hj j' hj' hjj a b
    rcases pos_cases hg hj with rfl | ⟨i, hi, rfl, -⟩
    · rcases pos_cases hg hj' with rfl | ⟨i', hi', rfl, -⟩
      · omega
      · rw [ins_up] at b
        have := hlt i' hi' b
        unfold up at hjj; split_ifs at hjj <;> omega
    · rcases pos_cases hg hj' with rfl | ⟨i', hi', rfl, -⟩
      · rw [ins_g, ins_up]; exact hz i hi
      · rw [ins_up] at a ⊢; rw [ins_up] at b ⊢
        exact h i hi i' hi' (up_lt_up.1 hjj) a b

/-- After the insertion, the stretch right of the last small value starts at old position `g`. -/
lemma rA_insertIdx : rA k M (σ.insertIdx g k) = Rc (fun i => M < gd σ i) m g := by
  unfold rA Rc
  rw [sA_insertIdx hσ h1 h2 hg, length_insertIdx_PS hσ hg, gd_insertIdx σ (by rw [length_of_mem_PS hσ]; omega),
    ← sum_Ico_add' (c := 1)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  rw [show i + 1 = up g i by simp [up]; omega]
  beta_reduce
  rw [ins_up]

lemma uA_insertIdx : uA k M (σ.insertIdx g k) =
    Uc (fun i => M < gd σ i) (fun i => Fx (gd σ) m i) m g := by
  have hz := lt_gd_of_mem_PS hσ
  rw [length_of_mem_PS hσ] at hz
  unfold uA Uc
  rw [sA_insertIdx hσ h1 h2 hg, length_insertIdx_PS hσ hg, gd_insertIdx σ (by rw [length_of_mem_PS hσ]; omega),
    ← sum_Ico_add' (c := 1)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Ico] at hi
  have hu : i + 1 = up g i := by simp [up]; omega
  rw [hu]
  beta_reduce
  rw [ins_up]
  have := Fx_ins_up hg hz (p := gd σ) (z := k) hi.2
  by_cases hb : M < gd σ i
  · by_cases hF : Fx (gd σ) m i
    · rw [if_pos ⟨hb, this.2 ⟨hF, by omega⟩⟩, if_pos ⟨hb, hF⟩]
    · rw [if_neg (fun h => hF (this.1 h.2).1), if_neg (fun h => hF h.2)]
  · rw [if_neg (fun h => hb h.1), if_neg (fun h => hb h.1)]

/-- **When the insertion stays in the family.** -/
lemma AQ_insertIdx (hA : AQ (k + 1) M σ) : AQ k M (σ.insertIdx g k) ↔
    sA (k + 1) M σ ≤ g ∧ g ≠ σ.idxOf M + 1 ∧
      Ok (fun i => M < gd σ i) (fun i => Fx (gd σ) m i) (sA (k + 1) M σ) g := by
  have hl := length_of_mem_PS hσ
  have hz := lt_gd_of_mem_PS hσ
  rw [hl] at hz
  have hq := idxOf_lt_of_mem_PS hσ h1 h2
  obtain ⟨hS, hF, hc⟩ := hA
  rw [hl] at hS hF hc
  unfold AQ
  rw [sA_insertIdx hσ h1 h2 hg, length_insertIdx_PS hσ hg, gd_insertIdx σ (by omega),
    idxOf_insertIdx hσ hg h1 h2, SmDec_ins hσ h1 h2 hg, Fx_ins_up hg hz hq]
  constructor
  · rintro ⟨⟨-, hlt⟩, ⟨-, hne⟩, hc'⟩
    have hsg : sA (k + 1) M σ ≤ g := by
      by_contra hc2
      have := hlt _ (by have := sA_le hσ h1 h2; omega) (small_sA_pred hσ h1 h2 (by omega))
      omega
    refine ⟨hsg, fun h => hne h.symm, fun i hi hs hig hbf => ?_⟩
    have := hc' (up g i) (by unfold up; split_ifs <;> omega)
    rw [ins_up, Fx_ins_up hg hz (by omega)] at this
    exact this hbf.1 ⟨hbf.2, by omega⟩
  · rintro ⟨hsg, hne, hok⟩
    refine ⟨⟨hS, fun i hi hs => (small_lt_sA hσ h1 h2 hS i hi hs).trans_le hsg⟩, ⟨hF, fun h => hne h.symm⟩,
      fun j hj hb hFj => ?_⟩
    rcases pos_cases hg (show j < m + 1 by omega) with rfl | ⟨i, hi, rfl, -⟩
    · rw [ins_g] at hb; omega
    rw [ins_up] at hb
    rw [Fx_ins_up hg hz hi] at hFj
    have hig : i < g := by unfold up at hj; split_ifs at hj <;> omega
    by_cases his : i < sA (k + 1) M σ
    · exact hc i his hb hFj.1
    · exact hok i hig (by omega) (by omega) ⟨hb, hFj.1⟩

lemma AQ_of_insertIdx (h : AQ k M (σ.insertIdx g k)) : AQ (k + 1) M σ := by
  have hl := length_of_mem_PS hσ
  have hz := lt_gd_of_mem_PS hσ
  rw [hl] at hz
  have hq := idxOf_lt_of_mem_PS hσ h1 h2
  unfold AQ at h ⊢
  rw [sA_insertIdx hσ h1 h2 hg, length_insertIdx_PS hσ hg, gd_insertIdx σ (by omega),
    idxOf_insertIdx hσ hg h1 h2, SmDec_ins hσ h1 h2 hg, Fx_ins_up hg hz hq] at h
  obtain ⟨⟨hS, hlt⟩, ⟨hF, -⟩, hc'⟩ := h
  rw [hl]
  refine ⟨hS, hF, fun i hi hb hFi => ?_⟩
  have hsg : sA (k + 1) M σ ≤ g := by
    by_contra hc2
    have := hlt _ (by have := sA_le hσ h1 h2; omega) (small_sA_pred hσ h1 h2 (by omega))
    omega
  have := hc' (up g i) (by unfold up; split_ifs <;> omega)
  rw [ins_up, Fx_ins_up hg hz (by omega)] at this
  refine this hb ⟨hFi, fun he => ?_⟩
  -- `i = g - 1 = sA - 1` holds a small value
  have := small_sA_pred hσ h1 h2 (by omega)
  rw [show sA (k + 1) M σ - 1 = i by omega] at this
  omega

end insert

/-- **One insertion step on the family `AQ`, for one `σ`.** -/
lemma sum_gaps_A (K : ℕ) {k M m : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m)
    (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m) :
    ∑ g ∈ range (m + 1), (if AQ k M (σ.insertIdx g k) then
        w K (rA k M (σ.insertIdx g k)) (uA k M (σ.insertIdx g k)) else 0) =
      if AQ (k + 1) M σ then w (K + 1) (rA (k + 1) M σ) (uA (k + 1) M σ) else 0 := by
  have hl := length_of_mem_PS hσ
  by_cases hA : AQ (k + 1) M σ
  · rw [if_pos hA]
    have hA' := hA
    obtain ⟨hS, hF, -⟩ := hA'
    rw [hl] at hS hF
    set s := sA (k + 1) M σ with hs
    have hsm : s ≤ m := sA_le hσ h1 h2
    have hq := idxOf_lt_of_mem_PS hσ h1 h2
    set B : ℕ → Prop := fun i => M < gd σ i
    set F : ℕ → Prop := fun i => Fx (gd σ) m i
    have hterm : ∀ g ∈ range (m + 1), (if AQ k M (σ.insertIdx g k) then
        w K (rA k M (σ.insertIdx g k)) (uA k M (σ.insertIdx g k)) else 0) =
        if s ≤ g ∧ (g ≠ σ.idxOf M + 1 ∧ Ok B F s g) then w K (Rc B m g) (Uc B F m g) else 0 := by
      intro g hg
      rw [mem_range] at hg
      rw [if_congr (AQ_insertIdx hσ h1 h2 (by omega) hA) rfl rfl, rA_insertIdx hσ h1 h2 (by omega),
        uA_insertIdx hσ h1 h2 (by omega)]
    rw [sum_congr rfl hterm, ← sum_range_add_sum_Ico _ (show s ≤ m + 1 by omega),
      sum_eq_zero (fun g hg => by rw [if_neg]; simp at hg; omega), zero_add]
    have hsr : rA (k + 1) M σ = Rc B m s := by unfold rA; rw [hl]
    have hsu : uA (k + 1) M σ = Uc B F m s := by unfold uA; rw [hl]
    rw [hsr, hsu]
    rcases idxOf_M_cases hσ h1 h2 hF hS with hqs | hqs <;> rw [← hs] at hqs
    · -- `M` right after the last small value: the gap after `M` is forbidden
      rw [← tele_M B F K m (x := s) (by omega) (by simp only [B]; rw [← hqs, gd_idxOf hσ h1 h2]; omega)
        (fun i hi hin => big_of_ge_sA hσ h1 h2 hS hin (by omega) (by omega))]
      refine sum_congr rfl fun g hg => ?_
      rw [mem_Ico] at hg
      rw [← hqs]
      congr 1
      apply propext; constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    · -- `M` left of the last small value: every later position holds a larger value
      rw [← tele B F m (m - s) s rfl hsm
        (fun i hi hin => big_of_ge_sA hσ h1 h2 hS hin hi (by omega)) K]
      refine sum_congr rfl fun g hg => ?_
      rw [mem_Ico] at hg
      congr 1
      apply propext; constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨by omega, by omega, h⟩
  · rw [if_neg hA]
    refine sum_eq_zero fun g hg => ?_
    rw [if_neg (fun h => hA (AQ_of_insertIdx hσ h1 h2 (by simp at hg; omega) h))]

/-- One insertion step on the family, summed over `σ`: one more small value to place. -/
theorem sum_AQ_step (K : ℕ) {k M m : ℕ} (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m) :
    ∑ π ∈ PS k (m + 1), (if AQ k M π then w K (rA k M π) (uA k M π) else 0) =
      ∑ σ ∈ PS (k + 1) m, (if AQ (k + 1) M σ then w (K + 1) (rA (k + 1) M σ) (uA (k + 1) M σ) else 0) := by
  rw [sum_PS_insert (fun π => if AQ k M π then w K (rA k M π) (uA k M π) else 0)]
  exact sum_congr rfl fun σ hσ => sum_gaps_A K hσ h1 h2

end ArrowCompanion
