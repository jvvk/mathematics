import LeanProofs.SymplecticBPD.Crossing

/-!
# Reduced BPDs

* `crossCount_eq_sum`: the sweep count of crossings of `c, d` is the number of cells where they cross.
* `totalCross_eq`: the number of cross tiles is the sum over pairs `c < d` of their crossing counts.
* `totalCross_ge` and `reduced_iff`: the number of cross tiles is at least the number of inversions of `π`, with
  equality exactly when no two pipes cross twice (`Reduced`).
-/

namespace SymplecticBPD

open Finset

/-- No two pipes cross twice. -/
def Reduced (n : ℕ) (g : Grid) : Prop :=
  ∀ c d, 1 ≤ c → c < d → d ≤ n → crossCount n g c d ≤ 1

/-- The number of cross tiles. -/
def totalCross (n : ℕ) (g : Grid) : ℕ :=
  ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if g i k = .cross then 1 else 0

/-- The number of inversions of `π`. -/
def inv (n : ℕ) (g : Grid) : ℕ :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c < d ∧ π n g d < π n g c then 1 else 0

theorem rowCnt_eq_sum (n : ℕ) (g : Grid) (c d i : ℕ) :
    ∀ j, rowCnt n g c d i j = ∑ k ∈ Icc 1 j, if cdc n g c d i k then 1 else 0 := by
  intro j
  induction j with
  | zero => simp [rowCnt]
  | succ j ih => rw [rowCnt_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem below_eq_sum (n : ℕ) (g : Grid) (c d : ℕ) :
    ∀ k i, i = n - k → below n g c d i = ∑ i' ∈ Ioc i n, rowCnt n g c d i' n := by
  intro k
  induction k with
  | zero => intro i hi; subst hi; simp [below]
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge k n with hk | hk
    · have h1 := below_pred n g c d (i := i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      rw [h1, ih (i + 1) (by omega)]
      rw [show Ioc i n = insert (i + 1) (Ioc (i + 1) n) by
        ext x; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp), add_comm]
    · have hi0 : i = 0 := by omega
      have hk' := ih 0 (by omega)
      subst hi0
      have : n - (k + 1) = n - k := by omega
      rw [hk']

theorem crossCount_eq_sum (n : ℕ) (g : Grid) (c d : ℕ) :
    crossCount n g c d = ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if cdc n g c d i k then 1 else 0 := by
  unfold crossCount
  rw [below_eq_sum n g c d n 0 (by omega)]
  have : Ioc 0 n = Icc 1 n := by ext x; simp; omega
  rw [this]
  exact sum_congr rfl (fun i _ => rowCnt_eq_sum n g c d i n)

/-- The two pipes at a cross tile are different. -/
theorem cross_labels_ne {n : ℕ} {g : Grid} (hg : IsBPD n g) {i k : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (ht : g i k = .cross) : labH n g i (k - 1) ≠ labV n g i k := by
  have hk2 : 2 ≤ k := by
    by_contra h
    have := hg.left1 i hi hin
    obtain rfl : k = 1 := by omega
    rw [ht] at this; exact absurd this (by decide)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hP, -⟩ := inv_row hg (c := 1) (d := 2) le_rfl (by omega) (by omega) (by omega) (by omega) hi hin
    (inv_all hg le_rfl (by omega) (by omega) (by omega) (by omega) (n - i) i (by omega) hi) j (by omega)
  have hyr := labV_range hg hi hin (by omega) (by omega) (show (g i (j + 1)).bot = true by rw [ht]; rfl)
  have hxr := labH_range hg hi hin (by omega) (by omega)
    (show (g i j).rgt = true by rw [hg.hmatch i j hi hin (by omega) (by omega), ht]; rfl)
  rw [(front_split n g i j (by omega)).1, nz_mid,
    nz_eq_self (L := [labH n g i j, labV n g i (j + 1)]) (by intro a ha; simp at ha; omega)] at hP
  have hnd := hP.nodup_iff.mpr List.nodup_range'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hnd
  rw [List.nodup_append] at hnd
  have := hnd.2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at this
  exact this.1.1

/-- Each cross tile is a crossing of exactly one pair `c < d`. -/
theorem cell_pairs {n : ℕ} {g : Grid} (hg : IsBPD n g) {i k : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c < d then (if cdc n g c d i k then 1 else 0) else 0) =
      if g i k = .cross then 1 else 0 := by
  by_cases ht : g i k = .cross
  · simp only [ht, ↓reduceIte]
    have hne := cross_labels_ne hg hi hin hk hkn ht
    set v := labV n g i k
    set h := labH n g i (k - 1)
    have hk2 : 2 ≤ k := by
      by_contra hc
      have := hg.left1 i hi hin
      obtain rfl : k = 1 := by omega
      rw [ht] at this; exact absurd this (by decide)
    have hvr : 1 ≤ v ∧ v ≤ n := labV_range hg hi hin hk hkn (by rw [ht]; rfl)
    have hhr : 1 ≤ h ∧ h ≤ n := labH_range hg hi hin (by omega) (by omega)
      (by rw [hg.hmatch i (k - 1) hi hin (by omega) (by omega), show k - 1 + 1 = k by omega, ht]; rfl)
    have key : ∀ c d, (if c < d then (if cdc n g c d i k then 1 else 0) else 0) =
        if c = min v h then (if d = max v h then 1 else 0) else 0 := by
      intro c d
      simp only [cdc, ht, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      by_cases h1 : c = min v h <;> by_cases h2 : d = max v h <;> simp only [h1, h2, ↓reduceIte] <;>
        split_ifs <;> first | rfl | omega
    simp only [key]
    rw [sum_congr rfl (fun x _ => show (∑ y ∈ Icc 1 n, if x = min v h then (if y = max v h then 1 else 0) else 0)
        = if x = min v h then (∑ y ∈ Icc 1 n, if y = max v h then 1 else 0) else 0 by split_ifs <;> simp)]
    rw [sum_ite_eq' (Icc 1 n) (min v h), sum_ite_eq' (Icc 1 n) (max v h)]
    have h1 : min v h ∈ Icc 1 n := by simp; omega
    have h2 : max v h ∈ Icc 1 n := by simp; omega
    simp [h1, h2]
  · simp only [ht, ↓reduceIte]
    apply sum_eq_zero; intro c _; apply sum_eq_zero; intro d _
    simp [cdc, ht]

/-- The number of cross tiles is the sum of the crossing counts of all pairs. -/
theorem totalCross_eq {n : ℕ} {g : Grid} (hg : IsBPD n g) :
    totalCross n g = ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c < d then crossCount n g c d else 0 := by
  unfold totalCross
  have : ∀ c d, (if c < d then crossCount n g c d else 0) =
      ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if c < d then (if cdc n g c d i k then 1 else 0) else 0 := by
    intro c d; split_ifs <;> simp [crossCount_eq_sum]
  simp only [this]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun k hk =>
    (cell_pairs hg (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).symm))]
  -- reorder the four sums
  set F : ℕ → ℕ → ℕ → ℕ → ℕ := fun c d i k => if c < d then (if cdc n g c d i k then 1 else 0) else 0
  show ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, F c d i k =
    ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, F c d i k
  calc ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, F c d i k
      = ∑ i ∈ Icc 1 n, ∑ c ∈ Icc 1 n, ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 n, F c d i k :=
        sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ i ∈ Icc 1 n, ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, F c d i k :=
        sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑ c ∈ Icc 1 n, ∑ i ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, F c d i k := sum_comm
    _ = ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, F c d i k :=
        sum_congr rfl (fun _ _ => sum_comm)

/-- Per pair: the crossing count is at least the inversion indicator, with the same parity. -/
theorem pair_bound {n : ℕ} {g : Grid} (hg : IsBPD n g) {c d : ℕ} (hc : 1 ≤ c) (hcd : c < d) (hdn : d ≤ n) :
    (if π n g d < π n g c then 1 else 0) ≤ crossCount n g c d ∧
    (crossCount n g c d ≤ 1 ↔ crossCount n g c d = if π n g d < π n g c then 1 else 0) := by
  have hpar := crossParity hg hc (by omega) (by omega) hdn (by omega)
  have hne : π n g c ≠ π n g d := by
    intro h
    have := congrArg (w n g) h
    rw [w_pi hg hc (by omega), w_pi hg (by omega) hdn] at this; omega
  split_ifs with hinv
  · have : crossCount n g c d % 2 = 1 := by
      have : ¬ (π n g c < π n g d ↔ c < d) := fun h => absurd (h.mpr hcd) (by omega)
      omega
    omega
  · have : crossCount n g c d % 2 = 0 := hpar.mp (by constructor <;> intro <;> omega)
    omega

/-- **Crossing count.** A BPD has at least `ℓ(π)` cross tiles. -/
theorem totalCross_ge {n : ℕ} {g : Grid} (hg : IsBPD n g) : inv n g ≤ totalCross n g := by
  rw [totalCross_eq hg, inv]
  refine sum_le_sum (fun c hc => sum_le_sum (fun d hd => ?_))
  have hc' := mem_Icc.mp hc; have hd' := mem_Icc.mp hd
  by_cases hcd : c < d
  · have h1 := (pair_bound hg hc'.1 hcd hd'.2).1
    by_cases hp : π n g d < π n g c
    · simp only [hcd, hp, and_self, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hcd, hp, and_false, ↓reduceIte]; exact Nat.zero_le _
  · simp [hcd]

/-- **Reducedness.** A BPD has exactly `ℓ(π)` cross tiles iff no two pipes cross twice. -/
theorem reduced_iff {n : ℕ} {g : Grid} (hg : IsBPD n g) : totalCross n g = inv n g ↔ Reduced n g := by
  have hterm : ∀ c ∈ Icc 1 n, ∀ d ∈ Icc 1 n,
      (if c < d ∧ π n g d < π n g c then 1 else 0) ≤ (if c < d then crossCount n g c d else 0) := by
    intro c hc d hd
    have hc' := mem_Icc.mp hc; have hd' := mem_Icc.mp hd
    by_cases hcd : c < d
    · have h1 := (pair_bound hg hc'.1 hcd hd'.2).1
      by_cases hp : π n g d < π n g c
      · simp only [hcd, hp, and_self, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hcd, hp, and_false, ↓reduceIte]; exact Nat.zero_le _
    · simp [hcd]
  rw [totalCross_eq hg, inv]
  constructor
  · intro heq c d hc hcd hdn
    -- equality of sums of termwise-ordered terms forces termwise equality
    have hall := (sum_eq_sum_iff_of_le (fun c hc => sum_le_sum (fun d hd => hterm c hc d hd))).mp heq.symm
    have hrow := hall c (by simp; omega)
    have hcell := (sum_eq_sum_iff_of_le (fun d hd => hterm c (by simp; omega) d hd)).mp hrow d
      (by simp; omega)
    by_cases hp : π n g d < π n g c
    · simp only [hcd, hp, and_self, ↓reduceIte] at hcell; omega
    · simp only [hcd, hp, and_false, ↓reduceIte] at hcell; omega
  · intro hred
    refine sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => ?_))
    have hc' := mem_Icc.mp hc; have hd' := mem_Icc.mp hd
    by_cases hcd : c < d
    · have := (pair_bound hg hc'.1 hcd hd'.2).2.mp (hred c d hc'.1 hcd hd'.2)
      simp only [hcd, ↓reduceIte]; rw [this]
      by_cases hp : π n g d < π n g c <;> simp [hp]
    · simp [hcd]

end SymplecticBPD
