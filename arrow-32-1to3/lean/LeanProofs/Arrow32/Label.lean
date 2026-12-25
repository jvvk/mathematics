import LeanProofs.Arrow32.Insert
import LeanProofs.Arrow32.Walks

/-!
# Labels (Lemma 4): the word of right-to-left minima, and the sum over valid gaps

`lab p n g` lists the types of the right-to-left minima at positions `g, g+1, …, n-1`
(`C` = also a left-to-right maximum, `N` = not). Inserting `z` at a valid gap gives label `C :: w`
(front) or `N :: lab p n g` (other gaps), and the sum of `φ` over the valid gaps is
`φ (C :: w) + ∑_j φ (rewriteAt w j)`: exactly one step of `walks`.
-/

namespace Arrow32

open L

instance (p : ℕ → ℕ) (n i : ℕ) : Decidable (RL p n i) :=
  decidable_of_iff (∀ j < n, i < j → p i < p j)
    ⟨fun h j hij hjn => h j hjn hij, fun h j hjn hij => h j hij hjn⟩

/-- Type of position `i`. -/
def ty (p : ℕ → ℕ) (i : ℕ) : L := if LR p i then C else N

/-- Types of the right-to-left minima at positions `g, …, n-1`. -/
def lab (p : ℕ → ℕ) (n g : ℕ) : List L :=
  (List.range' g (n - g)).filterMap fun i => if RL p n i then some (ty p i) else none

lemma lab_of_le (p : ℕ → ℕ) {n g : ℕ} (h : n ≤ g) : lab p n g = [] := by
  simp [lab, Nat.sub_eq_zero_of_le h]

lemma lab_succ (p : ℕ → ℕ) {n g : ℕ} (h : g < n) :
    lab p n g = (if RL p n g then [ty p g] else []) ++ lab p n (g + 1) := by
  unfold lab
  rw [show n - g = (n - (g + 1)) + 1 by omega, List.range'_succ, List.filterMap_cons]
  split_ifs <;> simp

section ins
variable {p : ℕ → ℕ} {n g z : ℕ} (hg : g ≤ n) (hz : ∀ i < n, z < p i)
include hg hz

lemma ty_ins_up {i : ℕ} (hi : i < n) : ty (ins g z p) (up g i) = ty p i := by
  simp only [ty, LR_ins_up hg hz hi]

/-- Positions at or after the gap keep their labels. -/
lemma lab_ins_up : ∀ k, k ≤ n - g → lab (ins g z p) (n + 1) (g + 1 + (n - g - k)) = lab p n (g + (n - g - k))
  | 0, _ => by rw [lab_of_le _ (by omega), lab_of_le _ (by omega)]
  | k + 1, hk => by
    have hi : g + (n - g - (k + 1)) < n := by omega
    have hup : up g (g + (n - g - (k + 1))) = g + 1 + (n - g - (k + 1)) := by
      rw [up, if_neg (by omega)]; omega
    rw [lab_succ _ (by omega), lab_succ _ hi, ← hup]
    simp only [RL_ins_up hg hz hi, ty_ins_up hg hz hi, show g ≤ g + (n - g - (k + 1)) by omega, true_and]
    rw [hup]
    have e1 : g + 1 + (n - g - (k + 1)) + 1 = g + 1 + (n - g - k) := by omega
    have e2 : g + (n - g - (k + 1)) + 1 = g + (n - g - k) := by omega
    rw [e1, e2, lab_ins_up k (by omega)]

lemma lab_ins_g : lab (ins g z p) (n + 1) g = (if g = 0 then C else N) :: lab p n g := by
  rw [lab_succ _ (by omega), if_pos (RL_ins_g hg hz)]
  have h1 := lab_ins_up hg hz (n - g) le_rfl
  simp only [Nat.sub_self, add_zero] at h1
  rw [h1]
  simp [ty, LR_ins_g_iff hg hz]

lemma lab_ins_zero : lab (ins g z p) (n + 1) 0 = (if g = 0 then C else N) :: lab p n g := by
  have : ∀ k, k ≤ g → lab (ins g z p) (n + 1) (g - k) = lab (ins g z p) (n + 1) g := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [lab_succ _ (by omega), ← ih (by omega), show g - (k + 1) + 1 = g - k by omega]
      have : ¬ RL (ins g z p) (n + 1) (g - (k + 1)) := by
        have h := RL_ins_up hg hz (i := g - (k + 1)) (by omega)
        rw [show up g (g - (k + 1)) = g - (k + 1) by rw [up, if_pos (by omega)]] at h
        rw [h]; omega
      simp [this]
  rw [← lab_ins_g hg hz, ← this g le_rfl, Nat.sub_self]

end ins

/-- One step of the sum over right-to-left minima. -/
lemma sum_rewriteAt_step (φ : List L → ℕ) (p : ℕ → ℕ) {n h : ℕ} (hh : h < n) :
    ∑ j ∈ Finset.range (lab p n h).length, φ (rewriteAt (lab p n h) j) =
      (if RL p n h then φ (N :: if LR p h then lab p n (h + 1) else lab p n h) else 0) +
      ∑ j ∈ Finset.range (lab p n (h + 1)).length, φ (rewriteAt (lab p n (h + 1)) j) := by
  by_cases hR : RL p n h
  · have hl : lab p n h = ty p h :: lab p n (h + 1) := by rw [lab_succ p hh, if_pos hR]; rfl
    rw [if_pos hR]
    conv_lhs => rw [hl]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [rewriteAt]
    rw [add_comm]
    congr 1
    by_cases hL : LR p h
    · simp [ty, hL, rewriteAt]
    · simp [ty, hL, rewriteAt, hl]
  · rw [if_neg hR, zero_add, lab_succ p hh, if_neg hR, List.nil_append]

/-- `∑_j φ(rewriteAt w j)` over the label from position `h` on, as a sum over positions. -/
lemma sum_rewriteAt (φ : List L → ℕ) (p : ℕ → ℕ) (n : ℕ) : ∀ k, k ≤ n →
    ∑ j ∈ Finset.range (lab p n (n - k)).length, φ (rewriteAt (lab p n (n - k)) j) =
      ∑ i ∈ Finset.Ico (n - k) n,
        if RL p n i then φ (N :: if LR p i then lab p n (i + 1) else lab p n i) else 0
  | 0, _ => by simp [lab_of_le p (le_refl n)]
  | k + 1, hk => by
    rw [sum_rewriteAt_step φ p (by omega), show n - (k + 1) + 1 = n - k by omega,
      sum_rewriteAt φ p n k (by omega)]
    conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot (show n - (k + 1) < n by omega),
      show n - (k + 1) + 1 = n - k by omega]

instance (p : ℕ → ℕ) (n g : ℕ) : Decidable (Valid p n g) := by unfold Valid; infer_instance

/-- A cut point is followed by a left-to-right maximum, so the two kinds of non-front gap differ. -/
lemma LR_succ_of_cut (p : ℕ → ℕ) {n i : ℕ} (hL : LR p i) (hR : RL p n i) (hi : i + 1 < n) :
    LR p (i + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j i with h | h
  · exact (hL j h).trans (hR (i + 1) (by omega) hi)
  · rw [show j = i + 1 - 1 by omega]; exact hR (i + 1) (by omega) hi

/-- **The valid gaps carry one step of the walk recursion.** -/
theorem sum_valid (φ : List L → ℕ) {p : ℕ → ℕ} {n z : ℕ} (hz : ∀ i < n, z < p i) :
    ∑ g ∈ Finset.range (n + 1), (if Valid p n g then φ (lab (ins g z p) (n + 1) 0) else 0) =
      φ (C :: lab p n 0) +
        ∑ j ∈ Finset.range (lab p n 0).length, φ (rewriteAt (lab p n 0) j) := by
  rw [Finset.sum_range_succ', if_pos (show Valid p n 0 from Or.inl rfl), lab_ins_zero (Nat.zero_le n) hz, if_pos rfl,
    add_comm]
  congr 1
  have h0 := sum_rewriteAt φ p n n le_rfl
  rw [Nat.sub_self] at h0
  rw [h0, Finset.range_eq_Ico]
  -- pointwise split of each valid non-front gap
  have hpt : ∀ i ∈ Finset.Ico 0 n,
      (if Valid p n (i + 1) then φ (lab (ins (i + 1) z p) (n + 1) 0) else 0) =
        (if RL p n i ∧ LR p i then φ (N :: lab p n (i + 1)) else 0) +
        (if i + 1 < n ∧ RL p n (i + 1) ∧ ¬ LR p (i + 1) then φ (N :: lab p n (i + 1)) else 0) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [lab_ins_zero (g := i + 1) (by omega) hz, if_neg (show i + 1 ≠ 0 by omega)]
    simp only [Valid, Nat.add_sub_cancel, show i + 1 ≠ 0 by omega, false_or, Nat.succ_pos, true_and]
    by_cases hA : LR p i ∧ RL p n i
    · have hB : ¬ (i + 1 < n ∧ RL p n (i + 1) ∧ ¬ LR p (i + 1)) :=
        fun h => h.2.2 (LR_succ_of_cut p hA.1 hA.2 h.1)
      rw [if_pos (Or.inl hA), if_pos ⟨hA.2, hA.1⟩, if_neg hB, add_zero]
    · have hA' : ¬ (RL p n i ∧ LR p i) := fun h => hA ⟨h.2, h.1⟩
      by_cases hB : i + 1 < n ∧ RL p n (i + 1) ∧ ¬ LR p (i + 1)
      · have hV : (LR p i ∧ RL p n i) ∨ (i + 1 < n ∧ ¬ LR p (i + 1) ∧ RL p n (i + 1)) :=
          Or.inr ⟨hB.1, hB.2.2, hB.2.1⟩
        rw [if_pos hV, if_neg hA', if_pos hB, zero_add]
      · have hV : ¬ ((LR p i ∧ RL p n i) ∨ (i + 1 < n ∧ ¬ LR p (i + 1) ∧ RL p n (i + 1))) := by
          rintro (h | h)
          · exact hA h
          · exact hB ⟨h.1, h.2.2, h.2.1⟩
        rw [if_neg hV, if_neg hA', if_neg hB]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hpt2 : ∀ i ∈ Finset.Ico 0 n,
      (if RL p n i then φ (N :: if LR p i then lab p n (i + 1) else lab p n i) else 0) =
        (if RL p n i ∧ LR p i then φ (N :: lab p n (i + 1)) else 0) +
        (if RL p n i ∧ ¬ LR p i then φ (N :: lab p n i) else 0) := by
    intro i _
    by_cases hR : RL p n i <;> by_cases hL : LR p i <;> simp [hR, hL]
  rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib]
  congr 1
  -- reindex the `N`-type gaps
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [← Finset.range_eq_Ico]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => if RL p (m + 1) i ∧ ¬ LR p i then _ else 0)]
    simp only [show ¬ (m + 1 < m + 1) by omega, false_and, if_false, add_zero, LR_zero, not_true_eq_false,
      and_false]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h : RL p (m + 1) (i + 1) ∧ ¬ LR p (i + 1)
    · rw [if_pos ⟨by omega, h.1, h.2⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), if_neg h]

end Arrow32
