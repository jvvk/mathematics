import LeanProofs.ArrowCompanion.Patterns

/-!
# Zhou-Yu Theorem 5.5: `(23; 1→1)`, by the smallest fixed point

Zhou-Yu's description: if `M` is the smallest fixed point of `θ⁻¹(π)`, the values above `M` appear in
decreasing order to its right, the values below `M` either sit left of `M` (where they form a permutation
whose `θ⁻¹` has no fixed point) or are spread among the larger values. The family `BQ M` drops the
"no fixed point left of `M`" condition: `M` is fixed and the values above `M` decrease. Inserting a new
minimum (a new small value) keeps the family, except right after `M`, and moves the two labels

* `qB`: the position of `M`, i.e. how many small values lie left of `M`;
* `fB`: the number of fixed points of `θ⁻¹` left of `M`

exactly as in `Fix` (left of `M`) or not at all (right of `M`). So the labels are distributed as
`C(j, a) · C(a, f) d_{a-f} · N(N+1)⋯(N+j-a-1)`, and `f = 0` gives Zhou-Yu's summand.
-/

open Finset Arrow32

namespace ArrowCompanion

/-- The values above `M` appear in decreasing order. -/
def Dec (M : ℕ) (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ i' < n, i < i' → M < p i → M < p i' → p i' < p i

instance (M : ℕ) (p : ℕ → ℕ) (n : ℕ) : Decidable (Dec M p n) := by unfold Dec; infer_instance

/-- The family: `M` is a fixed point of `θ⁻¹`, and the values above `M` decrease. -/
def BQ (M : ℕ) (π : List ℕ) : Prop := Fx (gd π) π.length (π.idxOf M) ∧ Dec M (gd π) π.length

instance (M : ℕ) (π : List ℕ) : Decidable (BQ M π) := by unfold BQ; infer_instance

/-- Position of `M`. -/
def qB (M : ℕ) (π : List ℕ) : ℕ := π.idxOf M

/-- Fixed points of `θ⁻¹` left of `M`. -/
def fB (M : ℕ) (π : List ℕ) : ℕ := fixBelow (gd π) π.length (π.idxOf M)

lemma gd_lt {π : List ℕ} {i : ℕ} (hi : i < π.length) : gd π i = π[i] := by
  unfold gd; exact List.getD_eq_getElem _ _ hi

lemma nodup_of_mem_PS {k m : ℕ} {π : List ℕ} (h : π ∈ PS k m) : π.Nodup :=
  (mem_PS.1 h).nodup_iff.2 (List.nodup_range' _)

lemma idxOf_eq_of_gd {π : List ℕ} (hnd : π.Nodup) {i M : ℕ} (hi : i < π.length) (h : gd π i = M) :
    π.idxOf M = i := by
  rw [gd_lt hi] at h; rw [← h]; exact hnd.idxOf_getElem i hi

lemma idxOf_lt_of_mem_PS {k m M : ℕ} {π : List ℕ} (h : π ∈ PS k m) (h1 : k ≤ M) (h2 : M < k + m) :
    π.idxOf M < m := by
  have : M ∈ π := (mem_PS.1 h).mem_iff.2 (by rw [List.mem_range'_1]; omega)
  have := List.idxOf_lt_length_iff.2 this
  rwa [length_of_mem_PS h] at this

lemma gd_idxOf {k m M : ℕ} {π : List ℕ} (h : π ∈ PS k m) (h1 : k ≤ M) (h2 : M < k + m) :
    gd π (π.idxOf M) = M := by
  have hM : M ∈ π := (mem_PS.1 h).mem_iff.2 (by rw [List.mem_range'_1]; omega)
  rw [gd_lt (List.idxOf_lt_length_iff.2 hM), List.getElem_idxOf]

lemma mem_PS_insertIdx {k m g : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m) (hg : g ≤ m) :
    σ.insertIdx g k ∈ PS k (m + 1) := by
  have hl := length_of_mem_PS hσ
  rw [mem_PS]; refine (List.perm_insertIdx k σ (by omega)).trans ?_
  rw [List.range'_succ]; exact (mem_PS.1 hσ).cons k

lemma length_insertIdx_PS {k m g : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m) (hg : g ≤ m) :
    (σ.insertIdx g k).length = m + 1 := by
  rw [List.length_insertIdx, if_pos (by rw [length_of_mem_PS hσ]; omega), length_of_mem_PS hσ]

/-- `M` moves to `up g q`. -/
lemma idxOf_insertIdx {k m g M : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m) (hg : g ≤ m)
    (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m) :
    (σ.insertIdx g k).idxOf M = up g (σ.idxOf M) := by
  have hq := idxOf_lt_of_mem_PS hσ h1 h2
  have hl := length_of_mem_PS hσ
  apply idxOf_eq_of_gd (nodup_of_mem_PS (mem_PS_insertIdx hσ hg))
  · rw [length_insertIdx_PS hσ hg]; unfold up; split_ifs <;> omega
  · rw [gd_insertIdx σ (by omega), ins_up, gd_idxOf hσ h1 h2]

/-- Inserting a value `z ≤ M` does not touch the order of the values above `M`. -/
lemma Dec_ins {M g z n : ℕ} {p : ℕ → ℕ} (hg : g ≤ n) (hzM : z ≤ M) :
    Dec M (ins g z p) (n + 1) ↔ Dec M p n := by
  constructor
  · intro h i hi i' hi' hii h1 h2
    have := h (up g i) (by unfold up; split_ifs <;> omega) (up g i') (by unfold up; split_ifs <;> omega)
      (up_lt_up.2 hii)
    rw [ins_up, ins_up] at this
    exact this h1 h2
  · intro h j hj j' hj' hjj h1 h2
    rcases pos_cases hg hj with rfl | ⟨i, hi, rfl, -⟩
    · rw [ins_g] at h1; omega
    rcases pos_cases hg hj' with rfl | ⟨i', hi', rfl, -⟩
    · rw [ins_g] at h2; omega
    rw [ins_up] at h1 ⊢; rw [ins_up] at h2 ⊢
    exact h i hi i' hi' (up_lt_up.1 hjj) h1 h2

/-- Splitting the gaps `0, …, m` at the position `q` of `M`. -/
lemma sum_split_gaps {X : Type*} [AddCommMonoid X] (F : ℕ → X) {q m : ℕ} (hq : q < m) :
    ∑ g ∈ range (m + 1), F g =
      F 0 + ∑ i ∈ range q, F (i + 1) + F (q + 1) + ∑ g ∈ Ico (q + 2) (m + 1), F g := by
  rw [← sum_range_add_sum_Ico _ (show q + 2 ≤ m + 1 by omega), sum_range_succ, sum_range_succ']
  abel

/-- **One insertion step on the family `BQ M`**, for one `σ`. -/
lemma sum_gaps_B (φ : ℕ → ℕ → ℕ) {k M m : ℕ} {σ : List ℕ} (hσ : σ ∈ PS (k + 1) m)
    (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m) :
    ∑ g ∈ range (m + 1), (if BQ M (σ.insertIdx g k) then
        φ (qB M (σ.insertIdx g k)) (fB M (σ.insertIdx g k)) else 0) =
      if BQ M σ then φ (qB M σ + 1) (fB M σ + 1) + fB M σ * φ (qB M σ + 1) (fB M σ - 1) +
        (qB M σ - fB M σ) * φ (qB M σ + 1) (fB M σ) + (m - 1 - qB M σ) * φ (qB M σ) (fB M σ)
      else 0 := by
  have hl := length_of_mem_PS hσ
  have hq := idxOf_lt_of_mem_PS hσ h1 h2
  have hz := lt_gd_of_mem_PS hσ
  rw [hl] at hz
  set q := σ.idxOf M with hqdef
  -- the three facts about one gap
  have hBQ : ∀ g ≤ m, BQ M (σ.insertIdx g k) ↔ BQ M σ ∧ q + 1 ≠ g := by
    intro g hg
    unfold BQ
    rw [length_insertIdx_PS hσ hg, gd_insertIdx σ (by omega), idxOf_insertIdx hσ hg h1 h2, ← hqdef,
      Fx_ins_up hg hz hq, Dec_ins hg (by omega), hl]
    tauto
  have hqI : ∀ g ≤ m, qB M (σ.insertIdx g k) = up g q := fun g hg => idxOf_insertIdx hσ hg h1 h2
  have hfI : ∀ g ≤ m, fB M (σ.insertIdx g k) +
      (if 0 < g ∧ g ≤ q ∧ Fx (gd σ) m (g - 1) then 1 else 0) = fB M σ + (if g = 0 then 1 else 0) := by
    intro g hg
    have := fixBelow_ins (p := gd σ) (z := k) hg hz hq.le
    unfold fB
    rw [length_insertIdx_PS hσ hg, gd_insertIdx σ (by omega), idxOf_insertIdx hσ hg h1 h2, hl]
    exact this
  by_cases hB : BQ M σ
  · rw [if_pos hB, sum_split_gaps _ hq]
    have hqB : qB M σ = q := rfl
    rw [hqB]
    -- gap 0
    have e0 : (if BQ M (σ.insertIdx 0 k) then φ (qB M (σ.insertIdx 0 k)) (fB M (σ.insertIdx 0 k))
        else 0) = φ (q + 1) (fB M σ + 1) := by
      rw [if_pos ((hBQ 0 (by omega)).2 ⟨hB, by omega⟩), hqI 0 (by omega)]
      have := hfI 0 (by omega)
      simp only [lt_irrefl, false_and, if_false, if_true, add_zero] at this
      rw [this]; simp [up]
    -- gaps 1, …, q
    have e1 : ∀ i ∈ range q, (if BQ M (σ.insertIdx (i + 1) k) then
        φ (qB M (σ.insertIdx (i + 1) k)) (fB M (σ.insertIdx (i + 1) k)) else 0) =
        if Fx (gd σ) m i then φ (q + 1) (fB M σ - 1) else φ (q + 1) (fB M σ) := by
      intro i hi
      rw [mem_range] at hi
      rw [if_pos ((hBQ (i + 1) (by omega)).2 ⟨hB, by omega⟩), hqI (i + 1) (by omega),
        show up (i + 1) q = q + 1 by simp [up]; omega]
      have := hfI (i + 1) (by omega)
      simp only [Nat.add_sub_cancel, show 0 < i + 1 by omega, show i + 1 ≤ q by omega, true_and,
        show i + 1 ≠ 0 by omega, if_false, add_zero] at this
      split_ifs at this ⊢ <;> congr 1 <;> omega
    -- gap q + 1 (right after `M`)
    have e2 : (if BQ M (σ.insertIdx (q + 1) k) then
        φ (qB M (σ.insertIdx (q + 1) k)) (fB M (σ.insertIdx (q + 1) k)) else 0) = 0 := by
      rw [if_neg (fun h => ((hBQ (q + 1) (by omega)).1 h).2 rfl)]
    -- gaps after `M`
    have e3 : ∀ g ∈ Ico (q + 2) (m + 1), (if BQ M (σ.insertIdx g k) then
        φ (qB M (σ.insertIdx g k)) (fB M (σ.insertIdx g k)) else 0) = φ q (fB M σ) := by
      intro g hg
      rw [mem_Ico] at hg
      rw [if_pos ((hBQ g (by omega)).2 ⟨hB, by omega⟩), hqI g (by omega),
        show up g q = q by simp [up]; omega]
      have := hfI g (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at this
      simp only [add_zero] at this; rw [this]
    rw [e0, sum_congr rfl e1, e2, sum_congr rfl e3, sum_range_ite, sum_const, Nat.card_Ico]
    have : ∑ i ∈ range q, (if Fx (gd σ) m i then 1 else 0) = fB M σ := by
      unfold fB; rw [hl]; rfl
    rw [this, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [show m + 1 - (q + 2) = m - 1 - q by omega]
    ring
  · rw [if_neg hB]
    refine sum_eq_zero fun g hg => ?_
    rw [if_neg (fun h => hB ((hBQ g (by simp at hg; omega)).1 h).1)]

/-- One insertion step on the family, summed over `σ`. -/
theorem sum_BQ_step (φ : ℕ → ℕ → ℕ) {k M m : ℕ} (h1 : k + 1 ≤ M) (h2 : M < k + 1 + m) :
    ∑ π ∈ PS k (m + 1), (if BQ M π then φ (qB M π) (fB M π) else 0) =
      ∑ σ ∈ PS (k + 1) m, (if BQ M σ then φ (qB M σ + 1) (fB M σ + 1) +
        fB M σ * φ (qB M σ + 1) (fB M σ - 1) + (qB M σ - fB M σ) * φ (qB M σ + 1) (fB M σ) +
          (m - 1 - qB M σ) * φ (qB M σ) (fB M σ) else 0) := by
  rw [sum_PS_insert (fun π => if BQ M π then φ (qB M π) (fB M π) else 0)]
  exact sum_congr rfl fun σ hσ => sum_gaps_B φ hσ h1 h2

/-- Inserting a new minimum `k` (still above `M`) keeps the values above `M` decreasing only at the end. -/
lemma Dec_ins_big {M g k n : ℕ} {p : ℕ → ℕ} (hg : g ≤ n) (hM : M < k) (hz : ∀ i < n, k < p i) :
    Dec M (ins g k p) (n + 1) ↔ Dec M p n ∧ g = n := by
  constructor
  · intro h
    refine ⟨fun i hi i' hi' hii h1 h2 => ?_, ?_⟩
    · have := h (up g i) (by unfold up; split_ifs <;> omega) (up g i')
        (by unfold up; split_ifs <;> omega) (up_lt_up.2 hii)
      rw [ins_up, ins_up] at this
      exact this h1 h2
    · by_contra hgn
      have := h g (by omega) (up g g) (by unfold up; split_ifs <;> omega)
        (by unfold up; split_ifs <;> omega)
      rw [ins_g, ins_up] at this
      have h3 := hz g (by omega)
      exact absurd (this hM (by omega)) (by omega)
  · rintro ⟨h, rfl⟩ j hj j' hj' hjj h1 h2
    rcases pos_cases hg hj with rfl | ⟨i, hi, rfl, -⟩
    · omega
    rcases pos_cases hg hj' with rfl | ⟨i', hi', rfl, -⟩
    · rw [ins_g, ins_up]; exact hz i hi
    rw [ins_up] at h1 ⊢; rw [ins_up] at h2 ⊢
    exact h i hi i' hi' (up_lt_up.1 hjj) h1 h2

/-- Exactly one arrangement of values all above `M` is decreasing. -/
lemma sum_Dec (M : ℕ) : ∀ N k, M < k →
    ∑ σ ∈ PS k N, (if Dec M (gd σ) σ.length then 1 else 0) = 1
  | 0, k, _ => by
    have : PS k 0 = {[]} := by ext π; simp [mem_PS]
    rw [this, sum_singleton, if_pos]
    intro i hi; simp at hi
  | N + 1, k, hk => by
    rw [sum_PS_insert (fun σ => if Dec M (gd σ) σ.length then 1 else 0)]
    refine Eq.trans ?_ (sum_Dec M N (k + 1) (by omega))
    refine sum_congr rfl fun σ hσ => ?_
    have hl := length_of_mem_PS hσ
    have hz := lt_gd_of_mem_PS hσ
    rw [hl] at hz
    have : ∀ g ∈ range (N + 1), (if Dec M (gd (σ.insertIdx g k)) (σ.insertIdx g k).length then 1 else 0)
        = if g = N then (if Dec M (gd σ) σ.length then 1 else 0) else 0 := by
      intro g hg
      rw [mem_range] at hg
      rw [length_insertIdx_PS hσ (by omega), gd_insertIdx σ (by omega)]
      simp only [Dec_ins_big (show g ≤ N by omega) hk hz, hl]
      by_cases h : g = N <;> simp [h]
    rw [sum_congr rfl this, sum_ite_eq' (range (N + 1)) N, if_pos (by simp)]

/-- The closed form of the label distribution. -/
def cB (N j a f : ℕ) : ℕ := j.choose a * (a.choose f * numDerangements (a - f)) * N.ascFactorial (j - a)

lemma cB_rec (N j a f : ℕ) : cB N (j + 1) a f =
    (if a = 0 then 0 else ((if f = 0 then 0 else cB N j (a - 1) (f - 1)) + (f + 1) * cB N j (a - 1) (f + 1)
      + (a - 1 - f) * cB N j (a - 1) f)) + (j + N - a) * cB N j a f := by
  unfold cB
  rcases a with _ | a
  · simp only [Nat.choose_zero_right, if_true, zero_add, Nat.sub_zero, Nat.ascFactorial_succ]
    ring
  · have hfd := fd_rec a f
    have hb : ((if f = 0 then 0 else j.choose (a + 1 - 1) * ((a + 1 - 1).choose (f - 1) *
          numDerangements (a + 1 - 1 - (f - 1))) * N.ascFactorial (j - (a + 1 - 1))) +
        (f + 1) * (j.choose (a + 1 - 1) * ((a + 1 - 1).choose (f + 1) *
          numDerangements (a + 1 - 1 - (f + 1))) * N.ascFactorial (j - (a + 1 - 1))) +
        (a + 1 - 1 - f) * (j.choose (a + 1 - 1) * ((a + 1 - 1).choose f *
          numDerangements (a + 1 - 1 - f)) * N.ascFactorial (j - (a + 1 - 1)))) =
        j.choose a * N.ascFactorial (j - a) * ((a + 1).choose f * numDerangements (a + 1 - f)) := by
      rw [hfd, Nat.add_sub_cancel]
      split_ifs <;> ring
    rw [if_neg (by omega), hb, Nat.choose_succ_succ', show j + 1 - (a + 1) = j - a by omega]
    rcases Nat.lt_or_ge j (a + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; ring
    · have : N.ascFactorial (j - a) = (j + N - (a + 1)) * N.ascFactorial (j - (a + 1)) := by
        rw [show j - a = (j - (a + 1)) + 1 by omega, Nat.ascFactorial_succ]
        congr 1; omega
      rw [this]; ring

/-- **The label distribution of the family.** With `j` small values (below `M = k + j`) and `N` large
ones, `C(j, a) C(a, f) d_{a-f} N(N+1)⋯(N+j-a-1)` members have `M` at position `a` and `f` fixed points
of `θ⁻¹` left of `M`. -/
theorem card_BQ (N : ℕ) : ∀ j k a f, ∑ π ∈ PS k (j + 1 + N),
    (if BQ (k + j) π ∧ qB (k + j) π = a ∧ fB (k + j) π = f then 1 else 0) = cB N j a f := by
  intro j
  induction j with
  | zero =>
    intro k a f
    rw [show 0 + 1 + N = N + 1 by omega,
      sum_PS_insert (fun π => if BQ (k + 0) π ∧ qB (k + 0) π = a ∧ fB (k + 0) π = f then 1 else 0)]
    have hσ : ∀ σ ∈ PS (k + 1) N, ∑ g ∈ range (N + 1),
        (if BQ (k + 0) (σ.insertIdx g k) ∧ qB (k + 0) (σ.insertIdx g k) = a ∧
          fB (k + 0) (σ.insertIdx g k) = f then 1 else 0) =
        if a = 0 ∧ f = 0 then (if Dec k (gd σ) σ.length then 1 else 0) else 0 := by
      intro σ hσ
      have hl := length_of_mem_PS hσ
      have hz := lt_gd_of_mem_PS hσ
      rw [hl] at hz
      have hg : ∀ g ∈ range (N + 1), (if BQ (k + 0) (σ.insertIdx g k) ∧ qB (k + 0) (σ.insertIdx g k) = a ∧
          fB (k + 0) (σ.insertIdx g k) = f then 1 else 0) =
          if g = 0 then (if a = 0 ∧ f = 0 then (if Dec k (gd σ) σ.length then 1 else 0) else 0) else 0 := by
        intro g hg
        rw [mem_range] at hg
        have hidx : (σ.insertIdx g k).idxOf k = g := by
          apply idxOf_eq_of_gd (nodup_of_mem_PS (mem_PS_insertIdx hσ (by omega)))
          · rw [length_insertIdx_PS hσ (by omega)]; omega
          · rw [gd_insertIdx σ (by omega), ins_g]
        simp only [BQ, qB, fB, Nat.add_zero, hidx, length_insertIdx_PS hσ (by omega : g ≤ N),
          gd_insertIdx σ (by omega : g ≤ σ.length)]
        simp only [Fx_ins_g (show g ≤ N by omega) hz, Dec_ins (show g ≤ N by omega) (le_refl k), hl]
        by_cases h0 : g = 0
        · subst h0; by_cases ha : a = 0 <;> by_cases hf : f = 0 <;> simp [ha, hf, fixBelow, eq_comm]
        · simp [h0]
      rw [sum_congr rfl hg, sum_ite_eq' (range (N + 1)) 0, if_pos (by simp)]
    rw [sum_congr rfl hσ, sum_ite_irrel, sum_const_zero]
    have hD : ∑ σ ∈ PS (k + 1) N, (if Dec k (gd σ) σ.length then 1 else 0) = 1 :=
      sum_Dec k N (k + 1) (by omega)
    rw [hD]
    unfold cB
    rcases a with _ | a <;> rcases f with _ | f <;> simp
  | succ j ih =>
    intro k a f
    rw [show j + 1 + 1 + N = (j + 1 + N) + 1 by omega]
    have hc : ∀ π ∈ PS k (j + 1 + N + 1),
        (if BQ (k + (j + 1)) π ∧ qB (k + (j + 1)) π = a ∧ fB (k + (j + 1)) π = f then 1 else 0) =
        if BQ (k + (j + 1)) π then
          (fun x y => if x = a ∧ y = f then 1 else 0) (qB (k + (j + 1)) π) (fB (k + (j + 1)) π) else 0 := by
      intro π _; by_cases h : BQ (k + (j + 1)) π <;> simp [h]
    rw [sum_congr rfl hc, sum_BQ_step (k := k) (M := k + (j + 1)) (m := j + 1 + N)
      (fun x y => if x = a ∧ y = f then 1 else 0) (by omega) (by omega)]
    have hσ : ∀ σ ∈ PS (k + 1) (j + 1 + N), (if BQ (k + (j + 1)) σ then
        (if qB (k + (j + 1)) σ + 1 = a ∧ fB (k + (j + 1)) σ + 1 = f then 1 else 0) +
        fB (k + (j + 1)) σ * (if qB (k + (j + 1)) σ + 1 = a ∧ fB (k + (j + 1)) σ - 1 = f then 1 else 0) +
        (qB (k + (j + 1)) σ - fB (k + (j + 1)) σ) *
          (if qB (k + (j + 1)) σ + 1 = a ∧ fB (k + (j + 1)) σ = f then 1 else 0) +
        (j + 1 + N - 1 - qB (k + (j + 1)) σ) *
          (if qB (k + (j + 1)) σ = a ∧ fB (k + (j + 1)) σ = f then 1 else 0) else 0) =
        (if a = 0 then 0 else ((if f = 0 then 0 else
          (if BQ (k + 1 + j) σ ∧ qB (k + 1 + j) σ = a - 1 ∧ fB (k + 1 + j) σ = f - 1 then 1 else 0)) +
          (f + 1) * (if BQ (k + 1 + j) σ ∧ qB (k + 1 + j) σ = a - 1 ∧ fB (k + 1 + j) σ = f + 1 then 1 else 0) +
          (a - 1 - f) * (if BQ (k + 1 + j) σ ∧ qB (k + 1 + j) σ = a - 1 ∧ fB (k + 1 + j) σ = f then 1 else 0)))
        + (j + N - a) * (if BQ (k + 1 + j) σ ∧ qB (k + 1 + j) σ = a ∧ fB (k + 1 + j) σ = f then 1 else 0) := by
      intro σ _
      rw [show k + (j + 1) = k + 1 + j by omega]
      by_cases hB : BQ (k + 1 + j) σ
      · simp only [hB, if_true, true_and]
        generalize qB (k + 1 + j) σ = q
        generalize fB (k + 1 + j) σ = c
        split_ifs <;> (try simp only [mul_one, mul_zero, add_zero, zero_add]) <;> omega
      · simp [hB]
    rw [sum_congr rfl hσ, sum_add_distrib, sum_ite_irrel, sum_const_zero, ← mul_sum]
    simp only [sum_add_distrib, ← mul_sum, sum_ite_irrel, sum_const_zero]
    simp only [ih (k + 1)]
    rw [cB_rec]

end ArrowCompanion
