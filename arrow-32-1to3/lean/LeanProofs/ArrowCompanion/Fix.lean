import LeanProofs.Arrow32.Count

/-!
# Fixed points of `θ⁻¹`: the distribution `C(j, f) d_{j-f}`

Zhou-Yu (proof of Theorem 3.1) count the permutations `σ` of `j` letters whose `σ̂ = θ⁻¹(σ)` has exactly
`f` fixed points as `C(j, f) d_{j-f}`: choose the fixed points, arrange the rest as a derangement. Here this
is proved on the literal `θ⁻¹` of `Arrow32` by inserting a new minimum: at the front it is a new fixed
point; right after a fixed point it destroys that fixed point; anywhere else nothing changes.
-/

open Finset Arrow32

namespace ArrowCompanion

/-- Position `i` is a fixed point of `θ⁻¹`. -/
abbrev Fx (p : ℕ → ℕ) (n i : ℕ) : Prop := hat p n i = i

/-- Number of fixed points of `θ⁻¹` at positions `< q`. -/
def fixBelow (p : ℕ → ℕ) (n q : ℕ) : ℕ := ∑ i ∈ range q, if Fx p n i then 1 else 0

/-- Positions `< up g q` after an insertion at `g` are `g` (if `g ≤ q`) and the images of positions `< q`. -/
lemma sum_range_up {M : Type*} [AddCommMonoid M] (h : ℕ → M) (g : ℕ) :
    ∀ q, ∑ j ∈ range (up g q), h j = (if g ≤ q then h g else 0) + ∑ i ∈ range q, h (up g i)
  | 0 => by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [up]
    · simp [up, hg, show ¬ g ≤ 0 by omega]
  | q + 1 => by
    have ih := sum_range_up h g q
    rw [sum_range_succ (fun i => h (up g i))]
    rcases lt_trichotomy (q + 1) g with hq | hq | hq
    · have h1 : up g (q + 1) = q + 1 := by simp [up, hq]
      have h2 : up g q = q := by simp [up, show q < g by omega]
      rw [h2] at ih
      rw [h1, h2, sum_range_succ, ih, if_neg (show ¬ g ≤ q by omega),
        if_neg (show ¬ g ≤ q + 1 by omega)]
      simp
    · subst hq
      have h1 : up (q + 1) (q + 1) = q + 2 := by simp [up]
      have h2 : up (q + 1) q = q := by simp [up]
      rw [h2, if_neg (show ¬ q + 1 ≤ q by omega)] at ih
      rw [h1, h2, sum_range_succ, sum_range_succ, ih, if_pos le_rfl]
      abel
    · have hu : up g q = q + 1 := by simp [up, show ¬ q < g by omega]
      have hu' : up g (q + 1) = q + 2 := by simp [up, show ¬ q + 1 < g by omega]
      rw [hu, if_pos (show g ≤ q by omega)] at ih
      rw [hu', hu, sum_range_succ, ih, if_pos (show g ≤ q + 1 by omega)]
      abel

variable {p : ℕ → ℕ} {n g z : ℕ}

lemma Fx_ins_up (hg : g ≤ n) (hz : ∀ i < n, z < p i) {i : ℕ} (hi : i < n) :
    Fx (ins g z p) (n + 1) (up g i) ↔ Fx p n i ∧ i + 1 ≠ g := by
  by_cases hgi : i + 1 = g
  · have hup : up g i = g - 1 := by rw [up, if_pos (by omega)]; omega
    simp only [Fx, hup, hat_ins_before hg hz (by omega : 0 < g)]
    constructor
    · intro h; omega
    · rintro ⟨-, h⟩; exact absurd hgi h
  · simp only [Fx, hat_ins_up hg hz hi hgi]
    constructor
    · intro h
      refine ⟨?_, hgi⟩
      have := (show up g (hat p n i) = up g i from h)
      unfold up at this; split_ifs at this <;> omega
    · rintro ⟨h, -⟩; rw [h]

lemma Fx_ins_g (hg : g ≤ n) (hz : ∀ i < n, z < p i) : Fx (ins g z p) (n + 1) g ↔ g = 0 := by
  simp only [Fx]
  rw [hat_ins_g hg hz]
  split_ifs with h1 h2
  · constructor
    · intro h; omega
    · rintro rfl; exact absurd (LR_zero p) h1.2
  · simp [h2]
  · have := bh_le p (g - 1); omega

/-- **Transfer of the fixed-point count.** Inserting a new minimum at `g` adds a fixed point at the front
(`g = 0`) and removes the fixed point at `g - 1`, if there is one; `q` is any cut-off `≤ n`. -/
theorem fixBelow_ins (hg : g ≤ n) (hz : ∀ i < n, z < p i) {q : ℕ} (hq : q ≤ n) :
    fixBelow (ins g z p) (n + 1) (up g q) + (if 0 < g ∧ g ≤ q ∧ Fx p n (g - 1) then 1 else 0) =
      fixBelow p n q + (if g = 0 then 1 else 0) := by
  unfold fixBelow
  rw [sum_range_up]
  have h1 : ∀ i ∈ range q, (if Fx (ins g z p) (n + 1) (up g i) then 1 else 0) =
      (if Fx p n i then 1 else 0) - (if Fx p n i ∧ i + 1 = g then 1 else 0) := by
    intro i hi
    have := Fx_ins_up hg hz (p := p) (z := z) (show i < n by simp at hi; omega)
    by_cases h : Fx p n i <;> by_cases h' : i + 1 = g <;> simp_all
  have h2 : ∑ i ∈ range q, (if Fx p n i ∧ i + 1 = g then 1 else 0) =
      if 0 < g ∧ g ≤ q ∧ Fx p n (g - 1) then 1 else 0 := by
    by_cases hc : 0 < g ∧ g ≤ q
    · rw [sum_eq_single_of_mem (g - 1) (by simp; omega)]
      · by_cases hF : Fx p n (g - 1)
        · simp [hc, show g - 1 + 1 = g by omega]
        · simp [hF]
      · intro b _ hb
        simp only [ite_eq_right_iff, and_imp]
        intro _ h; omega
    · rw [if_neg (by tauto)]
      refine sum_eq_zero fun i hi => ?_
      simp only [ite_eq_right_iff, and_imp]
      intro _ h; simp at hi; omega
  have h3 : ∑ i ∈ range q, (if Fx p n i then 1 else 0) =
      ∑ i ∈ range q, ((if Fx p n i then 1 else 0) - (if Fx p n i ∧ i + 1 = g then 1 else 0)) +
        ∑ i ∈ range q, (if Fx p n i ∧ i + 1 = g then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Fx p n i <;> by_cases h' : i + 1 = g <;> simp [h, h']
  rw [sum_congr rfl h1, ← h2, h3]
  by_cases hg0 : g = 0
  · subst hg0; simp [Fx_ins_g hg hz]; ring
  · simp only [hg0, if_false, add_zero]
    have : ¬ Fx (ins g z p) (n + 1) g := fun h => hg0 ((Fx_ins_g hg hz).1 h)
    simp [this]

/-- Sum of a two-valued function over `range n`. -/
lemma sum_range_ite {M : Type*} [AddCommMonoid M] (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (a b : M) :
    ∑ i ∈ range n, (if P i then a else b) =
      (∑ i ∈ range n, if P i then 1 else 0) • a + (n - ∑ i ∈ range n, if P i then 1 else 0) • b := by
  rw [sum_ite, sum_const, sum_const, sum_boole, Nat.cast_id]
  congr 2
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_range]

/-- Number of fixed points of `θ⁻¹` of a list. -/
def fix (π : List ℕ) : ℕ := fixBelow (gd π) π.length π.length

/-- One insertion step: the sum over the `j + 1` gaps of a function of the fixed-point count. -/
lemma sum_gaps_fix (φ : ℕ → ℕ) {σ : List ℕ} {k : ℕ} (hz : ∀ i < σ.length, k < gd σ i) :
    ∑ g ∈ range (σ.length + 1), φ (fix (σ.insertIdx g k)) =
      φ (fix σ + 1) + fix σ * φ (fix σ - 1) + (σ.length - fix σ) * φ (fix σ) := by
  have hfix : ∀ g ∈ range (σ.length + 1), fix (σ.insertIdx g k) =
      if g = 0 then fix σ + 1 else if Fx (gd σ) σ.length (g - 1) then fix σ - 1 else fix σ := by
    intro g hg
    rw [mem_range] at hg
    have hl : (σ.insertIdx g k).length = σ.length + 1 := by
      rw [List.length_insertIdx, if_pos (by omega)]
    have h := fixBelow_ins (p := gd σ) (z := k) (g := g) (by omega) hz (le_refl σ.length)
    have hu : up g σ.length = σ.length + 1 := by simp [up, show ¬ σ.length < g by omega]
    have h' : fix (σ.insertIdx g k) +
        (if 0 < g ∧ g ≤ σ.length ∧ Fx (gd σ) σ.length (g - 1) then 1 else 0) =
        fix σ + (if g = 0 then 1 else 0) := by
      rw [hu] at h
      unfold fix; rw [hl, gd_insertIdx σ (by omega)]; exact h
    by_cases h0 : g = 0
    · simp only [h0, lt_irrefl, false_and, if_false, if_true, add_zero] at h' ⊢; exact h'
    · by_cases hF : Fx (gd σ) σ.length (g - 1)
      · rw [if_pos ⟨by omega, by omega, hF⟩, if_neg h0] at h'
        rw [if_neg h0, if_pos hF]; omega
      · rw [if_neg (by tauto), if_neg h0] at h'
        rw [if_neg h0, if_neg hF]; omega
  rw [sum_congr rfl fun g hg => by rw [hfix g hg], sum_range_succ', if_pos rfl]
  simp only [Nat.add_sub_cancel, show ∀ i, i + 1 ≠ 0 from fun i => by omega, if_false]
  simp only [apply_ite φ]
  rw [sum_range_ite]
  have : ∑ i ∈ range σ.length, (if Fx (gd σ) σ.length i then 1 else 0) = fix σ := rfl
  rw [this, smul_eq_mul, smul_eq_mul]
  ring

lemma lt_gd_of_mem_PS {k m : ℕ} {σ : List ℕ} (h : σ ∈ PS (k + 1) m) : ∀ i < σ.length, k < gd σ i := by
  intro i hi
  have hmem : σ[i] ∈ List.range' (k + 1) m := (mem_PS.1 h).mem_iff.1 (List.getElem_mem _)
  simp only [gd, List.getD_eq_getElem _ _ hi]
  rw [List.mem_range'_1] at hmem; omega

/-- One insertion step on all permutations. -/
lemma sum_PS_fix (φ : ℕ → ℕ) (k j : ℕ) :
    ∑ π ∈ PS k (j + 1), φ (fix π) =
      ∑ σ ∈ PS (k + 1) j, (φ (fix σ + 1) + fix σ * φ (fix σ - 1) + (j - fix σ) * φ (fix σ)) := by
  rw [sum_PS_insert]
  refine sum_congr rfl fun σ hσ => ?_
  have hl := length_of_mem_PS hσ
  rw [← hl, sum_gaps_fix φ (lt_gd_of_mem_PS hσ)]

/-- The recurrence of `C(j, f) d_{j-f}` (Pascal and `d_{k+1} = k (d_k + d_{k-1})`). -/
lemma fd_rec (j f : ℕ) : (j + 1).choose f * numDerangements (j + 1 - f) =
    (if f = 0 then 0 else j.choose (f - 1) * numDerangements (j - (f - 1))) +
      (f + 1) * (j.choose (f + 1) * numDerangements (j - (f + 1))) +
        (j - f) * (j.choose f * numDerangements (j - f)) := by
  rcases Nat.lt_or_ge j f with h | h
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
    · simp [Nat.choose_eq_zero_of_lt (show j < j + 1 + 1 by omega)]
    · rw [Nat.choose_eq_zero_of_lt h', Nat.choose_eq_zero_of_lt (show j < f + 1 by omega),
        Nat.choose_eq_zero_of_lt (show j < f by omega), if_neg (by omega),
        Nat.choose_eq_zero_of_lt (show j < f - 1 by omega)]
      simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : f + k + 1 - f = k + 1 := by omega
    have e2 : f + k - f = k := by omega
    have hc : (f + k).choose (f + 1) * (f + 1) = (f + k).choose f * k := by
      rw [Nat.choose_succ_right_eq]; congr 1
    rw [e1, e2]
    rcases k with _ | k
    · simp only [zero_mul, add_zero]
      rw [Nat.choose_eq_zero_of_lt (show f < f + 1 by omega), show (0 : ℕ) + 1 = 1 from rfl,
        numDerangements_one]
      split_ifs with hf
      · simp
      · rw [show f - (f - 1) = 1 by omega, numDerangements_one]; simp
    · have hd := numDerangements_add_two k
      have e3 : f + (k + 1) - (f + 1) = k := by omega
      rw [e3]
      rcases f with _ | f
      · simp only [Nat.choose_zero_right, if_true, zero_add, Nat.choose_one_right] at hc ⊢
        rw [show 0 + (k + 1) = k + 1 by omega] at *
        rw [hd]; ring
      · rw [if_neg (by omega), show f + 1 - 1 = f by omega,
          show f + 1 + (k + 1) - f = k + 2 by omega,
          show f + 1 + (k + 1) + 1 = (f + (k + 1) + 1) + 1 by omega, Nat.choose_succ_succ,
          show f + (k + 1) + 1 = f + 1 + (k + 1) by omega, hd]
        have : (f + 1 + (k + 1)).choose (f + 1 + 1) * (f + 1 + 1) =
            (f + 1 + (k + 1)).choose (f + 1) * (k + 1) := hc
        nlinarith [this]

/-- **The fixed-point distribution of `θ⁻¹`.** Among the permutations of `j` letters, exactly
`C(j, f) d_{j-f}` have `θ⁻¹` with `f` fixed points. -/
theorem card_fix (j : ℕ) : ∀ k f, ∑ π ∈ PS k j, (if fix π = f then 1 else 0) =
    j.choose f * numDerangements (j - f) := by
  induction j with
  | zero =>
    intro k f
    have : PS k 0 = {[]} := by ext π; simp [mem_PS]
    rw [this, sum_singleton]
    rcases f with _ | f <;> simp [fix, fixBelow]
  | succ j ih =>
    intro k f
    rw [sum_PS_fix (fun c => if c = f then 1 else 0)]
    have hσ : ∀ σ ∈ PS (k + 1) j, ((if fix σ + 1 = f then 1 else 0) +
        fix σ * (if fix σ - 1 = f then 1 else 0) + (j - fix σ) * (if fix σ = f then 1 else 0)) =
        (if f = 0 then 0 else (if fix σ = f - 1 then 1 else 0)) +
          (f + 1) * (if fix σ = f + 1 then 1 else 0) + (j - f) * (if fix σ = f then 1 else 0) := by
      intro σ _
      generalize fix σ = c
      split_ifs <;> (try simp only [mul_one, mul_zero]) <;> omega
    rw [sum_congr rfl hσ, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ih, ih]
    have : ∑ σ ∈ PS (k + 1) j, (if f = 0 then 0 else (if fix σ = f - 1 then 1 else 0)) =
        if f = 0 then 0 else j.choose (f - 1) * numDerangements (j - (f - 1)) := by
      split_ifs
      · simp
      · exact ih _ _
    rw [this, fd_rec]

end ArrowCompanion
