import LeanProofs.Stembridge.Weight

/-!
# Sources: trajectories, the first crossing, feasibility and the portions (Section 4)

A *source* is a pair `(σ, i)` with `σ` an `n`-cycle, expressed as `minimalPeriod σ i = n`.
Its trajectories are `X t = σ^t i` and `Y t = σ^{t+b} i`; step `t` is the pair of arrows
`X t → X (t+1)`, `Y t → Y (t+1)` with rectangle `Rsrc t`. `fc` is the first crossing step `c`.

* `fc_lt` : `c < n` (the sum argument of Section 4).
* `feasible_src` : Lemma 4.1.
* `sum_L` : the telescoping identity (4.2), `∑_{m ≤ c} L_m = W_σ`.
* `mp_target_X`, `mp_target_Y` : swapping the heads of `X m` and `Y m` splits `σ` into an
  `a`-cycle through `X m` and a `b`-cycle through `Y m`.
-/

open Finset Function

namespace Stembridge2Row

variable {n : ℕ}

section Orbits

lemma mem_periodicPts_perm (τ : Equiv.Perm (Fin n)) (z : Fin n) : z ∈ periodicPts τ := by
  refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
  show τ^[orderOf τ] z = z
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

lemma minimalPeriod_pow_apply (τ : Equiv.Perm (Fin n)) (z : Fin n) (t : ℕ) :
    minimalPeriod τ ((τ ^ t) z) = minimalPeriod τ z := by
  rw [Equiv.Perm.coe_pow]
  exact minimalPeriod_apply_iterate (mem_periodicPts_perm τ z) t

lemma minimalPeriod_eq_of {τ : Equiv.Perm (Fin n)} {z : Fin n} {p : ℕ} (hp : 0 < p)
    (h : (τ ^ p) z = z) (hmin : ∀ j, 0 < j → j < p → (τ ^ j) z ≠ z) :
    minimalPeriod τ z = p := by
  have hper : IsPeriodicPt τ p z := h
  have hle := hper.minimalPeriod_le hp
  have hpos := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm τ z)
  by_contra hne
  exact hmin _ hpos (lt_of_le_of_ne hle hne) (iterate_minimalPeriod (f := τ) (x := z))

variable {τ : Equiv.Perm (Fin n)} {z : Fin n} {p : ℕ}

lemma pow_add_period (hz : minimalPeriod τ z = p) (t : ℕ) : (τ ^ (t + p)) z = (τ ^ t) z := by
  rw [pow_add, Equiv.Perm.mul_apply]
  congr 1
  rw [Equiv.Perm.coe_pow, ← hz]
  exact iterate_minimalPeriod

lemma pow_period_mul_add (hz : minimalPeriod τ z = p) (k t : ℕ) :
    (τ ^ (t + k * p)) z = (τ ^ t) z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, pow_add_period hz, ih]

/-- Points of an orbit less than one period apart are distinct. -/
lemma pow_inj_of_lt (hz : minimalPeriod τ z = p) {s t : ℕ} (hts : t ≤ s) (hs : s < t + p)
    (h : (τ ^ s) z = (τ ^ t) z) : s = t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  have hd : (τ ^ d) z = z := by
    rw [pow_add, Equiv.Perm.mul_apply] at h
    exact (τ ^ t).injective h
  by_contra hne
  have hdpos : 0 < d := by omega
  have hper : IsPeriodicPt τ d z := by
    show τ^[d] z = z
    rw [← Equiv.Perm.coe_pow]; exact hd
  have := hper.minimalPeriod_le hdpos
  omega

lemma pow_eq_mod (hz : minimalPeriod τ z = p) (t : ℕ) : (τ ^ t) z = (τ ^ (t % p)) z := by
  conv_lhs => rw [← Nat.mod_add_div t p, mul_comm]
  exact pow_period_mul_add hz _ _

/-- Orbits of points of different minimal periods are disjoint. -/
lemma orbits_disjoint {u v : Fin n} (huv : minimalPeriod τ u ≠ minimalPeriod τ v) (s t : ℕ) :
    (τ ^ s) u ≠ (τ ^ t) v := by
  intro h
  apply huv
  rw [← minimalPeriod_pow_apply τ u s, h, minimalPeriod_pow_apply]

end Orbits

section Source

variable (b : ℕ)

/-- `X t = σ^t i`. -/
def X (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Fin n := (σ ^ t) i

/-- `Y t = σ^{t+b} i`. -/
def Y (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Fin n := (σ ^ (t + b)) i

/-- Orientation of step `t`: `X t < Y t`. -/
def Ord (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Prop := (X σ i t).val < (Y b σ i t).val

/-- Step `t` is uncrossed. -/
def Uncr (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Prop := (Ord b σ i t ↔ Ord b σ i (t + 1))

/-- The rectangle `R_t` of step `t`. -/
def Rsrc (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Finset (Cut n) :=
  rect (X σ i t) (Y b σ i t) (X σ i (t + 1)) (Y b σ i (t + 1))

open Classical in
/-- The first crossing step `c` (or `n` if there is none, which never happens for a source). -/
noncomputable def fc (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  Nat.find (⟨n, Or.inr rfl⟩ : ∃ t, ¬ Uncr b σ i t ∨ t = n)

variable {b}

lemma X_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : X σ i (t + 1) = σ (X σ i t) := by
  simp [X, pow_succ', Equiv.Perm.mul_apply]

lemma Y_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) :
    Y b σ i (t + 1) = σ (Y b σ i t) := by
  simp [Y, show t + 1 + b = (t + b) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]

lemma Y_eq_X (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) : Y b σ i t = X σ i (t + b) := rfl

lemma fc_le (σ : Equiv.Perm (Fin n)) (i : Fin n) : fc b σ i ≤ n := by
  classical
  exact Nat.find_min' _ (Or.inr rfl)

lemma uncr_of_lt_fc {σ : Equiv.Perm (Fin n)} {i : Fin n} {t : ℕ} (ht : t < fc b σ i) :
    Uncr b σ i t := by
  classical
  have := Nat.find_min (⟨n, Or.inr rfl⟩ : ∃ t, ¬ Uncr b σ i t ∨ t = n) ht
  push Not at this
  exact this.1

lemma not_uncr_fc {σ : Equiv.Perm (Fin n)} {i : Fin n} (h : fc b σ i < n) :
    ¬ Uncr b σ i (fc b σ i) := by
  classical
  have := Nat.find_spec (⟨n, Or.inr rfl⟩ : ∃ t, ¬ Uncr b σ i t ∨ t = n)
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1 (Nat.ne_of_lt h)

lemma ord_iff_of_le_fc {σ : Equiv.Perm (Fin n)} {i : Fin n} {t : ℕ} (ht : t ≤ fc b σ i) :
    (Ord b σ i t ↔ Ord b σ i 0) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih => exact (uncr_of_lt_fc (b := b) (by omega)).symm.trans (ih (by omega))

/-- Hypotheses on the shape: `n = a + b` with `0 < b < a`. -/
structure Shape (a b n : ℕ) : Prop where
  hn : a + b = n
  hb : 0 < b
  hba : b < a

variable {a : ℕ}

/-- The `n`-cycle `σ`, marked at `i`. -/
def IsSource (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop := minimalPeriod σ i = n

variable {σ : Equiv.Perm (Fin n)} {i : Fin n}

lemma X_ne_Y (hs : Shape a b n) (hsrc : IsSource σ i) (t : ℕ) : X σ i t ≠ Y b σ i t := by
  intro h
  have := hs.hn; have := hs.hb; have := hs.hba
  have := pow_inj_of_lt (p := n) hsrc (s := t + b) (t := t) (by omega) (by omega) h.symm
  omega

/-- Sums over one period of a full orbit run over all labels. -/
lemma sum_orbit (hsrc : IsSource σ i) (s : ℕ) (f : Fin n → ℕ) :
    ∑ t ∈ range n, f (X σ i (t + s)) = ∑ j, f j := by
  have hinj : Set.InjOn (fun t ↦ X σ i (t + s)) (range n : Set ℕ) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    rcases le_total t t' with htt | htt
    · exact (pow_inj_of_lt hsrc (s := t' + s) (t := t + s) (by omega) (by omega) h.symm |>
        fun h ↦ by omega)
    · exact pow_inj_of_lt hsrc (s := t + s) (t := t' + s) (by omega) (by omega) h |>
        fun h ↦ by omega
  rw [← sum_image (f := f) hinj]
  congr 1
  apply eq_univ_of_card
  rw [card_image_of_injOn hinj, card_range, Fintype.card_fin]

/-- Section 4: the first crossing exists and `c < n`. -/
lemma fc_lt (hs : Shape a b n) (hsrc : IsSource σ i) : fc b σ i < n := by
  rcases lt_or_eq_of_le (fc_le (b := b) σ i) with h | h
  · exact h
  exfalso
  have hall : ∀ t < n, (Ord b σ i t ↔ Ord b σ i 0) := fun t ht ↦ ord_iff_of_le_fc (by omega)
  have hnpos : 0 < n := by have := hs.hn; have := hs.hb; omega
  have hX := sum_orbit hsrc 0 (fun j ↦ j.val)
  have hY := sum_orbit hsrc b (fun j ↦ j.val)
  simp only [add_zero] at hX
  have hne : (range n).Nonempty := ⟨0, mem_range.2 hnpos⟩
  by_cases h0 : Ord b σ i 0
  · have : ∑ t ∈ range n, (X σ i t).val < ∑ t ∈ range n, (X σ i (t + b)).val :=
      sum_lt_sum_of_nonempty hne fun t ht ↦ (hall t (mem_range.1 ht)).2 h0
    omega
  · have : ∑ t ∈ range n, (X σ i (t + b)).val < ∑ t ∈ range n, (X σ i t).val := by
      refine sum_lt_sum_of_nonempty hne fun t ht ↦ ?_
      have h1 : ¬ Ord b σ i t := fun h' ↦ h0 ((hall t (mem_range.1 ht)).1 h')
      have h2 := X_ne_Y hs hsrc t
      simp only [Ord, Y_eq_X] at h1 h2
      have : (X σ i t).val ≠ (X σ i (t + b)).val := fun h ↦ h2 (Fin.ext h)
      omega
    omega

/-- The counting core of Lemma 4.1, for two trajectories `lo < hi`. -/
lemma cnt_le_of_traj (σ : Equiv.Perm (Fin n)) (lo hi : ℕ → Fin n) (m : ℕ)
    (hlo : ∀ t < m, lo (t + 1) = σ (lo t)) (hhi : ∀ t < m, hi (t + 1) = σ (hi t))
    (hlt : ∀ t ≤ m, (lo t).val < (hi t).val)
    (ilo : ∀ s < m, ∀ t < m, lo s = lo t → s = t) (ihi : ∀ s < m, ∀ t < m, hi s = hi t → s = t)
    (c : Cut n) :
    #{t ∈ range m | c ∈ rect (lo t) (hi t) (lo (t + 1)) (hi (t + 1))} ≤ Nc σ c ∧
    #{t ∈ range m | c ∈ rect (lo t) (hi t) (lo (t + 1)) (hi (t + 1))} ≤ Sc σ c := by
  constructor
  · refine card_le_card_of_injOn lo (fun t ht ↦ ?_) (fun s hs t ht h ↦ ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, rect, mem_filter, mem_univ,
        true_and] at ht
      have h1 := hlt t ht.1.le
      have h2 := hlt (t + 1) ht.1
      have h3 := hlo t ht.1
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← h3]
      omega
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs ht
      exact ilo s hs.1 t ht.1 h
  · refine card_le_card_of_injOn hi (fun t ht ↦ ?_) (fun s hs t ht h ↦ ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq, rect, mem_filter, mem_univ,
        true_and] at ht
      have h1 := hlt t ht.1.le
      have h2 := hlt (t + 1) ht.1
      have h3 := hhi t ht.1
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← h3]
      omega
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs ht
      exact ihi s hs.1 t ht.1 h

/-- Lemma 4.1: `(R_0, …, R_{c-1})` is feasible for `W_σ`; more generally every prefix up to `c`. -/
lemma feasible_src (hs : Shape a b n) (hsrc : IsSource σ i) {m : ℕ} (hm : m ≤ fc b σ i) :
    Feasible (expo σ) (Rsrc b σ i) m := by
  intro c
  have hmn : m < n := lt_of_le_of_lt hm (fc_lt hs hsrc)
  have hord : ∀ t ≤ m, (Ord b σ i t ↔ Ord b σ i 0) := fun t ht ↦ ord_iff_of_le_fc (by omega)
  have hne : ∀ t, (X σ i t).val ≠ (Y b σ i t).val := fun t h ↦ X_ne_Y hs hsrc t (Fin.ext h)
  have iX : ∀ s < m, ∀ t < m, X σ i s = X σ i t → s = t := by
    intro s hs' t ht h
    rcases le_total t s with hts | hts
    · exact pow_inj_of_lt hsrc hts (by omega) h
    · exact (pow_inj_of_lt hsrc hts (by omega) h.symm).symm
  have iY : ∀ s < m, ∀ t < m, Y b σ i s = Y b σ i t → s = t := by
    intro s hs' t ht h
    simp only [Y_eq_X] at h
    rcases le_total t s with hts | hts
    · have := pow_inj_of_lt hsrc (s := s + b) (t := t + b) (by omega) (by omega) h; omega
    · have := pow_inj_of_lt hsrc (s := t + b) (t := s + b) (by omega) (by omega) h.symm; omega
  simp only [expo, cnt, Rsrc, le_min_iff]
  by_cases h0 : Ord b σ i 0
  · exact cnt_le_of_traj σ (X σ i) (Y b σ i) m (fun t _ ↦ X_succ σ i t) (fun t _ ↦ Y_succ σ i t)
      (fun t ht ↦ (hord t ht).2 h0) iX iY c
  · have key := cnt_le_of_traj σ (Y b σ i) (X σ i) m (fun t _ ↦ Y_succ σ i t)
      (fun t _ ↦ X_succ σ i t) (fun t ht ↦ by
        have h1 : ¬ Ord b σ i t := fun h' ↦ h0 ((hord t ht).1 h')
        have := hne t
        simp only [Ord] at h1
        omega) iY iX c
    have hr : ∀ t, rect (Y b σ i t) (X σ i t) (Y b σ i (t + 1)) (X σ i (t + 1)) =
        rect (X σ i t) (Y b σ i t) (X σ i (t + 1)) (Y b σ i (t + 1)) := fun t ↦ by
      rw [rect_swap_tails, rect_swap_heads]
    simp only [hr] at key
    exact key

end Source

section Portions

variable {b : ℕ} (x : Cut n → ℝ)

/-- The portion `L_m` of (4.1). -/
noncomputable def L (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) : ℝ :=
  if m < fc b σ i then B x (expo σ) (Rsrc b σ i) m / P x (Rsrc b σ i m)
  else B x (expo σ) (Rsrc b σ i) (fc b σ i)

variable {x}

lemma L_nonneg (hx : ∀ c, 1 ≤ x c) (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) :
    0 ≤ L (b := b) x σ i m := by
  unfold L
  split_ifs
  · exact B_div_P_nonneg hx _ _ _
  · exact B_nonneg hx _ _ _

variable {a : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}

/-- (4.2): the portions of a source add up to its weight. -/
lemma sum_L (hx : ∀ c, 1 ≤ x c) (hs : Shape a b n) (hsrc : IsSource σ i) :
    ∑ m ∈ range (fc b σ i + 1), L (b := b) x σ i m = W x σ := by
  have key : ∀ j ≤ fc b σ i, ∑ m ∈ range j, L (b := b) x σ i m +
      B x (expo σ) (Rsrc b σ i) j = W x σ := by
    intro j hj
    induction j with
    | zero => simp [B_zero, W]
    | succ j ih =>
      rw [sum_range_succ, ← ih (by omega)]
      have hL : L (b := b) x σ i j = B x (expo σ) (Rsrc b σ i) j / P x (Rsrc b σ i j) := by
        simp [L, show j < fc b σ i by omega]
      rw [hL]
      linarith [B_split hx (feasible_src hs hsrc hj)]
  rw [sum_range_succ, ← key _ le_rfl]
  simp [L]

end Portions

section Split

variable {a b : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}

/-- The target permutation: `σ` with the heads of `X m` and `Y m` swapped. -/
def tgt (b : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) : Equiv.Perm (Fin n) :=
  σ * Equiv.swap (X σ i m) (Y b σ i m)

lemma tgt_apply_of_ne {m : ℕ} {z : Fin n} (h1 : z ≠ X σ i m) (h2 : z ≠ Y b σ i m) :
    tgt b σ i m z = σ z := by
  simp [tgt, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma X_ne_X (hsrc : IsSource σ i) {s t : ℕ} (hts : t < s) (hs : s < t + n) :
    X σ i s ≠ X σ i t := fun h ↦ by
  have := pow_inj_of_lt hsrc hts.le hs h; omega

/-- The `b`-cycle: `τ^j (Y m) = X (m + j)` for `1 ≤ j ≤ b`. -/
lemma tgt_pow_Y (hs : Shape a b n) (hsrc : IsSource σ i) (m : ℕ) :
    ∀ j, 1 ≤ j → j ≤ b → (tgt b σ i m ^ j) (Y b σ i m) = X σ i (m + j) := by
  have hn := hs.hn
  intro j hj1 hjb
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tgt, X_succ]
    · have h1 : X σ i (m + j) ≠ X σ i m := X_ne_X hsrc (s := m + j) (t := m) (by omega) (by omega)
      have h2 : X σ i (m + j) ≠ Y b σ i m := by
        rw [Y_eq_X]; exact (X_ne_X hsrc (s := m + b) (t := m + j) (by omega) (by omega)).symm
      rw [pow_succ', Equiv.Perm.mul_apply, ih hj (by omega), tgt_apply_of_ne h1 h2, ← X_succ, add_assoc]

/-- The `a`-cycle: `τ^j (X m) = X (m + b + j)` for `1 ≤ j ≤ a`. -/
lemma tgt_pow_X (hs : Shape a b n) (hsrc : IsSource σ i) (m : ℕ) :
    ∀ j, 1 ≤ j → j ≤ a → (tgt b σ i m ^ j) (X σ i m) = X σ i (m + b + j) := by
  have hn := hs.hn
  intro j hj1 hja
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tgt, Y_eq_X, X_succ, Equiv.swap_apply_left]
    · have h1 : X σ i (m + b + j) ≠ X σ i m :=
        X_ne_X hsrc (s := m + b + j) (t := m) (by omega) (by omega)
      have h2 : X σ i (m + b + j) ≠ Y b σ i m := by
        rw [Y_eq_X]; exact X_ne_X hsrc (s := m + b + j) (t := m + b) (by omega) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply, ih hj (by omega), tgt_apply_of_ne h1 h2, ← X_succ, add_assoc]

lemma mp_target_Y (hs : Shape a b n) (hsrc : IsSource σ i) (m : ℕ) :
    minimalPeriod (tgt b σ i m) (Y b σ i m) = b := by
  have hn := hs.hn
  refine minimalPeriod_eq_of hs.hb ?_ fun j hj hjb ↦ ?_
  · rw [tgt_pow_Y hs hsrc m b hs.hb le_rfl, Y_eq_X]
  · rw [tgt_pow_Y hs hsrc m j hj hjb.le, Y_eq_X]
    exact (X_ne_X hsrc (by omega) (by omega)).symm

lemma mp_target_X (hs : Shape a b n) (hsrc : IsSource σ i) (m : ℕ) :
    minimalPeriod (tgt b σ i m) (X σ i m) = a := by
  have hn := hs.hn
  refine minimalPeriod_eq_of (by have := hs.hba; omega) ?_ fun j hj hja ↦ ?_
  · rw [tgt_pow_X hs hsrc m a (by have := hs.hba; omega) le_rfl,
      show m + b + a = m + n by omega]
    exact pow_add_period hsrc m
  · rw [tgt_pow_X hs hsrc m j hj hja.le]
    exact X_ne_X hsrc (by omega) (by omega)

end Split

end Stembridge2Row
