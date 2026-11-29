import LeanProofs.AlignmentKSet.Levels

/-!
# Existence of the levels: a saddle point of an explicit convex-concave function

`Ψ(t, s) = k (s + t) - ∑ (s - c_i)^+ + ∑ (c_i - t)^+ (c_i - s)^+ / (2 c_i)` is convex in `t` and
concave in `s`
on `[0, M]²` (`M = ∑ c_i`). Sion's minimax theorem (Mathlib `Sion.exists_isSaddlePointOn`) gives a
    saddle point,
and its one-sided first-order conditions are exactly the level conditions, with `s ≤ t` forced when
    `2k < n`.
-/

open Finset Filter Topology Set

namespace AlignmentKSet

variable {n : ℕ}

/-- `w_i(u) = (c_i - u)^+ / (2 c_i)`. -/
noncomputable def w (c : Fin n → ℝ) (i : Fin n) (u : ℝ) : ℝ := max (c i - u) 0 / (2 * c i)

/-- The saddle function. -/
noncomputable def Psi (c : Fin n → ℝ) (k : ℕ) (t s : ℝ) : ℝ :=
  k * (s + t) - ∑ i, max (s - c i) 0 + ∑ i, max (c i - t) 0 * w c i s

/-- Piecewise-linear functions `A + B u + ∑ g_i (p_i + q_i u)^+` with `g ≥ 0` are convex. -/
lemma pwl_convex (A B : ℝ) (g p q : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ConvexOn ℝ univ (fun u => A + B * u + ∑ i, g i * max (p i + q i * u) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : ∀ i, g i * max (p i + q i * (a * x + b * y)) 0
      ≤ a * (g i * max (p i + q i * x) 0) + b * (g i * max (p i + q i * y) 0) := by
    intro i
    have e : p i + q i * (a * x + b * y) = a * (p i + q i * x) + b * (p i + q i * y) := by
      have : p i = (a + b) * p i := by rw [hab, one_mul]
      linear_combination this
    have hm : max (p i + q i * (a * x + b * y)) 0 ≤ a * max (p i + q i * x) 0 + b * max (p i + q i
        * y) 0 := by
      rw [e]
      apply max_le
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    nlinarith [hg i, mul_le_mul_of_nonneg_left hm (hg i)]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hA : A = a * A + b * A := by rw [← add_mul, hab, one_mul]
  nlinarith [hs]

variable {c : Fin n → ℝ} {k : ℕ}

lemma w_nonneg (hc : ∀ i, 0 < c i) (i : Fin n) (u : ℝ) : 0 ≤ w c i u :=
  div_nonneg (le_max_right _ _) (by linarith [hc i])

lemma w_le_half (hc : ∀ i, 0 < c i) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) : w c i u ≤ 1 / 2 := by
  unfold w
  have := hc i
  rw [div_le_iff₀ (by linarith)]
  have : max (c i - u) 0 ≤ c i := max_le (by linarith) this.le
  linarith

lemma Psi_convex_t (hc : ∀ i, 0 < c i) (s : ℝ) : ConvexOn ℝ univ (fun t => Psi c k t s) := by
  refine (pwl_convex (k * s - ∑ i, max (s - c i) 0) k (fun i => w c i s) c (fun _ => -1)
    (w_nonneg hc · s)).congr fun t _ => ?_
  simp only [Psi]
  have : ∀ i, w c i s * max (c i + -1 * t) 0 = max (c i - t) 0 * w c i s := fun i => by ring_nf
  simp only [this]; ring

lemma Psi_concave_s (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 ≤ t) :
    ConcaveOn ℝ univ (fun s => Psi c k t s) := by
  rw [← neg_convexOn_iff]
  refine (pwl_convex (-(k * t) - ∑ i, w c i t * c i) (-(k : ℝ) + ∑ i, w c i t)
    (fun i => 1 - w c i t) (fun i => -c i) (fun _ => 1)
    (fun i => by linarith [w_le_half hc i ht])).congr fun s _ => ?_
  simp only [Psi, Pi.neg_apply]
  have hterm : ∀ i, max (c i - t) 0 * w c i s = w c i t * (max (s - c i) 0 - (s - c i)) := by
    intro i
    have hci := hc i
    have h1 : max (c i - s) 0 = max (s - c i) 0 - (s - c i) := by
      rcases le_total s (c i) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    unfold w; rw [h1]; field_simp
  simp only [hterm, one_mul]
  have e1 : ∀ i, w c i t * (max (s - c i) 0 - (s - c i))
      = w c i t * max (s - c i) 0 - w c i t * s + w c i t * c i := fun i => by ring
  have e2 : ∀ i, (1 - w c i t) * max (-c i + s) 0
      = max (s - c i) 0 - w c i t * max (s - c i) 0 := fun i => by ring_nf
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma Psi_cont_t (s : ℝ) : Continuous fun t => Psi c k t s := by unfold Psi w; fun_prop
lemma Psi_cont_s (t : ℝ) : Continuous fun s => Psi c k t s := by unfold Psi w; fun_prop

/-- A saddle point of `Ψ` on `[0, M]²`. -/
lemma exists_saddle (hc : ∀ i, 0 < c i) (M : ℝ) (hM : 0 ≤ M) :
    ∃ t ∈ Icc 0 M, ∃ s ∈ Icc 0 M, ∀ t' ∈ Icc 0 M, ∀ s' ∈ Icc 0 M, Psi c k t s' ≤ Psi c k t' s := by
  have hne : (Icc (0 : ℝ) M).Nonempty := ⟨0, le_rfl, hM⟩
  obtain ⟨t, ht, s, hs, h⟩ := Sion.exists_isSaddlePointOn (f := Psi c k) hne (convex_Icc 0 M)
    isCompact_Icc (fun s _ => (Psi_cont_t s).continuousOn.lowerSemicontinuousOn)
    (fun s _ => ((Psi_convex_t hc s).subset (subset_univ _) (convex_Icc 0 M)).quasiconvexOn)
    (convex_Icc 0 M) hne isCompact_Icc
    (fun t _ => (Psi_cont_s t).continuousOn.upperSemicontinuousOn)
    (fun t ht => ((Psi_concave_s hc ht.1).subset (subset_univ _) (convex_Icc 0 M)).quasiconcaveOn)
  exact ⟨t, ht, s, hs, fun t' ht' s' hs' => h t' ht' s' hs'⟩

lemma ev_sub (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), max (a - ε) 0 = max a 0 - (if 0 < a then ε else 0) := by
  by_cases ha : 0 < a
  · filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    rw [ite_eq_left ha, max_eq_left (by linarith [hε.2]), max_eq_left ha.le]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ite_eq_right ha, max_eq_right (by linarith [not_lt.mp ha]), max_eq_right (not_lt.mp ha)];
        ring

lemma ev_add (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), max (a + ε) 0 = max a 0 + (if 0 ≤ a then ε else 0) := by
  by_cases ha : 0 ≤ a
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ite_eq_left ha, max_eq_left (by linarith), max_eq_left ha]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -a by linarith [not_le.mp ha])] with ε hε
    rw [ite_eq_right ha, max_eq_right (by linarith [hε.2]), max_eq_right (not_le.mp ha).le]; ring

lemma ite_mul' (P : Prop) [Decidable P] (ε v : ℝ) : (if P then ε else 0) * v = ε * (if P then v
    else 0) := by
  split_ifs <;> ring

variable {M t s : ℝ}

/-- Right perturbation in `t`. -/
lemma cond_tp (hsad : ∀ t' ∈ Icc 0 M, Psi c k t s ≤ Psi c k t' s) (ht : t ∈ Icc 0 M) (htM : t < M) :
    ∑ i, (if t < c i then w c i s else 0) ≤ k := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, max (c i - t - ε) 0 = max (c i - t) 0 -
      (if 0 < c i - t then ε else 0)) ∧ ε ∈ Ioo 0 (M - t) :=
    (eventually_all.mpr fun i => ev_sub (c i - t)).and (Ioo_mem_nhdsGT (by linarith))
  obtain ⟨ε, hε, hεI⟩ := hev.exists
  have key : Psi c k (t + ε) s = Psi c k t s + ε * (k - ∑ i, (if t < c i then w c i s else 0)) := by
    unfold Psi
    have : ∀ i, max (c i - (t + ε)) 0 * w c i s
        = max (c i - t) 0 * w c i s - ε * (if t < c i then w c i s else 0) := by
      intro i
      rw [show c i - (t + ε) = c i - t - ε by ring, hε i, sub_mul, ite_mul']
      simp only [sub_pos]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have := hsad (t + ε) ⟨by linarith [ht.1, hεI.1], by linarith [hεI.2]⟩
  rw [key] at this
  have h2 := hεI.1
  nlinarith

/-- Left perturbation in `t`. -/
lemma cond_tm (hsad : ∀ t' ∈ Icc 0 M, Psi c k t s ≤ Psi c k t' s) (ht : t ∈ Icc 0 M) (ht0 : 0 < t) :
    (k : ℝ) ≤ ∑ i, (if t ≤ c i then w c i s else 0) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, max (c i - t + ε) 0 = max (c i - t) 0 +
      (if 0 ≤ c i - t then ε else 0)) ∧ ε ∈ Ioo 0 t :=
    (eventually_all.mpr fun i => ev_add (c i - t)).and (Ioo_mem_nhdsGT ht0)
  obtain ⟨ε, hε, hεI⟩ := hev.exists
  have key : Psi c k (t - ε) s = Psi c k t s + ε * (∑ i, (if t ≤ c i then w c i s else 0) - k) := by
    unfold Psi
    have : ∀ i, max (c i - (t - ε)) 0 * w c i s
        = max (c i - t) 0 * w c i s + ε * (if t ≤ c i then w c i s else 0) := by
      intro i
      rw [show c i - (t - ε) = c i - t + ε by ring, hε i, add_mul, ite_mul']
      simp only [sub_nonneg]
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have := hsad (t - ε) ⟨by linarith [hεI.2], by linarith [ht.2, hεI.1]⟩
  rw [key] at this
  have h2 := hεI.1
  nlinarith

/-- Right perturbation in `s`. -/
lemma cond_sp (hsad : ∀ s' ∈ Icc 0 M, Psi c k t s' ≤ Psi c k t s) (hs : s ∈ Icc 0 M) (hsM : s < M) :
    (k : ℝ) ≤ ∑ i, (if c i ≤ s then (1 : ℝ) else 0) + ∑ i, (if s < c i then w c i t else 0) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, max (s - c i + ε) 0 = max (s - c i) 0 +
      (if 0 ≤ s - c i then ε else 0)) ∧ (∀ i, max (c i - s - ε) 0 = max (c i - s) 0 -
      (if 0 < c i - s then ε else 0)) ∧ ε ∈ Ioo 0 (M - s) :=
    (eventually_all.mpr fun i => ev_add (s - c i)).and
      ((eventually_all.mpr fun i => ev_sub (c i - s)).and (Ioo_mem_nhdsGT (by linarith)))
  obtain ⟨ε, hε1, hε2, hεI⟩ := hev.exists
  have key : Psi c k t (s + ε) = Psi c k t s + ε * (k - ∑ i, (if c i ≤ s then (1 : ℝ) else 0)
      - ∑ i, (if s < c i then w c i t else 0)) := by
    unfold Psi w
    have e1 : ∀ i, max (s + ε - c i) 0 = max (s - c i) 0 + ε * (if c i ≤ s then (1 : ℝ) else 0) :=
        by
      intro i; rw [show s + ε - c i = s - c i + ε by ring, hε1 i]; simp only [sub_nonneg]
      split_ifs <;> ring
    have e2 : ∀ i, max (c i - t) 0 * (max (c i - (s + ε)) 0 / (2 * c i))
        = max (c i - t) 0 * (max (c i - s) 0 / (2 * c i))
          - ε * (if s < c i then max (c i - t) 0 / (2 * c i) else 0) := by
      intro i; rw [show c i - (s + ε) = c i - s - ε by ring, hε2 i]; simp only [sub_pos]
      split_ifs <;> ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have := hsad (s + ε) ⟨by linarith [hs.1, hεI.1], by linarith [hεI.2]⟩
  rw [key] at this
  have h2 := hεI.1
  nlinarith

/-- Left perturbation in `s`. -/
lemma cond_sm (hsad : ∀ s' ∈ Icc 0 M, Psi c k t s' ≤ Psi c k t s) (hs : s ∈ Icc 0 M) (hs0 : 0 < s) :
    ∑ i, (if c i < s then (1 : ℝ) else 0) + ∑ i, (if s ≤ c i then w c i t else 0) ≤ k := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, max (s - c i - ε) 0 = max (s - c i) 0 -
      (if 0 < s - c i then ε else 0)) ∧ (∀ i, max (c i - s + ε) 0 = max (c i - s) 0 +
      (if 0 ≤ c i - s then ε else 0)) ∧ ε ∈ Ioo 0 s :=
    (eventually_all.mpr fun i => ev_sub (s - c i)).and
      ((eventually_all.mpr fun i => ev_add (c i - s)).and (Ioo_mem_nhdsGT hs0))
  obtain ⟨ε, hε1, hε2, hεI⟩ := hev.exists
  have key : Psi c k t (s - ε) = Psi c k t s + ε * (∑ i, (if c i < s then (1 : ℝ) else 0)
      + ∑ i, (if s ≤ c i then w c i t else 0) - k) := by
    unfold Psi w
    have e1 : ∀ i, max (s - ε - c i) 0 = max (s - c i) 0 - ε * (if c i < s then (1 : ℝ) else 0) :=
        by
      intro i; rw [show s - ε - c i = s - c i - ε by ring, hε1 i]; simp only [sub_pos]
      split_ifs <;> ring
    have e2 : ∀ i, max (c i - t) 0 * (max (c i - (s - ε)) 0 / (2 * c i))
        = max (c i - t) 0 * (max (c i - s) 0 / (2 * c i))
          + ε * (if s ≤ c i then max (c i - t) 0 / (2 * c i) else 0) := by
      intro i; rw [show c i - (s - ε) = c i - s + ε by ring, hε2 i]; simp only [sub_nonneg]
      split_ifs <;> ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have := hsad (s - ε) ⟨by linarith [hεI.2], by linarith [hs.2, hεI.1]⟩
  rw [key] at this
  have h2 := hεI.1
  nlinarith

lemma sum_w_eq (hc : ∀ i, 0 < c i) (P : Fin n → Prop) [DecidablePred P] {u : ℝ}
    (hP : ∀ i, P i → u ≤ c i) :
    ∑ i, (if P i then w c i u else 0) = ∑ i ∈ univ.filter P, (1 / 2 - u / (2 * c i)) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hPi := hP i (Finset.mem_filter.mp hi).2
  have := hc i
  unfold w; rw [max_eq_left (by linarith)]; field_simp

lemma sum_w_phi (Q : Fin n → Prop) [DecidablePred Q] {u : ℝ} (hQ : ∀ i, ¬ Q i → c i ≤ u) :
    ∑ i, (if Q i then w c i u else 0) = phi c u := by
  unfold phi
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [max_eq_right (by linarith [hQ i h])]; simp

lemma w_zero (hc : ∀ i, 0 < c i) (i : Fin n) : w c i 0 = 1 / 2 := by
  unfold w; have := hc i; rw [sub_zero, max_eq_left this.le]; field_simp

lemma count_eq (P : Fin n → Prop) [DecidablePred P] :
    ∑ i, (if P i then (1 : ℝ) else 0) = ((univ.filter P).card : ℝ) := by
  rw [Finset.sum_boole]

/-- **Part (a): the levels exist.** For `1 ≤ k` and `2k ≤ n` there are `0 ≤ s ≤ t` satisfying (H)
and (S). -/
theorem exists_levels (hc : ∀ i, 0 < c i) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) : ∃ s t, Levels c k s t :=
    by
  have hall : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ i, P i) → (univ.filter P).card = n := by
    intro P _ h; rw [Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ, Fintype.card_fin]
  have hnone : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ i, ¬ P i) → (univ.filter P).card = 0 := by
    intro P _ h; rw [Finset.filter_false_of_mem fun i _ => h i, Finset.card_empty]
  have hhalf : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ i, P i) →
      ∑ i ∈ univ.filter P, (1 / 2 - (0 : ℝ) / (2 * c i)) = n / 2 := by
    intro P _ h; simp only [zero_div, sub_zero, Finset.sum_const, nsmul_eq_mul, hall P h]; ring
  have hphi0 : phi c 0 = n / 2 := by
    rw [← sum_w_phi (fun _ => True) (u := 0) (fun i h => absurd trivial h)]
    simp [w_zero hc]; ring
  rcases (show 2 * k = n ∨ 2 * k < n by omega) with heq | hlt
  · -- k = n/2: both levels at 0
    have hkr : (k : ℝ) = n / 2 := by rw [← heq]; push_cast; ring
    refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
    · unfold hgt; rw [hhalf _ hc, hkr]
    · unfold hge; rw [hhalf _ fun i => (hc i).le, hkr]
    · unfold nlt; rw [hnone _ fun i => not_lt.mpr (hc i).le, hphi0, hkr]; simp
    · rw [hphi0, hkr, sub_self]; exact Nat.cast_nonneg _
  -- 2k < n: a saddle point of Ψ
  set M := ∑ i, c i with hMdef
  have hcM : ∀ i, c i ≤ M := fun i =>
    Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => (hc j).le
  obtain ⟨t, ht, s, hs, hsad⟩ := exists_saddle (k := k) hc M hM
  have hT : ∀ t' ∈ Icc 0 M, Psi c k t s ≤ Psi c k t' s := fun t' h' => hsad t' h' s hs
  have hS : ∀ s' ∈ Icc 0 M, Psi c k t s' ≤ Psi c k t s := fun s' h' => hsad t ht s' h'
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlt' : 2 * (k : ℝ) < n := by exact_mod_cast hlt
  -- s ≤ t
  have hst : s ≤ t := by
    by_contra hts; push Not at hts
    have hs0 : 0 < s := lt_of_le_of_lt ht.1 hts
    have hsm := cond_sm hS hs hs0
    rcases ht.1.lt_or_eq with ht0 | ht0
    · have htm := cond_tm hT ht ht0
      have hle : ∀ i, (if t ≤ c i then w c i s else 0)
          ≤ (if c i < s then (1 : ℝ) else 0) + (if s ≤ c i then w c i t else 0) := by
        intro i
        have hci := hc i
        by_cases h1 : c i < s
        · have : w c i s = 0 := by unfold w; rw [max_eq_right (by linarith)]; simp
          rw [ite_eq_left h1]; split_ifs <;> linarith [w_nonneg hc i t]
        · have h1' : s ≤ c i := not_lt.mp h1
          rw [ite_eq_right h1, ite_eq_left h1', ite_eq_left (show t ≤ c i by linarith), zero_add]
          unfold w
          exact div_le_div_of_nonneg_right (max_le_max (show c i - s ≤ c i - t by linarith) le_rfl)
            (by linarith)
      by_cases hex : ∃ i, s < c i
      · obtain ⟨i, hi⟩ := hex
        have hlt2 : ∑ i, (if t ≤ c i then w c i s else 0)
            < ∑ i, ((if c i < s then (1 : ℝ) else 0) + (if s ≤ c i then w c i t else 0)) := by
          refine Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, ?_⟩
          have hci := hc i
          rw [ite_eq_left (show t ≤ c i by linarith), ite_eq_right (show ¬ c i < s by linarith),
              ite_eq_left hi.le, zero_add]
          unfold w
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          exact div_lt_div_of_pos_right (by linarith) (by linarith)
        rw [Finset.sum_add_distrib] at hlt2
        linarith
      · push Not at hex
        have : ∑ i, (if t ≤ c i then w c i s else 0) = 0 := Finset.sum_eq_zero fun i _ => by
          have hci := hc i
          split_ifs
          · unfold w; rw [max_eq_right (by linarith [hex i])]; simp
          · rfl
        linarith
    · -- t = 0
      subst ht0
      have hge : (n : ℝ) / 2 ≤ ∑ i, (if c i < s then (1 : ℝ) else 0) + ∑ i, (if s ≤ c i then w c i
          0 else 0) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i, (1 : ℝ) / 2 ≤ (if c i < s then (1 : ℝ) else 0) + (if s ≤ c i then w c i 0 else
            0) := by
          intro i; rw [w_zero hc]
          by_cases h : c i < s
          · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]; norm_num
          · rw [ite_eq_right h, ite_eq_left (not_lt.mp h)]; norm_num
        calc (n : ℝ) / 2 = ∑ _i : Fin n, (1 : ℝ) / 2 := by simp; ring
          _ ≤ _ := Finset.sum_le_sum fun i _ => this i
      linarith
  -- the level conditions
  have hH1 : hgt c s t ≤ k := by
    rcases ht.2.lt_or_eq with htM | htM
    · have := cond_tp hT ht htM
      unfold hgt; rw [← sum_w_eq hc (fun i => t < c i) fun i h => by linarith]; exact this
    · unfold hgt
      rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr (htM ▸ hcM i), Finset.sum_empty]
      exact Nat.cast_nonneg _
  have hH2 : (k : ℝ) ≤ hge c s t := by
    rcases ht.1.lt_or_eq with ht0 | ht0
    · have := cond_tm hT ht ht0
      unfold hge; rw [← sum_w_eq hc (fun i => t ≤ c i) fun i h => by linarith]; exact this
    · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) hs.1
      subst hs0; rw [← ht0]; unfold hge; rw [hhalf _ fun i => (hc i).le]; linarith
  refine ⟨s, t, hs.1, hst, hH1, hH2, ?_, ?_⟩
  · rcases hs.1.lt_or_eq with hs0 | hs0
    · have := cond_sm hS hs hs0
      rw [count_eq, sum_w_phi _ fun i h => by linarith [not_le.mp h]] at this
      unfold nlt; linarith
    · subst hs0
      unfold nlt; rw [hnone _ fun i => not_lt.mpr (hc i).le]
      have h1 : phi c t ≤ hgt c 0 t := by
        rw [← sum_w_phi (fun i => t < c i) fun i h => not_lt.mp h]
        unfold hgt; rw [← sum_w_eq hc (fun i => t < c i) fun i h => by linarith [ht.1]]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · unfold w
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          exact div_le_div_of_nonneg_right (by linarith [ht.1]) (by linarith [hc i])
        · rfl
      have : hgt c 0 t ≤ k := by
        rcases ht.2.lt_or_eq with htM | htM
        · have := cond_tp hT ht htM
          unfold hgt; rw [← sum_w_eq hc (fun i => t < c i) fun i h => by linarith [ht.1]]
          refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
          split_ifs with h
          · unfold w; exact div_le_div_of_nonneg_right (max_le_max (by linarith [hs.1]) le_rfl)
              (by linarith [hc i])
          · rfl
        · unfold hgt
          rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr (htM ▸ hcM i), Finset.sum_empty]
          exact Nat.cast_nonneg _
      simp; linarith
  · have hphi : 0 ≤ phi c t := Finset.sum_nonneg fun i _ => div_nonneg (le_max_right _ _)
      (by linarith [hc i])
    rcases hs.2.lt_or_eq with hsM | hsM
    · have := cond_sp hS hs hsM
      rw [count_eq, sum_w_phi _ fun i h => by linarith [not_lt.mp h]] at this
      unfold nle; linarith
    · unfold nle; rw [hall _ fun i => hsM ▸ hcM i]
      have : (k : ℝ) ≤ n := by linarith
      linarith

end AlignmentKSet
