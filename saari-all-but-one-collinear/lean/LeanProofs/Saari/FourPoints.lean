import LeanProofs.Saari.RootCount

/-!
# The four-point case

Bounds for four solutions of the crossing relation with `k = 1`, and the moment inequality (8).
-/

open Finset

namespace Saari

/-- Bounds in the case of three positive solutions. -/
private lemma three_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1) :
    2 / 3 * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3
      - (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3 + q ^ 4))
      + p * q * (p ^ 2 + p * q + q ^ 2 - (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3)) < 80 / 243 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = p + q := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = p * q := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ mul_pos hp hq
  have hσ0 : 0 < σ := by linarith
  have hσ2 : σ < 2 := by linarith
  have hd : 0 ≤ σ ^ 2 - 4 * μ := by
    have : σ ^ 2 - 4 * μ = (p - q) ^ 2 := by rw [hσ, hμ]; ring
    rw [this]; positivity
  have e : 2 / 3 * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3
      - (p ^ 4 + p ^ 3 * q + p ^ 2 * q ^ 2 + p * q ^ 3 + q ^ 4))
      + p * q * (p ^ 2 + p * q + q ^ 2 - (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3))
      = 2 / 3 * (σ ^ 3 - 2 * σ * μ - σ ^ 4 + 3 * σ ^ 2 * μ - μ ^ 2)
        + μ * (σ ^ 2 * (1 - σ) + μ * (2 * σ - 1)) := by rw [hσ, hμ]; ring
  rw [e]
  rcases le_or_gt σ (4 / 5) with h | h
  · have h1 : σ ^ 3 * (1 - σ) ≤ 27 / 256 := by
      nlinarith [sq_nonneg (σ - 3 / 4), sq_nonneg (σ * (σ - 3 / 4))]
    have h2 : 3 * σ ^ 2 * μ ≤ 3 * (4 / 5) * (σ * μ) := by nlinarith [mul_pos hσ0 hμ0]
    have h3 : μ ≤ 4 / 25 := by nlinarith
    have h4 : σ * μ ≤ 4 / 5 * (4 / 25) := by gcongr
    have h5 : σ ^ 2 * (1 - σ) ≤ 4 / 27 := by nlinarith [mul_nonneg (sq_nonneg (σ - 2 / 3)) (show 0 ≤ σ + 1 / 3 by linarith)]
    have h6 : μ * (2 * σ - 1) ≤ 4 / 25 * (3 / 5) := by nlinarith
    have h7 : μ * (σ ^ 2 * (1 - σ) + μ * (2 * σ - 1)) ≤ 4 / 25 * (4 / 27 + 12 / 125) := by
      calc _ ≤ μ * (4 / 27 + 12 / 125) := by gcongr; linarith
        _ ≤ _ := by gcongr
    nlinarith [sq_nonneg μ]
  · have h1 : μ * (3 * σ ^ 2 - 2 * σ) - μ ^ 2 ≤ σ ^ 2 / 4 * (3 * σ ^ 2 - 2 * σ) - (σ ^ 2 / 4) ^ 2 := by
      nlinarith [mul_nonneg hd (show 0 ≤ 3 * σ ^ 2 - 2 * σ - σ ^ 2 / 4 - μ by nlinarith)]
    have h2 : σ ^ 3 / 2 - 5 / 16 * σ ^ 4 ≤ 27 / 125 := by
      nlinarith [mul_nonneg (sq_nonneg (σ - 6 / 5)) (show 0 ≤ σ ^ 2 + 4 / 5 * σ + 12 / 25 by positivity)]
    have h3 : μ * (2 * σ - 1) ≤ σ ^ 2 / 4 * (2 * σ - 1) := by
      apply mul_le_mul_of_nonneg_right <;> linarith
    have h4 : 0 ≤ 3 / 4 - σ / 2 + 1 / 4 := by linarith
    have h5 : σ ^ 2 * (1 - σ) + μ * (2 * σ - 1) ≤ σ ^ 2 * (3 / 4 - σ / 2) := by linarith
    have h6 : σ ^ 4 * (3 / 4 - σ / 2) ≤ 1 / 3 := by
      nlinarith [mul_nonneg (sq_nonneg (σ - 6 / 5)) (show 0 ≤ σ ^ 3 by positivity),
        mul_nonneg (sq_nonneg (σ - 6 / 5)) (show 0 ≤ σ ^ 2 by positivity),
        mul_nonneg (sq_nonneg (σ - 6 / 5)) hσ0.le, sq_nonneg (σ - 6 / 5)]
    have h7 : μ * (σ ^ 2 * (1 - σ) + μ * (2 * σ - 1)) ≤ 1 / 12 := by
      rcases le_or_gt (σ ^ 2 * (1 - σ) + μ * (2 * σ - 1)) 0 with h8 | h8
      · have := mul_nonpos_of_nonneg_of_nonpos hμ0.le h8; linarith
      · calc _ ≤ σ ^ 2 / 4 * (σ ^ 2 * (1 - σ) + μ * (2 * σ - 1)) := by gcongr; linarith
          _ ≤ σ ^ 2 / 4 * (σ ^ 2 * (3 / 4 - σ / 2)) := by gcongr
          _ ≤ _ := by linarith
    linarith

variable {ι : Type*} {T : Finset ι} {y : ι → ℝ} {A B : ℝ}

theorem four_bounds (hT : T.card = 4) (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → y i ≠ y j)
    (h0 : ∀ i ∈ T, y i ≠ 0) (h : ∀ i ∈ T, Rel 1 A B (y i)) :
    ∃ α β, 0 ≤ α ∧ α ≤ β ∧ 0 < β ∧ ((α = 0 ∧ β < 2 / 3) ∨ (α < 3 / 10 ∧ β < 43 / 100)) ∧
      ∀ i ∈ T, y i < 1 ∧ -β ≤ y i ∧ 0 ≤ (y i + β) * (y i + α) := by
  classical
  have c1 := card_neg zero_le_one hinj h
  have c2 := card_pos hinj h
  have c3 := card_split h0
  have hT' : ∀ i ∈ T, i ∈ (T.filter fun i ↦ y i < 0) ∨ i ∈ (T.filter fun i ↦ 0 < y i) :=
    fun i hi ↦ by
      rcases lt_or_gt_of_ne (h0 i hi) with e | e
      · left; simp [hi, e]
      · right; simp [hi, e]
  rcases (by omega : ((T.filter fun i ↦ y i < 0).card = 2 ∧ (T.filter fun i ↦ 0 < y i).card = 2) ∨
    ((T.filter fun i ↦ y i < 0).card = 1 ∧ (T.filter fun i ↦ 0 < y i).card = 3)) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨a, b, hab, e1⟩ := card_eq_two.1 e1
    obtain ⟨p, q, hpq, e2⟩ := card_eq_two.1 e2
    have m1 : ∀ x ∈ ({a, b} : Finset ι), x ∈ T ∧ y x < 0 := fun x hx ↦
      mem_filter.1 (by rw [e1]; exact hx)
    have m2 : ∀ x ∈ ({p, q} : Finset ι), x ∈ T ∧ 0 < y x := fun x hx ↦
      mem_filter.1 (by rw [e2]; exact hx)
    wlog hle : y b ≤ y a generalizing a b with H
    · exact H b a hab.symm (by rw [e1, pair_comm])
        (fun x hx ↦ m1 x (by rw [pair_comm]; exact hx)) (not_le.1 hle).le
    have ha := m1 a (by simp); have hb := m1 b (by simp)
    have hp := m2 p (by simp)
    have ha0 : 0 < -y a := neg_pos.2 ha.2
    have hb0 : 0 < -y b := neg_pos.2 hb.2
    obtain ⟨hA, hB⟩ := convex_two zero_le_one ha0 hb0
      (fun e ↦ hinj a ha.1 b hb.1 hab (neg_injective e)) ((h a ha.1).of_neg ha.2)
      ((h b hb.1).of_neg hb.2)
    have hA0 : 0 < -A := by rw [hA]; positivity
    have hlt : ∀ i ∈ T, 0 < y i → y i < 1 ∧ -A < 27 / 256 := fun i hi hpos ↦ by
      have e := (h i hi).of_pos hpos
      have h1 : -A * y i < y i * (y i ^ 3 * (1 - y i)) := by nlinarith
      have h2 : -A < y i ^ 3 * (1 - y i) := by
        by_contra hc; push Not at hc; nlinarith
      have h3 : y i ^ 3 * (1 - y i) ≤ 27 / 256 := by
        nlinarith [sq_nonneg (y i - 3 / 4), sq_nonneg (y i * (y i - 3 / 4))]
      refine ⟨?_, h2.trans_le h3⟩
      by_contra hc; push Not at hc
      have : y i ^ 3 * (1 - y i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have hA1 := (hlt p hp.1 hp.2).2
    set α := -y a with hα
    set β := -y b with hβ
    have hαβ : α ≤ β := by simp only [hα, hβ]; linarith
    refine ⟨α, β, ha0.le, hαβ, hb0, Or.inr ⟨?_, ?_⟩, fun i hi ↦ ?_⟩
    · by_contra hc; push Not at hc
      have h1 : (3 / 10 : ℝ) ^ 3 ≤ α ^ 3 := by gcongr
      have h2 : α ^ 3 ≤ α ^ 2 * β := by nlinarith [sq_nonneg α]
      have h3 : α ^ 3 ≤ α * β ^ 2 := by nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hαβ), mul_pos ha0 hb0]
      have h4 : α ^ 3 ≤ β ^ 3 := by gcongr
      have h5 : 0 < α ^ 4 + α ^ 3 * β + α ^ 2 * β ^ 2 + α * β ^ 3 + β ^ 4 := by positivity
      norm_num at h1; linarith
    · by_contra hc; push Not at hc
      have h1 : (43 / 100 : ℝ) ^ 3 ≤ β ^ 3 := by gcongr
      have h2 : (43 / 100 : ℝ) ^ 4 ≤ β ^ 4 := by gcongr
      have h5 : 0 < α ^ 4 + α ^ 3 * β + α ^ 2 * β ^ 2 + α * β ^ 3
        + (α ^ 3 + α ^ 2 * β + α * β ^ 2) := by positivity
      norm_num at h1 h2; linarith
    · rcases hT' i hi with hi' | hi'
      · have hneg := (mem_filter.1 hi').2
        rw [e1] at hi'
        simp only [mem_insert, mem_singleton] at hi'
        rcases hi' with rfl | rfl
        · exact ⟨by linarith, by linarith, by simp [hα]⟩
        · exact ⟨by linarith, by linarith, by simp [hβ]⟩
      · have hpos := (mem_filter.1 hi').2
        exact ⟨(hlt i hi hpos).1, by linarith, by positivity⟩
  · obtain ⟨b, e1⟩ := card_eq_one.1 e1
    obtain ⟨p, q, r, hpq, hpr, hqr, e2⟩ := card_eq_three.1 e2
    have hb : b ∈ T ∧ y b < 0 := mem_filter.1 (by rw [e1]; exact mem_singleton_self b)
    have m2 : ∀ x ∈ ({p, q, r} : Finset ι), x ∈ T ∧ 0 < y x := fun x hx ↦
      mem_filter.1 (by rw [e2]; exact hx)
    have hp := m2 p (by simp); have hq := m2 q (by simp); have hr := m2 r (by simp)
    have Ep := (h p hp.1).of_pos hp.2
    have Eq := (h q hq.1).of_pos hq.2
    have Er := (h r hr.1).of_pos hr.2
    obtain ⟨hk, hB⟩ := positive_three hp.2 hq.2 hr.2 (hinj p hp.1 q hq.1 hpq)
      (hinj p hp.1 r hr.1 hpr) (hinj q hq.1 r hr.1 hqr) Ep Eq Er
    have one : ∀ {x z w : ℝ}, 0 < x → 0 < z → 0 < w →
        1 * (x ^ 2 + z ^ 2 + w ^ 2 + x * z + x * w + z * w)
          = x ^ 3 + z ^ 3 + w ^ 3 + x ^ 2 * z + x ^ 2 * w + z ^ 2 * x + z ^ 2 * w + w ^ 2 * x
            + w ^ 2 * z + x * z * w → x < 1 := by
      intro x z w hx hz hw e
      have h1 : 0 < x ^ 2 + z ^ 2 + w ^ 2 + x * z + x * w + z * w := by positivity
      have h2 : (1 - x) * (x ^ 2 + z ^ 2 + w ^ 2 + x * z + x * w + z * w)
          = z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3 := by linear_combination e
      have h3 : 0 < z ^ 3 + z ^ 2 * w + z * w ^ 2 + w ^ 3 := by positivity
      rw [← h2] at h3
      by_contra hc; push Not at hc; nlinarith
    have p1 : y p < 1 := one hp.2 hq.2 hr.2 hk
    have q1 : y q < 1 := one hq.2 hp.2 hr.2 (by linarith)
    have r1 : y r < 1 := one hr.2 hp.2 hq.2 (by linarith)
    have hne := sub_ne_zero.2 (hinj p hp.1 q hq.1 hpq)
    have eA : -A = y p ^ 3 + y p ^ 2 * y q + y p * y q ^ 2 + y q ^ 3
        - (y p ^ 4 + y p ^ 3 * y q + y p ^ 2 * y q ^ 2 + y p * y q ^ 3 + y q ^ 4) := by
      refine mul_left_cancel₀ hne ?_
      linear_combination Ep - Eq
    have eB : B = y p * y q * (y p ^ 2 + y p * y q + y q ^ 2
        - (y p ^ 3 + y p ^ 2 * y q + y p * y q ^ 2 + y q ^ 3)) := by
      refine mul_left_cancel₀ hne ?_
      linear_combination y q * Ep - y p * Eq
    have hbound := three_bound hp.2 hq.2 p1 q1
    rw [← eA, ← eB] at hbound
    have hb0 : 0 < -y b := neg_pos.2 hb.2
    have Eb := (h b hb.1).of_neg hb.2
    refine ⟨0, -y b, le_rfl, hb0.le, hb0, Or.inl ⟨rfl, ?_⟩, fun i hi ↦ ?_⟩
    · by_contra hc; push Not at hc
      set w := -y b with hw
      -- convexity: `w ^ 5 + w ^ 4 ≥ (w / (2 / 3)) * value at 2 / 3`
      have h1 : (2 / 3 : ℝ) ^ 3 * (2 / 3 + 1) ≤ w ^ 3 * (w + 1) := by gcongr
      have h2 : w * (w ^ 3 * (w + 1)) = -A * w + B := by linarith
      have h3 : w * ((2 / 3 : ℝ) ^ 3 * (2 / 3 + 1)) ≤ w * (w ^ 3 * (w + 1)) := by gcongr
      rw [h2] at h3
      have h4 : B * 1 ≤ B * (w * (3 / 2)) := by gcongr; linarith
      norm_num at h3; nlinarith
    · rcases hT' i hi with hi' | hi'
      · have hneg := (mem_filter.1 hi').2
        rw [e1, mem_singleton] at hi'
        subst hi'
        exact ⟨by linarith, by linarith, by simp⟩
      · have hpos := (mem_filter.1 hi').2
        rw [e2] at hi'
        simp only [mem_insert, mem_singleton] at hi'
        refine ⟨?_, by linarith, by positivity⟩
        rcases hi' with rfl | rfl | rfl <;> assumption

variable {E : Type*} [Fintype E] {P Q Y : E → ℝ} {u δ β : ℝ}

lemma cube_le (hP : ∀ e, 0 ≤ P e) (hQ : ∀ e, 0 ≤ Q e) (hP1 : ∑ e, P e = 1) (hQ1 : ∑ e, Q e = 1)
    (hPt : ∑ e, P e * Y e = -u) (hδ : 0 < δ) (hPQ : ∀ e, Y e ≠ 0 → Q e * δ = P e * |Y e| ^ 3)
    (hu : 0 ≤ u) : u ^ 3 ≤ δ := by
  have h1 : ∑ e, P e * |Y e| ^ 3 ≤ δ := by
    calc ∑ e, P e * |Y e| ^ 3 ≤ ∑ e, Q e * δ := sum_le_sum fun e _ ↦ by
          rcases eq_or_ne (Y e) 0 with h0 | h0
          · rw [h0]; simpa using mul_nonneg (hQ e) hδ.le
          · exact (hPQ e h0).ge
      _ = δ := by rw [← sum_mul, hQ1, one_mul]
  have h2 : u ≤ ∑ e, P e * |Y e| := by
    have : -u ≥ -∑ e, P e * |Y e| := by
      rw [← hPt, ← sum_neg_distrib]
      exact sum_le_sum fun e _ ↦ by nlinarith [neg_abs_le (Y e), hP e]
    linarith
  have h3 : u ^ 3 + 3 * u ^ 2 * ((∑ e, P e * |Y e|) - u) ≤ ∑ e, P e * |Y e| ^ 3 := by
    have : ∑ e, P e * (u ^ 3 + 3 * u ^ 2 * (|Y e| - u))
        = u ^ 3 + 3 * u ^ 2 * ((∑ e, P e * |Y e|) - u) := by
      have : ∑ e, P e * (u ^ 3 + 3 * u ^ 2 * (|Y e| - u))
          = (u ^ 3 - 3 * u ^ 3) * ∑ e, P e + 3 * u ^ 2 * ∑ e, P e * |Y e| := by
        simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ ↦ by ring
      rw [this, hP1]; ring
    rw [← this]
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (hP e)
    have := abs_nonneg (Y e)
    nlinarith [mul_nonneg (sq_nonneg (|Y e| - u)) (show 0 ≤ |Y e| + 2 * u by linarith)]
  nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 h2)]

/-- Two negative values and a small mean: the case where only part of the variance helps. -/
lemma moment_small_mean (hP : ∀ e, 0 ≤ P e) (hQ : ∀ e, 0 ≤ Q e) (hP1 : ∑ e, P e = 1)
    (hQ1 : ∑ e, Q e = 1) (hPt : ∑ e, P e * Y e = -u) (hδ : 0 < δ)
    (hPQ : ∀ e, Y e ≠ 0 → Q e * δ = P e * |Y e| ^ 3) (hβ : 0 < β) (hβ2 : β < 43 / 100)
    (hY : ∀ e, -β ≤ Y e) (hv : 0 < ∑ e, Q e * (Y e - -u) ^ 2) (hu : 0 < u) (hu3 : u < 1 / 3) :
    0 < (∑ e, Q e * (Y e - -u) ^ 2) * (2 + 9 * -u) + 3 * (∑ e, Q e * (Y e - -u) ^ 3)
        + 16 * (∑ e, P e * (Y e - -u) ^ 2) := by
  set v := ∑ e, Q e * (Y e - -u) ^ 2 with hvd
  set j := ∑ e, Q e * (Y e - -u) ^ 3 with hj
  set w := ∑ e, P e * (Y e - -u) ^ 2 with hw
  set N := ∑ e, if Y e < 0 then Q e * (Y e - -u) ^ 2 else 0 with hN
  have hN0 : 0 ≤ N := sum_nonneg fun e _ ↦ by
    split_ifs
    · exact mul_nonneg (hQ e) (sq_nonneg _)
    · exact le_rfl
  have hNv : N ≤ v := sum_le_sum fun e _ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hQ e) (sq_nonneg _)
  have hjN : u * v - β * N ≤ j := by
    rw [hN, hvd, hj, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    have h2 := mul_nonneg (hQ e) (sq_nonneg (Y e - -u))
    split_ifs with hneg
    · nlinarith [mul_nonneg h2 (show 0 ≤ Y e + β by linarith [hY e])]
    · nlinarith [mul_nonneg h2 (not_lt.1 hneg)]
  have hδu := cube_le hP hQ hP1 hQ1 hPt hδ hPQ hu.le
  have hwN : u ^ 3 * N ≤ β ^ 3 * w := by
    rw [hN, hw, mul_sum, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    split_ifs with hneg
    · have h1 := hPQ e hneg.ne
      have h2 : |Y e| ≤ β := by rw [abs_of_neg hneg]; linarith [hY e]
      have h3 : |Y e| ^ 3 ≤ β ^ 3 := by gcongr
      have h4 : u ^ 3 * Q e ≤ β ^ 3 * P e := by
        calc u ^ 3 * Q e ≤ δ * Q e := by gcongr; exact hQ e
          _ = P e * |Y e| ^ 3 := by linarith
          _ ≤ P e * β ^ 3 := by gcongr; exact hP e
          _ = β ^ 3 * P e := by ring
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (Y e - -u))]
    · have := hP e; simp only [mul_zero]; positivity
  set z := u / β with hz
  have huz : u = z * β := by rw [hz]; field_simp
  have hz0 : 0 < z := div_pos hu hβ
  have hwz : z ^ 3 * N ≤ w := by
    have h3 : 0 < β ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc β ^ 3 * (z ^ 3 * N) = u ^ 3 * N := by rw [huz]; ring
      _ ≤ _ := hwN
  have hz1 : 0 < 16 * z ^ 3 - 258 / 100 * z + 71 / 100 := by
    nlinarith [mul_nonneg (sq_nonneg (z - 23 / 100)) (show 0 ≤ z + 46 / 100 by linarith)]
  have hval : 0 < 2 - 6 * u - 3 * β + 16 * z ^ 3 := by
    have : u ≤ z * (43 / 100) := by rw [huz]; gcongr
    linarith
  have hbase : v * (2 - 6 * u) + N * (16 * z ^ 3 - 3 * β) ≤ v * (2 + 9 * -u) + 3 * j + 16 * w := by
    nlinarith
  refine lt_of_lt_of_le ?_ hbase
  rcases le_or_gt 0 (16 * z ^ 3 - 3 * β) with hcoef | hcoef
  · have := mul_pos hv (show 0 < 2 - 6 * u by linarith)
    have := mul_nonneg hN0 hcoef
    linarith
  · have := mul_nonneg (sub_nonneg.2 hNv) (neg_nonneg.2 hcoef.le)
    have := mul_pos hv hval
    nlinarith

/-- The moment inequality: the left side of (8) is positive. -/
theorem moment_inequality {t α : ℝ}
    (hP : ∀ e, 0 ≤ P e) (hQ : ∀ e, 0 ≤ Q e) (hP1 : ∑ e, P e = 1) (hQ1 : ∑ e, Q e = 1)
    (hPt : ∑ e, P e * Y e = t) (hQt : ∑ e, Q e * Y e = t) (hδ : 0 < δ)
    (hPQ : ∀ e, Y e ≠ 0 → Q e * δ = P e * |Y e| ^ 3)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β)
    (hc : (α = 0 ∧ β < 2 / 3) ∨ (α < 3 / 10 ∧ β < 43 / 100))
    (hY : ∀ e, Y e < 1 ∧ -β ≤ Y e ∧ 0 ≤ (Y e + β) * (Y e + α))
    (hv : 0 < ∑ e, Q e * (Y e - t) ^ 2) :
    0 < (∑ e, Q e * (Y e - t) ^ 2) * (2 + 9 * t) + 3 * (∑ e, Q e * (Y e - t) ^ 3)
        + 16 * (∑ e, P e * (Y e - t) ^ 2) ∧
      ∑ e, Q e * (Y e - t) ^ 3 ≤ 2 * ∑ e, Q e * (Y e - t) ^ 2 := by
  set v := ∑ e, Q e * (Y e - t) ^ 2 with hvd
  set j := ∑ e, Q e * (Y e - t) ^ 3 with hj
  set w := ∑ e, P e * (Y e - t) ^ 2 with hw
  have hw0 : 0 ≤ w := sum_nonneg fun e _ ↦ mul_nonneg (hP e) (sq_nonneg _)
  have hβ1 : β < 2 / 3 := by rcases hc with h | h <;> linarith [h.2]
  -- `t` is an average
  have ht1 : -β ≤ t := by
    have : 0 ≤ ∑ e, Q e * (Y e + β) := sum_nonneg fun e _ ↦
      mul_nonneg (hQ e) (by linarith [(hY e).2.1])
    simp only [mul_add, sum_add_distrib, ← sum_mul, hQt, hQ1] at this; linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [hj, hvd, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    have h1 : Y e - t ≤ 2 := by linarith [(hY e).1]
    have h2 := mul_nonneg (hQ e) (sq_nonneg (Y e - t))
    nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
  have hj1 : (-β - t) * v ≤ j := by
    rw [hj, hvd, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    have h1 : 0 ≤ Y e + β := by linarith [(hY e).2.1]
    have h2 := mul_nonneg (hQ e) (sq_nonneg (Y e - t))
    nlinarith [mul_nonneg h2 h1]
  rcases le_or_gt 0 t with ht | ht
  · nlinarith [mul_nonneg hv.le ht, mul_pos hv (show 0 < 2 - 3 * β by linarith)]
  obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, by ring⟩
  have hu : 0 < u := by linarith
  have hg0 : 0 ≤ β - u := by linarith
  -- weighted Cauchy-Schwarz
  have cs : ∀ r : ℝ, 0 ≤ (j + (β - u) * v) - 2 * r * v + r ^ 2 * (β - u) := by
    intro r
    have h1 : 0 ≤ ∑ e, Q e * ((Y e + β) * ((Y e - -u) - r) ^ 2) := sum_nonneg fun e _ ↦
      mul_nonneg (hQ e) (mul_nonneg (by linarith [(hY e).2.1]) (sq_nonneg _))
    have h2 : ∑ e, Q e * ((Y e + β) * ((Y e - -u) - r) ^ 2)
        = (j + (β - u) * v) - 2 * r * v
          + (r ^ 2 - 2 * r * (β - u)) * (∑ e, Q e * Y e) + (r ^ 2 * β - 2 * r * u * (β - u)) * ∑ e, Q e := by
      rw [hj, hvd]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h2, hQt, hQ1] at h1; linarith
  have hg : 0 < β - u := by
    refine hg0.lt_of_ne fun e ↦ ?_
    have := cs ((j + 1) / v)
    rw [← e] at this
    have h1 : 2 * ((j + 1) / v) * v = 2 * (j + 1) := by field_simp
    have h2 : 0 ≤ j := by have := hj1; have e' : -β - -u = 0 := by linarith
                          rw [e'] at this; linarith
    rw [h1] at this; linarith
  have hwb : (β - u) * (u - α) ≤ w := by
    have h1 : 0 ≤ ∑ e, P e * ((Y e + β) * (Y e + α)) := sum_nonneg fun e _ ↦
      mul_nonneg (hP e) (hY e).2.2
    have h2 : ∑ e, P e * ((Y e + β) * (Y e + α))
        = w + (α + β - 2 * u) * (∑ e, P e * Y e) + (α * β - u ^ 2) * ∑ e, P e := by
      rw [hw]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h2, hPt, hP1] at h1; nlinarith
  have hjb : v ^ 2 ≤ (β - u) * j + (β - u) ^ 2 * v := by
    have := cs (v / (β - u))
    have h1 := mul_nonneg hg.le this
    have h2 : (β - u) * ((j + (β - u) * v) - 2 * (v / (β - u)) * v + (v / (β - u)) ^ 2 * (β - u))
        = (β - u) * j + (β - u) ^ 2 * v - v ^ 2 := by field_simp; ring
    rw [h2] at h1; linarith
  -- the quadratic form
  have quad : 0 < 3 * v ^ 2 + 16 * (β - u) ^ 2 * (u - α) + (β - u) * v * (2 - 3 * β - 6 * u) →
      0 < v * (2 + 9 * -u) + 3 * j + 16 * w := by
    intro hq
    by_contra hcon
    push Not at hcon
    have h1 := mul_le_mul_of_nonneg_left hwb hg.le
    have h2 := mul_nonneg hg.le (neg_nonneg.2 hcon)
    nlinarith
  rcases hc with ⟨rfl, hβ2⟩ | ⟨hα2, hβ2⟩
  · refine quad ?_
    have h1 : 0 < (β - u) * v := mul_pos hg hv
    have h2 : (β - u) * v * (-(6 * u)) ≤ (β - u) * v * (2 - 3 * β - 6 * u) := by gcongr; linarith
    have h3 : 0 < (β - u) ^ 2 * u := by positivity
    have hu1 : u < 2 / 3 := by linarith
    nlinarith [sq_nonneg (v - (β - u) * u), mul_pos h3 (show 0 < 2 / 3 - u by linarith),
      sq_nonneg v, mul_pos hv hv]
  rcases le_or_gt (1 / 3) u with hu3 | hu3
  · refine quad ?_
    have h1 : 0 < (β - u) * v := mul_pos hg hv
    have hu1 : u < 43 / 100 := by linarith
    have h2 : (β - u) * v * (-(187 / 100)) ≤ (β - u) * v * (2 - 3 * β - 6 * u) := by gcongr; linarith
    have h3 : (β - u) ^ 2 * (1 / 30) ≤ (β - u) ^ 2 * (u - α) := by gcongr; linarith
    nlinarith [sq_nonneg (v - (β - u) * (187 / 600)), mul_pos hg hg, mul_pos hv hv]
  · exact moment_small_mean hP hQ hP1 hQ1 hPt hδ hPQ hβ hβ2 (fun e ↦ (hY e).2.1) hv hu hu3

end Saari
