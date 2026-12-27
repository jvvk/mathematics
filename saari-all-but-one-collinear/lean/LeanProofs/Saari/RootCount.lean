import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# How often the crossing relation can hold

In the reciprocal `u = 1 / x` the relation `(1 / x - k) |x| ^ (-3) = A + B x` reads
`|u| ^ 3 * (u - k) * u = A u + B`. It has at most four nonzero solutions.
-/

open Finset

namespace Saari

/-- The relation in the reciprocal variable. -/
def Rel (k A B u : ℝ) : Prop := |u| ^ 3 * (u - k) * u = A * u + B

lemma Rel.neg {k A B u : ℝ} (h : Rel k A B u) : Rel (-k) (-A) B (-u) := by
  unfold Rel at *; rw [abs_neg]; linarith

lemma Rel.of_pos {k A B u : ℝ} (hu : 0 < u) (h : Rel k A B u) : u ^ 5 - k * u ^ 4 = A * u + B := by
  unfold Rel at h; rw [abs_of_pos hu] at h; linarith

/-- With `w = -u > 0`. -/
lemma Rel.of_neg {k A B u : ℝ} (hu : u < 0) (h : Rel k A B u) :
    (-u) ^ 5 + k * (-u) ^ 4 = -A * (-u) + B := by
  unfold Rel at h; rw [abs_of_neg hu] at h; linarith

/-- Two solutions on the convex side force a negative intercept and a positive slope. -/
lemma convex_two {k A B a b : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h1 : a ^ 5 + k * a ^ 4 = -A * a + B) (h2 : b ^ 5 + k * b ^ 4 = -A * b + B) :
    -A = a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
      + k * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ∧ B < 0 := by
  have hA : -A = a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4
      + k * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hab) ?_
    linear_combination h2 - h1
  refine ⟨hA, ?_⟩
  have : B = -(a * b * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 + k * (a ^ 2 + a * b + b ^ 2))) := by
    rw [hA] at h1; linear_combination -h1
  rw [this]; have : 0 < a * b * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 + k * (a ^ 2 + a * b + b ^ 2)) := by
    positivity
  linarith

lemma convex_three {k A B a b c : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a ^ 5 + k * a ^ 4 = -A * a + B) (h2 : b ^ 5 + k * b ^ 4 = -A * b + B)
    (h3 : c ^ 5 + k * c ^ 4 = -A * c + B) : False := by
  have e1 := (convex_two hk ha hb hab h1 h2).1
  have e2 := (convex_two hk ha hc hac h1 h3).1
  have : a ^ 3 + b ^ 3 + c ^ 3 + a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a
      + c ^ 2 * b + a * b * c + k * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hbc) ?_
    linear_combination e2 - e1
  have : 0 < a ^ 3 + b ^ 3 + c ^ 3 + a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a
      + c ^ 2 * b + a * b * c + k * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) := by positivity
  linarith

/-- Three solutions on the other side fix `k`, and force a positive intercept. -/
lemma positive_three {k A B p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : p ^ 5 - k * p ^ 4 = A * p + B) (h2 : q ^ 5 - k * q ^ 4 = A * q + B)
    (h3 : r ^ 5 - k * r ^ 4 = A * r + B) :
    k * (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r)
      = p ^ 3 + q ^ 3 + r ^ 3 + p ^ 2 * q + p ^ 2 * r + q ^ 2 * p + q ^ 2 * r + r ^ 2 * p
        + r ^ 2 * q + p * q * r ∧ 0 < B := by
  have hV : (p - q) * (p - r) * (q - r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hpq) (sub_ne_zero.2 hpr)) (sub_ne_zero.2 hqr)
  constructor
  · refine mul_left_cancel₀ hV ?_
    linear_combination -(q - r) * h1 + (p - r) * h2 - (p - q) * h3
  have e : B * (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r)
      = p * q * r * ((p * q + p * r + q * r) ^ 2 - (p + q + r) * (p * q * r)) := by
    refine mul_left_cancel₀ hV ?_
    linear_combination (-(q ^ 4 * r - r ^ 4 * q)) * h1 + (-(r ^ 4 * p - p ^ 4 * r)) * h2
      + (-(p ^ 4 * q - q ^ 4 * p)) * h3
  have h4 : 0 < p * q * r * ((p * q + p * r + q * r) ^ 2 - (p + q + r) * (p * q * r)) := by
    have : (p * q + p * r + q * r) ^ 2 - (p + q + r) * (p * q * r)
        = (p * q) ^ 2 + (p * r) ^ 2 + (q * r) ^ 2 + p * q * r * (p + q + r) := by ring
    rw [this]; positivity
  have h5 : 0 < p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r := by positivity
  rw [← e] at h4
  by_contra h; push Not at h; nlinarith [mul_nonneg (neg_nonneg.2 h) h5.le]

lemma positive_four {k A B p q r t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hpt : p ≠ t) (hqt : q ≠ t) (hrt : r ≠ t)
    (h1 : p ^ 5 - k * p ^ 4 = A * p + B) (h2 : q ^ 5 - k * q ^ 4 = A * q + B)
    (h3 : r ^ 5 - k * r ^ 4 = A * r + B) (h4 : t ^ 5 - k * t ^ 4 = A * t + B) : False := by
  have e1 := (positive_three hp hq hr hpq hpr hqr h1 h2 h3).1
  have e2 := (positive_three hp hq ht hpq hpt hqt h1 h2 h4).1
  have e3 : k * (p + q + r + t) = p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2 + p * q + p * r + p * t + q * r
      + q * t + r * t := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hrt) ?_
    linear_combination e1 - e2
  have e4 : (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r) * (p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2 + p * q
      + p * r + p * t + q * r + q * t + r * t)
      = (p + q + r + t) * (p ^ 3 + q ^ 3 + r ^ 3 + p ^ 2 * q + p ^ 2 * r + q ^ 2 * p + q ^ 2 * r
        + r ^ 2 * p + r ^ 2 * q + p * q * r) := by
    linear_combination (p + q + r + t) * e1
      - (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r) * e3
  have e5 : (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r) * (p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2 + p * q
      + p * r + p * t + q * r + q * t + r * t)
      - (p + q + r + t) * (p ^ 3 + q ^ 3 + r ^ 3 + p ^ 2 * q + p ^ 2 * r + q ^ 2 * p + q ^ 2 * r
        + r ^ 2 * p + r ^ 2 * q + p * q * r)
      = p ^ 2 * q ^ 2 + p ^ 2 * r ^ 2 + q ^ 2 * r ^ 2 + p * q * r * (p + q + r)
        + t * ((p + q) * (p + r) * (q + r))
        + t ^ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r) := by ring
  have : 0 < p ^ 2 * q ^ 2 + p ^ 2 * r ^ 2 + q ^ 2 * r ^ 2 + p * q * r * (p + q + r)
        + t * ((p + q) * (p + r) * (q + r))
        + t ^ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r) := by positivity
  linarith

variable {ι : Type*} {T : Finset ι} {u : ι → ℝ} {k A B : ℝ}

lemma card_neg (hk : 0 ≤ k) (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (h : ∀ i ∈ T, Rel k A B (u i)) : (T.filter fun i ↦ u i < 0).card ≤ 2 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hc
  simp only [mem_filter] at ha hb hc
  refine convex_three hk (neg_pos.2 ha.2) (neg_pos.2 hb.2) (neg_pos.2 hc.2)
    (fun e ↦ hinj a ha.1 b hb.1 hab (neg_injective e))
    (fun e ↦ hinj a ha.1 c hc.1 hac (neg_injective e))
    (fun e ↦ hinj b hb.1 c hc.1 hbc (neg_injective e))
    ((h a ha.1).of_neg ha.2) ((h b hb.1).of_neg hb.2) ((h c hc.1).of_neg hc.2)

lemma card_pos (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (h : ∀ i ∈ T, Rel k A B (u i)) : (T.filter fun i ↦ 0 < u i).card ≤ 3 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨S, hS, hS4⟩ := exists_subset_card_eq (show 4 ≤ (T.filter fun i ↦ 0 < u i).card from hc)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 hS4
  have hm : ∀ x ∈ ({a, b, c, d} : Finset ι), x ∈ T ∧ 0 < u x := fun x hx ↦ mem_filter.1 (hS hx)
  have ha := hm a (by simp); have hb := hm b (by simp)
  have hc := hm c (by simp); have hd := hm d (by simp)
  exact positive_four ha.2 hb.2 hc.2 hd.2 (hinj a ha.1 b hb.1 hab) (hinj a ha.1 c hc.1 hac)
    (hinj b hb.1 c hc.1 hbc) (hinj a ha.1 d hd.1 had) (hinj b hb.1 d hd.1 hbd)
    (hinj c hc.1 d hd.1 hcd) ((h a ha.1).of_pos ha.2) ((h b hb.1).of_pos hb.2)
    ((h c hc.1).of_pos hc.2) ((h d hd.1).of_pos hd.2)

lemma card_split (h0 : ∀ i ∈ T, u i ≠ 0) :
    (T.filter fun i ↦ u i < 0).card + (T.filter fun i ↦ 0 < u i).card = T.card := by
  classical
  rw [← card_filter_add_card_filter_not (s := T) (fun i ↦ u i < 0)]
  congr 2
  refine filter_congr fun i hi ↦ ?_
  have := h0 i hi
  exact ⟨fun h ↦ not_lt.2 h.le, fun h ↦ lt_of_le_of_ne (not_lt.1 h) this.symm⟩

private lemma card_le_four_aux (hk : 0 ≤ k) (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (h0 : ∀ i ∈ T, u i ≠ 0) (h : ∀ i ∈ T, Rel k A B (u i)) : T.card ≤ 4 := by
  classical
  have h1 := card_neg hk hinj h
  have h2 := card_pos hinj h
  have h3 := card_split h0
  by_contra hc
  have e1 : (T.filter fun i ↦ u i < 0).card = 2 := by omega
  have e2 : (T.filter fun i ↦ 0 < u i).card = 3 := by omega
  obtain ⟨a, b, hab, e1⟩ := card_eq_two.1 e1
  obtain ⟨p, q, r, hpq, hpr, hqr, e2⟩ := card_eq_three.1 e2
  have m1 : ∀ x ∈ ({a, b} : Finset ι), x ∈ T ∧ u x < 0 := fun x hx ↦
    mem_filter.1 (by rw [e1]; exact hx)
  have m2 : ∀ x ∈ ({p, q, r} : Finset ι), x ∈ T ∧ 0 < u x := fun x hx ↦
    mem_filter.1 (by rw [e2]; exact hx)
  have ha := m1 a (by simp); have hb := m1 b (by simp)
  have hp := m2 p (by simp); have hq := m2 q (by simp); have hr := m2 r (by simp)
  have f1 := (convex_two hk (neg_pos.2 ha.2) (neg_pos.2 hb.2)
    (fun e ↦ hinj a ha.1 b hb.1 hab (neg_injective e)) ((h a ha.1).of_neg ha.2)
    ((h b hb.1).of_neg hb.2)).2
  have f2 := (positive_three hp.2 hq.2 hr.2 (hinj p hp.1 q hq.1 hpq) (hinj p hp.1 r hr.1 hpr)
    (hinj q hq.1 r hr.1 hqr) ((h p hp.1).of_pos hp.2) ((h q hq.1).of_pos hq.2)
    ((h r hr.1).of_pos hr.2)).2
  linarith

/-- The relation has at most four nonzero solutions. -/
theorem card_le_four (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (h0 : ∀ i ∈ T, u i ≠ 0) (h : ∀ i ∈ T, Rel k A B (u i)) : T.card ≤ 4 := by
  rcases le_total 0 k with hk | hk
  · exact card_le_four_aux hk hinj h0 h
  · exact card_le_four_aux (u := fun i ↦ -u i) (neg_nonneg.2 hk)
      (fun i hi j hj hij e ↦ hinj i hi j hj hij (neg_injective e))
      (fun i hi ↦ neg_ne_zero.2 (h0 i hi)) (fun i hi ↦ (h i hi).neg)

/-- `|x| ^ (-3)` is not affine at four points; in the reciprocal variable `|u| ^ 3 * u = A u + B`. -/
theorem kernel_card_le (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (h0 : ∀ i ∈ T, u i ≠ 0) (h : ∀ i ∈ T, |u i| ^ 3 * u i = A * u i + B) : T.card ≤ 3 := by
  classical
  have conv : ∀ {A B a b c : ℝ}, 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
      a ^ 4 = A * a + B → b ^ 4 = A * b + B → c ^ 4 = A * c + B → False := by
    intro A B a b c ha hb hc hab hac hbc h1 h2 h3
    have : a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c = 0 := by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac))
        (sub_ne_zero.2 hbc)) ?_
      linear_combination (b - c) * h1 - (a - c) * h2 + (a - b) * h3
    have : 0 < a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c := by positivity
    linarith
  have two : ∀ {A B a b : ℝ}, 0 < a → 0 < b → a ≠ b → a ^ 4 = A * a + B → b ^ 4 = A * b + B →
      B < 0 := by
    intro A B a b ha hb hab h1 h2
    have : B = -(a * b * (a ^ 2 + a * b + b ^ 2)) := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hab) ?_
      linear_combination b * h1 - a * h2
    rw [this]; have : 0 < a * b * (a ^ 2 + a * b + b ^ 2) := by positivity
    linarith
  have hpos : ∀ i ∈ T, 0 < u i → u i ^ 4 = A * u i + B := fun i hi hu ↦ by
    have := h i hi; rw [abs_of_pos hu] at this; linarith
  have hneg : ∀ i ∈ T, u i < 0 → (-u i) ^ 4 = A * (-u i) + -B := fun i hi hu ↦ by
    have := h i hi; rw [abs_of_neg hu] at this; linarith
  have c1 : (T.filter fun i ↦ u i < 0).card ≤ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hc
    simp only [mem_filter] at ha hb hc
    exact conv (neg_pos.2 ha.2) (neg_pos.2 hb.2) (neg_pos.2 hc.2)
      (fun e ↦ hinj a ha.1 b hb.1 hab (neg_injective e))
      (fun e ↦ hinj a ha.1 c hc.1 hac (neg_injective e))
      (fun e ↦ hinj b hb.1 c hc.1 hbc (neg_injective e))
      (hneg a ha.1 ha.2) (hneg b hb.1 hb.2) (hneg c hc.1 hc.2)
  have c2 : (T.filter fun i ↦ 0 < u i).card ≤ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hc
    simp only [mem_filter] at ha hb hc
    exact conv ha.2 hb.2 hc.2 (hinj a ha.1 b hb.1 hab) (hinj a ha.1 c hc.1 hac)
      (hinj b hb.1 c hc.1 hbc) (hpos a ha.1 ha.2) (hpos b hb.1 hb.2) (hpos c hc.1 hc.2)
  have h3 := card_split h0
  by_contra hc
  have e1 : (T.filter fun i ↦ u i < 0).card = 2 := by omega
  have e2 : (T.filter fun i ↦ 0 < u i).card = 2 := by omega
  obtain ⟨a, b, hab, e1⟩ := card_eq_two.1 e1
  obtain ⟨p, q, hpq, e2⟩ := card_eq_two.1 e2
  have m1 : ∀ x ∈ ({a, b} : Finset ι), x ∈ T ∧ u x < 0 := fun x hx ↦
    mem_filter.1 (by rw [e1]; exact hx)
  have m2 : ∀ x ∈ ({p, q} : Finset ι), x ∈ T ∧ 0 < u x := fun x hx ↦
    mem_filter.1 (by rw [e2]; exact hx)
  have ha := m1 a (by simp); have hb := m1 b (by simp)
  have hp := m2 p (by simp); have hq := m2 q (by simp)
  have f1 := two (neg_pos.2 ha.2) (neg_pos.2 hb.2)
    (fun e ↦ hinj a ha.1 b hb.1 hab (neg_injective e)) (hneg a ha.1 ha.2) (hneg b hb.1 hb.2)
  have f2 := two hp.2 hq.2 (hinj p hp.1 q hq.1 hpq) (hpos p hp.1 hp.2) (hpos q hq.1 hq.2)
  linarith

end Saari
