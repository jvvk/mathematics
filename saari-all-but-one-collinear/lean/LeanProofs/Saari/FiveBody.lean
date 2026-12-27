import LeanProofs.Saari.CrossingEnd
import LeanProofs.Saari.FourPoints

/-!
# The velocities at a crossing are perpendicular to the line

For six or more bodies this is the root count. For five bodies the second and third derivatives of
the potential contradict the moment inequality.
-/

open Finset Complex

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

/-- A double sum over ordered pairs with mass weights. -/
def dsum (m : B → ℝ) (g : B → B → ℝ) : ℝ := ∑ i, ∑ j, m i * m j * g i j

omit [DecidableEq B] in
lemma dsum_add (g h : B → B → ℝ) : dsum m (fun i j ↦ g i j + h i j) = dsum m g + dsum m h := by
  simp only [dsum, mul_add, sum_add_distrib]

omit [DecidableEq B] in
lemma dsum_smul (c : ℝ) (g : B → B → ℝ) : dsum m (fun i j ↦ c * g i j) = c * dsum m g := by
  simp only [dsum, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq B] in
lemma dsum_congr {g h : B → B → ℝ} (e : ∀ i j, g i j = h i j) : dsum m g = dsum m h := by
  simp only [dsum, e]

omit [DecidableEq B] in
lemma dsum_prod (x z : B → ℝ) : dsum m (fun i j ↦ (x j - x i) * (z j - z i))
    = 2 * (∑ i, m i) * (∑ i, m i * (x i * z i)) - 2 * (∑ i, m i * x i) * (∑ i, m i * z i) := by
  have e : ∀ i, ∑ j, m i * m j * ((x j - x i) * (z j - z i))
      = m i * (∑ j, m j * (x j * z j)) - m i * z i * (∑ j, m j * x j)
        - m i * x i * (∑ j, m j * z j) + m i * (x i * z i) * ∑ j, m j := fun i ↦ by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [dsum, e, sum_add_distrib, sum_sub_distrib, ← sum_mul]; ring

/-- Zero at the exceptional label and one elsewhere. -/
def ind (o i : B) : ℝ := if i = o then 0 else 1

/-- With `k = 0` there are at most three solutions. -/
lemma rel_zero_card {ι : Type*} {T : Finset ι} {u : ι → ℝ} {A C : ℝ}
    (hinj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j) (h0 : ∀ i ∈ T, u i ≠ 0)
    (h : ∀ i ∈ T, Rel 0 A C (u i)) : T.card ≤ 3 := by
  classical
  have c1 := card_neg le_rfl hinj h
  have c3 := card_split h0
  have c2 : (T.filter fun i ↦ 0 < u i).card ≤ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨p, hp, r, hr, w, hw, hpr, hpw, hrw⟩ := two_lt_card.1 hc
    simp only [mem_filter] at hp hr hw
    have := (positive_three hp.2 hr.2 hw.2 (hinj p hp.1 r hr.1 hpr) (hinj p hp.1 w hw.1 hpw)
      (hinj r hr.1 w hw.1 hrw) ((h p hp.1).of_pos hp.2) ((h r hr.1).of_pos hr.2)
      ((h w hw.1).of_pos hw.2)).1
    have hp' := hp.2; have hr' := hr.2; have hw' := hw.2
    have : 0 < u p ^ 3 + u r ^ 3 + u w ^ 3 + u p ^ 2 * u r + u p ^ 2 * u w + u r ^ 2 * u p
        + u r ^ 2 * u w + u w ^ 2 * u p + u w ^ 2 * u r + u p * u r * u w := by positivity
    linarith
  by_contra hc
  have e1 : (T.filter fun i ↦ u i < 0).card = 2 := by omega
  have e2 : 0 < (T.filter fun i ↦ 0 < u i).card := by omega
  obtain ⟨x, y, hxy, e1⟩ := card_eq_two.1 e1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 e2
  have hp := mem_filter.1 hp
  have hx : x ∈ T ∧ u x < 0 := mem_filter.1 (by rw [e1]; exact mem_insert_self x _)
  have hy : y ∈ T ∧ u y < 0 := mem_filter.1 (by
    rw [e1]; exact mem_insert_of_mem (mem_singleton_self y))
  have hx0 := neg_pos.2 hx.2
  have hy0 := neg_pos.2 hy.2
  obtain ⟨hA, hC⟩ := convex_two le_rfl hx0 hy0
    (fun e ↦ hinj x hx.1 y hy.1 hxy (neg_injective e)) ((h x hx.1).of_neg hx.2)
    ((h y hy.1).of_neg hy.2)
  have hA0 : 0 < -A := by rw [hA]; positivity
  have := (h p hp.1).of_pos hp.2
  have h5 : 0 < u p ^ 5 := pow_pos hp.2 5
  nlinarith [mul_pos hA0 hp.2]

/-- Rescaling the relation to `k = 1`. -/
lemma Rel.scale {k A C u : ℝ} (hk : k ≠ 0) (h : Rel k A C u) :
    Rel 1 (A * k / (|k| ^ 3 * k ^ 2)) (C / (|k| ^ 3 * k ^ 2)) (u / k) := by
  have hk' : |k| ≠ 0 := abs_ne_zero.2 hk
  unfold Rel at *
  rw [abs_div]; field_simp; linarith

namespace RealCrossing

variable {o k l : B} {t : ℝ} {X : B → ℝ}

/-- The final contradiction, once the scaled data are known. -/
theorem five_contradiction (h : RealCrossing m s q v a o t X)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
    (hk : k ≠ o) (hl : l ≠ o) (hkl : k ≠ l) {w d c b κ α' β' : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hκ : κ ≠ 0) (hrel : 6 * b * d * κ = c * d + 2 * w * b)
    (hβ : ∀ i, i ≠ o → (v t i).im - (v t o).im = w * (X i - X o) + d)
    (hα : ∀ i, i ≠ o → (v t i).re - (v t o).re = c * (X i - X o) + b)
    (hα0 : 0 ≤ α') (hαβ : α' ≤ β') (hβ0 : 0 < β')
    (hc : (α' = 0 ∧ β' < 2 / 3) ∨ (α' < 3 / 10 ∧ β' < 43 / 100))
    (hY : ∀ i, i ≠ o → (X i - X o)⁻¹ / κ < 1 ∧ -β' ≤ (X i - X o)⁻¹ / κ ∧
      0 ≤ ((X i - X o)⁻¹ / κ + β') * ((X i - X o)⁻¹ / κ + α')) : False := by
  have hX := h.injective
  have hm := h.solution.positive
  set F := lineForce m X with hF
  set α : B → ℝ := fun i ↦ (v t i).re with hαd
  set β : B → ℝ := fun i ↦ (v t i).im with hβd
  set e := ind o with he
  set M := ∑ i, m i with hMd
  have hM : 0 < M := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
  have heo : e o = 0 := by simp [he, ind]
  have hen : ∀ i, i ≠ o → e i = 1 := fun i hi ↦ by simp [he, ind, hi]
  have hα1 : ∀ i, α i = α o + c * (X i - X o) + b * e i := fun i ↦ by
    rcases eq_or_ne i o with rfl | hi
    · rw [heo]; ring
    · rw [hen i hi]; have := hα i hi; simp only [hαd]; linarith
  have hβ1 : ∀ i, β i = β o + w * (X i - X o) + d * e i := fun i ↦ by
    rcases eq_or_ne i o with rfl | hi
    · rw [heo]; ring
    · rw [hen i hi]; have := hβ i hi; simp only [hβd]; linarith
  -- centring
  have cX : ∑ i, m i * X i = 0 := by
    have := h.solution.centered t h.mem
    simp only [h.position] at this; exact_mod_cast this
  have cv : ∑ i, (m i : ℂ) * v t i = 0 := by
    have h1 : HasDerivAt (fun r ↦ ∑ i, (m i : ℂ) * q r i) (∑ i, (m i : ℂ) * v t i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (h.solution.position t h.mem i).const_mul _
    refine h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [h.solution.domain.mem_nhds h.mem] with r hr using h.solution.centered r hr
  have cα : ∑ i, m i * α i = 0 := by
    have := congrArg Complex.re cv
    simpa [Complex.re_sum] using this
  have cβ : ∑ i, m i * β i = 0 := by
    have := congrArg Complex.im cv
    simpa [Complex.im_sum] using this
  -- inertia, potential
  set J := ∑ i, m i * (X i * X i) with hJ
  have hJ0 : 0 < J := by
    have hnn : ∀ i, 0 ≤ m i * (X i * X i) := fun i ↦ mul_nonneg (hm i).le (mul_self_nonneg _)
    refine (sum_nonneg fun i _ ↦ hnn i).lt_of_ne fun e0 ↦ ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 e0.symm
    have z : ∀ i, X i = 0 := fun i ↦ by
      have := (mul_eq_zero.1 (h0 i (mem_univ i))).resolve_left (hm i).ne'
      exact mul_self_eq_zero.1 this
    exact hkl (hX ((z k).trans (z l).symm))
  have xk : ∀ x : ℝ, x ^ 2 * ker x = |x|⁻¹ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [ker]
    · have : |x| ≠ 0 := abs_ne_zero.2 hx
      rw [ker, ← sq_abs x]; field_simp
  set U := potential m (q t) with hU
  have dU : dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i)) = 2 * U := by
    rw [hU, potential, dsum]
    simp only [xk, h.position, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; ring
  have hU0 : 0 < U := by
    have hnn : ∀ i j, 0 ≤ m i * m j * ((X j - X i) ^ 2 * ker (X j - X i)) := fun i j ↦ by
      have := hm i; have := hm j; have := ker_nonneg (X j - X i); positivity
    have h1 : m k * m l * ((X l - X k) ^ 2 * ker (X l - X k)) ≤ 2 * U := by
      rw [← dU]
      exact (single_le_sum (fun j _ ↦ hnn k j) (mem_univ l)).trans
        (single_le_sum (f := fun i ↦ ∑ j, m i * m j * ((X j - X i) ^ 2 * ker (X j - X i)))
          (fun i _ ↦ sum_nonneg fun j _ ↦ hnn i j) (mem_univ k))
    have hne : X l - X k ≠ 0 := sub_ne_zero.2 fun e ↦ hkl (hX e.symm)
    have := ker_pos hne; have := hm k; have := hm l
    have : 0 < m k * m l * ((X l - X k) ^ 2 * ker (X l - X k)) := by positivity
    linarith
  have dJ : dsum m (fun i j ↦ (X j - X i) * (X j - X i)) = 2 * M * J := by
    rw [dsum_prod, cX]; ring
  -- the edge variable
  set Y : B → B → ℝ := fun i j ↦ (e j - e i) / (X j - X i) / κ with hYd
  have hXY : ∀ i j, (X j - X i) * (κ * Y i j) = e j - e i := fun i j ↦ by
    rcases eq_or_ne j i with rfl | hij
    · simp
    · have : X j - X i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (hX e)
      simp only [hYd]; field_simp
  set T := -c / (b * κ) with hT
  have hcT : c = -(b * κ * T) := by rw [hT]; field_simp
  have hw : w = d * κ * (6 + T) / 2 := by
    have : 2 * w * b = b * (d * κ * (6 + T)) := by rw [hcT] at hrel; linarith
    have := mul_left_cancel₀ hb (show b * (2 * w) = b * (d * κ * (6 + T)) by linarith)
    linarith
  set Ω := w + d * κ * T with hΩ
  have dα : ∀ i j, α j - α i = b * κ * (X j - X i) * (Y i j - T) := fun i j ↦ by
    have := hXY i j
    rw [hα1 j, hα1 i, hcT]; linear_combination -b * this
  have dβ : ∀ i j, β j - β i = (X j - X i) * (Ω + d * κ * (Y i j - T)) := fun i j ↦ by
    have := hXY i j
    rw [hβ1 j, hβ1 i, hΩ]; linear_combination -d * this
  -- probability weights on ordered pairs
  set P : B × B → ℝ := fun z ↦ m z.1 * m z.2 * (X z.2 - X z.1) ^ 2 / (2 * M * J) with hP
  set Q : B × B → ℝ := fun z ↦
    m z.1 * m z.2 * ((X z.2 - X z.1) ^ 2 * ker (X z.2 - X z.1)) / (2 * U) with hQ
  have sumP : ∀ g : B → B → ℝ, ∑ z, P z * g z.1 z.2
      = dsum m (fun i j ↦ (X j - X i) ^ 2 * g i j) / (2 * M * J) := fun g ↦ by
    rw [Fintype.sum_prod_type, dsum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]; exact sum_congr rfl fun j _ ↦ by simp only [hP]; ring
  have sumQ : ∀ g : B → B → ℝ, ∑ z, Q z * g z.1 z.2
      = dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * g i j) / (2 * U) := fun g ↦ by
    rw [Fintype.sum_prod_type, dsum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]; exact sum_congr rfl fun j _ ↦ by simp only [hQ]; ring
  have hP0 : ∀ z, 0 ≤ P z := fun z ↦ by
    have := hm z.1; have := hm z.2; simp only [hP]; positivity
  have hQ0 : ∀ z, 0 ≤ Q z := fun z ↦ by
    have := hm z.1; have := hm z.2; have := ker_nonneg (X z.2 - X z.1); simp only [hQ]; positivity
  have hP1 : ∑ z, P z = 1 := by
    have := sumP fun _ _ ↦ 1
    simp only [mul_one] at this
    rw [this, show (fun i j ↦ (X j - X i) ^ 2) = fun i j ↦ (X j - X i) * (X j - X i) by
      funext i j; ring, dJ]; field_simp
  have hQ1 : ∑ z, Q z = 1 := by
    have := sumQ fun _ _ ↦ 1
    simp only [mul_one] at this
    rw [this, dU]; field_simp
  -- the force list
  have cF : ∑ i, m i * F i = 0 := by
    have := pair_sum_skew (m := m) (fun i j ↦ (X j - X i) * ker (X j - X i))
      (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) (fun _ ↦ 1)
    simpa [hF, lineForce] using this
  have pF : ∀ x : B → ℝ, ∑ i, m i * (x i * F i)
      = -dsum m (fun i j ↦ (x j - x i) * ((X j - X i) * ker (X j - X i))) / 2 := fun x ↦
    pair_sum_skew (m := m) (fun i j ↦ (X j - X i) * ker (X j - X i))
      (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) x
  -- (i) and (ii): both averages of `Y` equal `T`
  have xα : ∑ i, m i * (X i * α i) = 0 := by
    have := pairing_position_velocity h.solution hI h.mem
    rw [pairing_re_im] at this
    simpa [h.position] using this
  have αF : ∑ i, m i * (α i * F i) = 0 := by
    have := power_zero h.solution hI h.mem
    rw [pairing_re_im] at this
    simpa [h.force] using this
  have hPθ : ∑ z, P z * (Y z.1 z.2 - T) = 0 := by
    have h1 := dsum_prod (m := m) X α
    rw [xα, cα, dsum_congr (h := fun i j ↦ b * κ * ((X j - X i) ^ 2 * (Y i j - T)))
      (fun i j ↦ by rw [dα]; ring), dsum_smul] at h1
    have h2 : dsum m (fun i j ↦ (X j - X i) ^ 2 * (Y i j - T)) = 0 := by
      refine (mul_eq_zero.1 (h1.trans (by ring))).resolve_left (mul_ne_zero hb hκ)
    rw [sumP fun i j ↦ Y i j - T, h2, zero_div]
  have hQθ : ∑ z, Q z * (Y z.1 z.2 - T) = 0 := by
    have h1 := pF α
    rw [αF, dsum_congr (h := fun i j ↦ b * κ * ((X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T)))
      (fun i j ↦ by rw [dα]; ring), dsum_smul] at h1
    have h2 : dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T)) = 0 := by
      refine (mul_eq_zero.1 (show b * κ * _ = 0 by linarith)).resolve_left (mul_ne_zero hb hκ)
    rw [sumQ fun i j ↦ Y i j - T, h2, zero_div]
  have hPt : ∑ z, P z * Y z.1 z.2 = T := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1] at hPθ; linarith
  have hQt : ∑ z, Q z * Y z.1 z.2 = T := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQ1] at hQθ; linarith
  set V := ∑ z, Q z * (Y z.1 z.2 - T) ^ 2 with hV
  set j₃ := ∑ z, Q z * (Y z.1 z.2 - T) ^ 3 with hj₃
  set W := ∑ z, P z * (Y z.1 z.2 - T) ^ 2 with hW
  have eV : dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 2) = 2 * U * V := by
    rw [hV, sumQ fun i j ↦ (Y i j - T) ^ 2]; field_simp
  have ej : dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 3) = 2 * U * j₃ := by
    rw [hj₃, sumQ fun i j ↦ (Y i j - T) ^ 3]; field_simp
  have e1 : dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T)) = 0 := by
    have := sumQ fun i j ↦ Y i j - T
    rw [hQθ] at this; field_simp at this; linarith
  have eW : dsum m (fun i j ↦ (X j - X i) ^ 2 * (Y i j - T) ^ 2) = 2 * M * J * W := by
    rw [hW, sumP fun i j ↦ (Y i j - T) ^ 2]; field_simp
  have eW1 : dsum m (fun i j ↦ (X j - X i) ^ 2 * (Y i j - T)) = 0 := by
    have := sumP fun i j ↦ Y i j - T
    rw [hPθ] at this; field_simp at this; linarith
  have hYo : ∀ i, i ≠ o → Y o i = (X i - X o)⁻¹ / κ := fun i hi ↦ by
    simp only [hYd, heo, hen i hi]; rw [sub_zero, one_div]
  have hYo' : ∀ i, i ≠ o → Y i o = (X i - X o)⁻¹ / κ := fun i hi ↦ by
    simp only [hYd, heo, hen i hi]; rw [zero_sub, ← neg_sub (X i) (X o), neg_div_neg_eq, one_div]
  have hYn : ∀ i j, i ≠ o → j ≠ o → Y i j = 0 := fun i j hi hj ↦ by
    simp [hYd, hen i hi, hen j hj]
  have hYall : ∀ z : B × B, Y z.1 z.2 < 1 ∧ -β' ≤ Y z.1 z.2 ∧
      0 ≤ (Y z.1 z.2 + β') * (Y z.1 z.2 + α') := by
    have zero : (0 : ℝ) < 1 ∧ -β' ≤ 0 ∧ 0 ≤ ((0 : ℝ) + β') * (0 + α') :=
      ⟨one_pos, by linarith, by rw [zero_add, zero_add]; positivity⟩
    rintro ⟨i, j⟩
    by_cases hi : i = o <;> by_cases hj : j = o
    · have : Y i j = 0 := by simp [hYd, hi, hj]
      simp only [this]; exact zero
    · subst hi; rw [hYo j hj]; exact hY j hj
    · subst hj; rw [hYo' i hi]; exact hY i hi
    · rw [hYn i j hi hj]; exact zero
  -- the variance is positive
  have hV0 : 0 < V := by
    have hne : ∀ i j, i ≠ j → 0 < Q (i, j) := fun i j hij ↦ by
      have hx : X j - X i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (hX e.symm)
      have := ker_pos hx; have := hm i; have := hm j; simp only [hQ]; positivity
    have hnn : ∀ z : B × B, 0 ≤ Q z * (Y z.1 z.2 - T) ^ 2 := fun z ↦
      mul_nonneg (hQ0 z) (sq_nonneg _)
    have one : ∀ i j, i ≠ j → Y i j ≠ T → 0 < V := fun i j hij hy ↦ by
      refine lt_of_lt_of_le ?_ (single_le_sum (fun z _ ↦ hnn z) (mem_univ (i, j)))
      have := hne i j hij; have := sub_ne_zero.2 hy; positivity
    by_cases hT0 : T = 0
    · refine one o k hk.symm ?_
      rw [hYo k hk, hT0]
      exact div_ne_zero (inv_ne_zero (sub_ne_zero.2 fun e ↦ hk (hX e))) hκ
    · refine one k l hkl ?_
      rw [hYn k l hk hl]; exact Ne.symm hT0
  obtain ⟨ineq, hjV⟩ := moment_inequality (P := P) (Q := Q) (Y := fun z ↦ Y z.1 z.2) (t := T)
    (δ := U / (M * J * |κ| ^ 3)) hP0 hQ0 hP1 hQ1 hPt hQt
    (by have := abs_pos.2 hκ; positivity) (by
      rintro ⟨i, j⟩ hy
      have hκ' : |κ| ≠ 0 := abs_ne_zero.2 hκ
      have hij : X j - X i ≠ 0 := by
        intro h0; apply hy; simp [hYd, h0]
      have he1 : |e j - e i| = 1 := by
        by_cases hi : i = o <;> by_cases hj : j = o
        · subst hi; subst hj; simp at hij
        · subst hi; rw [heo, hen j hj]; norm_num
        · subst hj; rw [heo, hen i hi]; norm_num
        · exact absurd (hYn i j hi hj) hy
      have hab : |Y i j| ^ 3 = ker (X j - X i) / |κ| ^ 3 := by
        simp only [hYd]; rw [abs_div, abs_div, he1, ker]; field_simp
      simp only [hP, hQ]; rw [hab]; field_simp) hα0 hαβ hβ0 hc hYall hV0
  -- (iii) the speed
  have speed : J * (b ^ 2 * κ ^ 2 * W + Ω ^ 2 + d ^ 2 * κ ^ 2 * W) = U := by
    have h1 := speed_eq_potential h.solution hI h.mem
    rw [← pairing_self, pairing_re_im, ← hU] at h1
    have h2 : ∑ i, m i * (α i * α i) + ∑ i, m i * (β i * β i) = U := by
      rw [← h1, ← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by simp only [hαd, hβd]; ring
    have h3 := dsum_prod (m := m) α α
    have h4 := dsum_prod (m := m) β β
    rw [cα, dsum_congr (h := fun i j ↦ (b * κ) ^ 2 * ((X j - X i) ^ 2 * (Y i j - T) ^ 2))
      (fun i j ↦ by rw [dα]; ring), dsum_smul, eW] at h3
    rw [cβ, dsum_congr (h := fun i j ↦ Ω ^ 2 * ((X j - X i) * (X j - X i))
        + (2 * Ω * (d * κ) * ((X j - X i) ^ 2 * (Y i j - T))
          + (d * κ) ^ 2 * ((X j - X i) ^ 2 * (Y i j - T) ^ 2)))
      (fun i j ↦ by rw [dβ]; ring), dsum_add, dsum_add, dsum_smul, dsum_smul, dsum_smul, eW, eW1,
      dJ] at h4
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hM.ne') ?_
    rw [← h2]; linear_combination h3 + h4
  set F2 := ∑ i, m i * (F i * F i) with hF2
  -- (iv) the second derivative of the potential
  have second : U * (2 * b ^ 2 * κ ^ 2 * V - Ω ^ 2 - d ^ 2 * κ ^ 2 * V) + F2 = 0 := by
    have h1 := power_one h.solution hI h.mem
    rw [pairing_re_im, pairing_re_im] at h1
    simp only [(h.jerk_parts _).1, (h.jerk_parts _).2, h.force, ofReal_re, ofReal_im, mul_zero,
      add_zero, mul_add, sum_add_distrib] at h1
    have h2 : ∑ i, m i * (α i * jerkRe m X α i)
        = -dsum m (fun i j ↦ (α j - α i) * (-2 * (α j - α i) * ker (X j - X i))) / 2 :=
      pair_sum_skew _ (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) α
    have h3 : ∑ i, m i * (β i * jerkIm m X β i)
        = -dsum m (fun i j ↦ (β j - β i) * ((β j - β i) * ker (X j - X i))) / 2 :=
      pair_sum_skew _ (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) β
    rw [dsum_congr (h := fun i j ↦ (-2 * (b * κ) ^ 2)
        * ((X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 2))
      (fun i j ↦ by rw [dα]; ring), dsum_smul, eV] at h2
    rw [dsum_congr (h := fun i j ↦ Ω ^ 2 * ((X j - X i) ^ 2 * ker (X j - X i))
        + (2 * Ω * (d * κ) * ((X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T))
          + (d * κ) ^ 2 * ((X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 2)))
      (fun i j ↦ by rw [dβ]; ring), dsum_add, dsum_add, dsum_smul, dsum_smul, dsum_smul, eV, e1,
      dU] at h3
    simp only [hF2, hF]
    linear_combination h1 - h2 - h3
  -- the normal equation gives the mixed term
  set ε : B → ℝ := fun i ↦ ∑ j, m j * ((e j - e i) * ker (X j - X i)) with hε
  have eτ : ∀ i, jerkIm m X β i = w * F i + d * ε i := fun i ↦ by
    simp only [jerkIm, hF, lineForce, hε, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by
      have : β j - β i = w * (X j - X i) + d * (e j - e i) := by rw [hβ1 j, hβ1 i]; ring
      rw [this]; ring
  have eκ : ∀ i, jerkRe m X α i = -2 * (c * F i + b * ε i) := fun i ↦ by
    simp only [jerkRe, hF, lineForce, hε, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by
      have : α j - α i = c * (X j - X i) + b * (e j - e i) := by rw [hα1 j, hα1 i]; ring
      rw [this]; ring
  have mixed : d * (∑ i, m i * (F i * ε i)) = 2 * w * F2 - U ^ 2 * (d * c / b + 2 * w) / J := by
    have hXkl : X k ≠ X l := fun e ↦ hkl (hX e)
    have aff : Aff o X fun i ↦ jerkIm m X β i - 3 * w * F i :=
      aff_of_triple hk hl hXkl fun i j n hi hj hn ↦ by
        have := (h.triples hi hj hn).2.2.1
        have b1 : β n - β i = w * (X n - X i) := by
          rw [hβ1 n, hβ1 i, hen n hn, hen i hi]; ring
        have b2 : β j - β i = w * (X j - X i) := by
          rw [hβ1 j, hβ1 i, hen j hj, hen i hi]; ring
        change (X j - X i) * (jerkIm m X β n - jerkIm m X β i)
          - (jerkIm m X β j - jerkIm m X β i) * (X n - X i)
          + 3 * ((F j - F i) * (β n - β i) - (β j - β i) * (F n - F i)) = 0 at this
        rw [b1, b2] at this
        linarith
    obtain ⟨A, C, hA⟩ := aff
    obtain ⟨C0, C2, hall⟩ : ∃ C0 C2, ∀ i, d * ε i - 2 * w * F i = C0 + C * X i + C2 * e i := by
      refine ⟨d * ε o - 2 * w * F o - C * X o, A - (d * ε o - 2 * w * F o - C * X o), fun i ↦ ?_⟩
      rcases eq_or_ne i o with rfl | hi
      · rw [heo]; ring
      · have h1 := hA i hi
        simp only [eτ] at h1
        rw [hen i hi]; linarith
    have sXF : ∑ i, m i * (X i * F i) = -U := by
      rw [pF, dsum_congr (h := fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i)) (fun i j ↦ by ring), dU]
      ring
    have seF : b * ∑ i, m i * (e i * F i) = c * U := by
      have : ∑ i, m i * (α i * F i) = (α o - c * X o) * (∑ i, m i * F i)
          + c * (∑ i, m i * (X i * F i)) + b * ∑ i, m i * (e i * F i) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by rw [hα1 i]; ring
      rw [αF, cF, sXF] at this; linarith
    have seX : b * ∑ i, m i * (e i * X i) = -(c * J) := by
      have : ∑ i, m i * (X i * α i) = (α o - c * X o) * (∑ i, m i * X i)
          + c * J + b * ∑ i, m i * (e i * X i) := by
        simp only [hJ, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by rw [hα1 i]; ring
      rw [xα, cX] at this; linarith
    have sXε : ∑ i, m i * (X i * ε i) = ∑ i, m i * (e i * F i) := by
      rw [pF]
      have := pair_sum_skew (m := m) (fun i j ↦ (e j - e i) * ker (X j - X i))
        (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) X
      refine this.trans ?_
      congr 2
      exact dsum_congr fun i j ↦ by ring
    have t1 : d * (∑ i, m i * (F i * ε i)) - 2 * w * F2
        = C0 * (∑ i, m i * F i) + C * (∑ i, m i * (X i * F i)) + C2 * ∑ i, m i * (e i * F i) := by
      simp only [hF2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by linear_combination (m i * F i) * hall i
    have t2 : d * (∑ i, m i * (X i * ε i)) - 2 * w * (∑ i, m i * (X i * F i))
        = C0 * (∑ i, m i * X i) + C * J + C2 * ∑ i, m i * (e i * X i) := by
      simp only [hJ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by linear_combination (m i * X i) * hall i
    rw [cF, sXF] at t1
    rw [sXε, sXF, cX] at t2
    have seF' : ∑ i, m i * (e i * F i) = c * U / b := by rw [eq_div_iff hb]; linarith
    have seX' : ∑ i, m i * (e i * X i) = -(c * J) / b := by rw [eq_div_iff hb]; linarith
    rw [seF'] at t1 t2
    rw [seX'] at t2
    field_simp at t1 t2 ⊢
    linear_combination J * t1 + U * t2
  -- (v) the third derivative of the potential
  have third : 8 * (∑ i, m i * (F i * jerkRe m X α i)) / 2
      + U * (-6 * (b * κ) ^ 3 * j₃ + 9 * (b * κ) * (2 * Ω * (d * κ) * V + (d * κ) ^ 2 * j₃)) = 0 := by
    have h1 := power_two h.solution hI h.mem
    rw [pairing_re_im, pairing_re_im] at h1
    simp only [(h.jerk_parts _).1, (h.snap_parts _).1, (h.snap_parts _).2, h.force, ofReal_re,
      ofReal_im, zero_mul, add_zero, mul_add, sum_add_distrib] at h1
    have h2 : ∑ i, m i * (α i * snapRe m X α β F i) = -dsum m (fun i j ↦ (α j - α i)
        * ((-2 * (F j - F i) + (6 * (α j - α i) ^ 2 - 3 * (β j - β i) ^ 2) / (X j - X i))
          * ker (X j - X i))) / 2 :=
      pair_sum_skew _ (fun i j ↦ by
        rw [← neg_sub (X j) (X i), ker_neg, div_neg]; ring) α
    have h3 : ∑ i, m i * (β i * snapIm m X α β i) = -dsum m (fun i j ↦ (β j - β i)
        * (-6 * (α j - α i) * (β j - β i) / (X j - X i) * ker (X j - X i))) / 2 :=
      pair_sum_skew _ (fun i j ↦ by
        rw [← neg_sub (X j) (X i), ker_neg, div_neg]; ring) β
    have h4 : ∑ i, m i * (F i * jerkRe m X α i)
        = -dsum m (fun i j ↦ (F j - F i) * (-2 * (α j - α i) * ker (X j - X i))) / 2 :=
      pair_sum_skew _ (fun i j ↦ by rw [← neg_sub (X j) (X i), ker_neg]; ring) F
    have h5 : dsum m (fun i j ↦ (α j - α i)
        * ((-2 * (F j - F i) + (6 * (α j - α i) ^ 2 - 3 * (β j - β i) ^ 2) / (X j - X i))
          * ker (X j - X i)))
        + dsum m (fun i j ↦ (β j - β i)
          * (-6 * (α j - α i) * (β j - β i) / (X j - X i) * ker (X j - X i)))
        = dsum m (fun i j ↦ (F j - F i) * (-2 * (α j - α i) * ker (X j - X i)))
          + ((6 * (b * κ) ^ 3 - 9 * (b * κ) * (d * κ) ^ 2)
              * dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 3)
            + (-(18 * (b * κ) * Ω * (d * κ))
              * dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T) ^ 2)
            + -(9 * (b * κ) * Ω ^ 2)
              * dsum m (fun i j ↦ (X j - X i) ^ 2 * ker (X j - X i) * (Y i j - T)))) := by
      rw [← dsum_smul, ← dsum_smul, ← dsum_smul, ← dsum_add, ← dsum_add, ← dsum_add, ← dsum_add]
      refine dsum_congr fun i j ↦ ?_
      rcases eq_or_ne j i with rfl | hij
      · simp
      have hx : X j - X i ≠ 0 := sub_ne_zero.2 fun e ↦ hij (hX e)
      rw [dα, dβ]; field_simp; ring
    rw [eV, ej, e1] at h5
    simp only [hF] at h2 h4 h5 ⊢
    linear_combination h1 - h2 - h3 + h5 / 2 + h4
  have mix2 : ∑ i, m i * (F i * jerkRe m X α i) = -2 * (c * F2 + b * ∑ i, m i * (F i * ε i)) := by
    simp only [hF2, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [eκ]; ring
  -- combine
  have G : J * F2 - U ^ 2 = J * (U * κ ^ 2 * ((d ^ 2 - 2 * b ^ 2) * V - (b ^ 2 + d ^ 2) * W)) := by
    linear_combination J * second + U * speed
  have S1 : J * ∑ i, m i * (F i * jerkRe m X α i) = -12 * b * κ * (J * F2 - U ^ 2) := by
    rw [mix2]
    have h1 : d * (∑ i, m i * (F i * ε i)) * (b * J)
        = 2 * w * F2 * (b * J) - U ^ 2 * (d * c + 2 * w * b) := by rw [mixed]; field_simp
    refine mul_left_cancel₀ hd ?_
    linear_combination -2 * h1 + 2 * (J * F2 - U ^ 2) * hrel
  have fin : d ^ 2 * (V * (2 + 9 * T) + 3 * j₃ + 16 * W) + b ^ 2 * (32 * V + 16 * W - 2 * j₃) = 0 := by
    have hne : 3 * J * U * b * κ ^ 3 ≠ 0 := by positivity
    refine mul_left_cancel₀ hne ?_
    rw [G] at S1
    have hΩd : Ω = d * κ * (3 + 3 / 2 * T) := by rw [hΩ, hw]; ring
    rw [hΩd] at third
    linear_combination J * third - 4 * S1
  have hW0 : 0 ≤ W := sum_nonneg fun z _ ↦ mul_nonneg (hP0 z) (sq_nonneg _)
  have p1 : 0 < d ^ 2 * (V * (2 + 9 * T) + 3 * j₃ + 16 * W) := mul_pos (by positivity) ineq
  have p2 : 0 ≤ b ^ 2 * (32 * V + 16 * W - 2 * j₃) :=
    mul_nonneg (sq_nonneg b) (by linarith)
  linarith

end RealCrossing

end Saari
