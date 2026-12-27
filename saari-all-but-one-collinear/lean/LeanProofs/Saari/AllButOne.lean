import LeanProofs.Saari.FiveBody
import LeanProofs.Saari.ImagMain

/-!
# Saari's conjecture when all bodies but one stay on a moving line

The assembly: rotate the plane so that the line at the crossing is the real axis, show that the
velocities there are perpendicular to it, and apply the imaginary-time argument.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

/-- At a crossing the velocities are perpendicular to the line. -/
theorem RealCrossing.perpendicular {o : B} {t : ℝ} {X : B → ℝ} (h : RealCrossing m s q v a o t X)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r)) (hcard : 5 ≤ Fintype.card B) :
    ∀ i, (v t i).re = 0 := by
  have hX := h.injective
  have hm := h.solution.positive
  have hTc : (univ.erase o).card = Fintype.card B - 1 := by
    rw [card_erase_of_mem (mem_univ o), card_univ]
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.1 (show 1 < (univ.erase o).card by omega)
  have hk := (mem_erase.1 hk).1
  have hl := (mem_erase.1 hl).1
  obtain ⟨w, d, hβ, h0, h1⟩ := h.relation hk hl hkl
  have hw := h.spin_ne_zero hI hcard hβ h0
  obtain ⟨c, b, hα, A, C, hA⟩ := h1 hw
  have hx : ∀ i, i ≠ o → X i - X o ≠ 0 := fun i hi ↦ sub_ne_zero.2 fun e ↦ hi (hX e)
  have hinj : ∀ i ∈ univ.erase o, ∀ j ∈ univ.erase o, i ≠ j →
      (X i - X o)⁻¹ ≠ (X j - X o)⁻¹ := fun i _ j _ hij e ↦
    hij (hX (by have := inv_injective e; linarith))
  have hne : ∀ i ∈ univ.erase o, (X i - X o)⁻¹ ≠ 0 := fun i hi ↦
    inv_ne_zero (hx i (mem_erase.1 hi).1)
  by_cases hb : b = 0
  · -- the velocities are proportional to the positions, so constant inertia makes them zero
    have hα' : ∀ i, (v t i).re = (v t o).re - c * X o + c * X i := fun i ↦ by
      rcases eq_or_ne i o with rfl | hi
      · ring
      · have := hα i hi; rw [hb] at this; linarith
    have cX : ∑ i, m i * X i = 0 := by
      have := h.solution.centered t h.mem
      simp only [h.position] at this; exact_mod_cast this
    have cα : ∑ i, m i * (v t i).re = 0 := by
      have h1 : HasDerivAt (fun r ↦ ∑ i, (m i : ℂ) * q r i) (∑ i, (m i : ℂ) * v t i) t :=
        HasDerivAt.fun_sum fun i _ ↦ (h.solution.position t h.mem i).const_mul _
      have h2 := h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [h.solution.domain.mem_nhds h.mem] with r hr
          using h.solution.centered r hr))
      have := congrArg Complex.re h2
      simpa [Complex.re_sum] using this
    have hM : 0 < ∑ i, m i := sum_pos (fun i _ ↦ hm i) ⟨o, mem_univ o⟩
    have e1 : (v t o).re - c * X o = 0 := by
      have : ∑ i, m i * (v t i).re = ((v t o).re - c * X o) * (∑ i, m i) + c * ∑ i, m i * X i := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by rw [hα' i]; ring
      rw [cα, cX, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hM.ne'
    have e2 : ∀ i, (v t i).re = c * X i := fun i ↦ by rw [hα' i, e1, zero_add]
    have e3 : c * ∑ i, m i * (X i * X i) = 0 := by
      have := pairing_position_velocity h.solution hI h.mem
      rw [pairing_re_im] at this
      simp only [h.position, ofReal_re, ofReal_im, zero_mul, add_zero, e2] at this
      rw [← this, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    rcases mul_eq_zero.1 e3 with hc | hJ
    · intro i; rw [e2 i, hc, zero_mul]
    · exfalso
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hm i).le (mul_self_nonneg (X i))).1 hJ
      have z : ∀ i, X i = 0 := fun i ↦ by
        have := (mul_eq_zero.1 (h2 i (mem_univ i))).resolve_left (hm i).ne'
        exact mul_self_eq_zero.1 this
      exact hkl (hX ((z k).trans (z l).symm))
  exfalso
  have hd : d ≠ 0 := by
    intro hd
    have := kernel_card_le (T := univ.erase o) (u := fun i ↦ (X i - X o)⁻¹)
      (A := -(A + C * X o) / (2 * w * b)) (B := -C / (2 * w * b)) hinj hne (fun i hi ↦ by
        have h1 := hA i (mem_erase.1 hi).1
        have h2 := hx i (mem_erase.1 hi).1
        rw [hd] at h1
        rw [abs_inv]
        change ker (X i - X o) * _ = _
        have h3 : ker (X i - X o) = -(A + C * X i) / (2 * w * b) := by
          rw [eq_div_iff (by positivity)]
          simp only [mul_zero, zero_div, zero_add, zero_sub] at h1
          linarith
        rw [h3]; field_simp; ring)
    omega
  set κ := (c * d + 2 * w * b) / (6 * b * d) with hκ
  have hrel : 6 * b * d * κ = c * d + 2 * w * b := by rw [hκ]; field_simp
  have hbd : 6 * b * d ≠ 0 := by positivity
  have hR : ∀ i ∈ univ.erase o, Rel κ ((A + C * X o) / (6 * b * d)) (C / (6 * b * d))
      (X i - X o)⁻¹ := fun i hi ↦ by
    have h1 := hA i (mem_erase.1 hi).1
    have h2 := hx i (mem_erase.1 hi).1
    unfold Rel
    rw [abs_inv]
    change ker (X i - X o) * _ * _ = _
    rw [← hrel] at h1
    field_simp at h1 ⊢
    linear_combination h1
  have hcard4 := card_le_four hinj hne hR
  have hκ0 : κ ≠ 0 := by
    intro e
    have := rel_zero_card hinj hne (by rw [e] at hR; exact hR)
    omega
  obtain ⟨α', β', b1, b2, b3, b4, b5⟩ := four_bounds (T := univ.erase o)
    (y := fun i ↦ (X i - X o)⁻¹ / κ) (by omega)
    (fun i hi j hj hij e ↦ hinj i hi j hj hij (by field_simp at e ⊢; linarith))
    (fun i hi ↦ div_ne_zero (hne i hi) hκ0) (fun i hi ↦ (hR i hi).scale hκ0)
  exact h.five_contradiction hI hk hl hkl hb hd hκ0 hrel hβ hα b1 b2 b3 b4
    fun i hi ↦ b5 i (mem_erase.2 ⟨hi, mem_univ i⟩)

omit [DecidableEq B] in
lemma inertia_rotate {u : ℂ} (hu : ‖u‖ = 1) (p : B → ℂ) :
    inertia m (fun i ↦ u * p i) = inertia m p := by
  simp [inertia, hu]

/-- A rotated solution is a solution. -/
lemma Solution.rotate (h : Solution m s q v a) {u : ℂ} (hu : ‖u‖ = 1) :
    Solution m s (fun t i ↦ u * q t i) (fun t i ↦ u * v t i) (fun t i ↦ u * a t i) where
  positive := h.positive
  domain := h.domain
  interval := h.interval
  position t ht i := (h.position t ht i).const_mul u
  velocity t ht i := (h.velocity t ht i).const_mul u
  centered t ht := by
    have := h.centered t ht
    calc ∑ i, (m i : ℂ) * (u * q t i) = u * ∑ i, (m i : ℂ) * q t i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  regular t ht i j e := h.regular t ht (mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hu]; simp)) e)
  equation t ht i := by
    have := h.equation t ht i
    simp only [this, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, norm_mul, hu, one_mul]; ring

/-- Collinear complex numbers have vanishing determinants. -/
lemma collinear_im {S : Set ℂ} (h : Collinear ℝ S) {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) : (conj (y - x) * (z - x)).im = 0 := by
  obtain ⟨e, he⟩ := (collinear_iff_of_mem hx).1 h
  obtain ⟨r, hr⟩ := he y hy
  obtain ⟨r', hr'⟩ := he z hz
  rw [hr, hr']
  simp [vadd_eq_add]; ring

/-- The main theorem. -/
theorem allButOneOnALine : AllButOneOnALine := by
  intro B _ _ m s q v a o hcard h hI hline hcross
  obtain ⟨t, ht, hcol⟩ := hcross
  obtain ⟨k, l, hkl⟩ : ∃ k l : B, k ≠ l := Fintype.exists_pair_of_one_lt_card (by omega)
  haveI : Nontrivial B := ⟨k, l, hkl⟩
  -- the direction of the line at the crossing
  set g := q t l - q t k with hg
  have hg0 : g ≠ 0 := h.gap_ne ht hkl.symm
  set u : ℂ := conj g / (‖g‖ : ℂ) with hu
  have hn : (‖g‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hg0
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hg0)]
  have h' := h.rotate hu1
  have hreal : ∀ i j, (u * q t j - u * q t i).im = 0 := by
    have base : ∀ i, (u * q t i - u * q t k).im = 0 := fun i ↦ by
      have h1 := collinear_im hcol (Set.mem_range_self k) (Set.mem_range_self l)
        (Set.mem_range_self i)
      have : u * q t i - u * q t k = (conj g * (q t i - q t k)) / ((‖g‖ : ℝ) : ℂ) := by
        rw [hu]; field_simp
      rw [this, Complex.div_ofReal_im, h1, zero_div]
    intro i j
    have h1 := base i; have h2 := base j
    simp only [Complex.sub_im] at h1 h2 ⊢; linarith
  have him : ∀ i, (u * q t i).im = 0 := fun i ↦ by
    have hc := congrArg Complex.im (h'.centered t ht)
    simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] at hc
    have hM : 0 < ∑ j, m j := sum_pos (fun i _ ↦ h.positive i) ⟨i, mem_univ i⟩
    have : ∑ j, m j * (u * q t j).im = (∑ j, m j) * (u * q t i).im := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      have := hreal i j
      rw [Complex.sub_im] at this
      rw [sub_eq_zero.1 this]
    rw [this] at hc
    exact (mul_eq_zero.1 hc).resolve_left hM.ne'
  have hI' : ∀ t ∈ s, ∀ r ∈ s, inertia m (fun i ↦ u * q t i) = inertia m (fun i ↦ u * q r i) :=
    fun t ht r hr ↦ by rw [inertia_rotate hu1, inertia_rotate hu1]; exact hI t ht r hr
  have hline' : ∀ r ∈ s, ∀ i j n, i ≠ o → j ≠ o → n ≠ o →
      (conj (u * q r j - u * q r i) * (u * q r n - u * q r i)).im = 0 := by
    intro r hr i j n hi hj hn
    have h1 := collinear_im (hline r hr) (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj)
      (Set.mem_image_of_mem _ hn)
    have h2 : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; simp
    have : conj (u * q r j - u * q r i) * (u * q r n - u * q r i)
        = conj (q r j - q r i) * (q r n - q r i) := by
      rw [← mul_sub, ← mul_sub, map_mul]
      linear_combination (conj (q r j - q r i) * (q r n - q r i)) * h2
    rw [this]; exact h1
  have hRC : RealCrossing m s (fun t i ↦ u * q t i) (fun t i ↦ u * v t i) (fun t i ↦ u * a t i) o t
      (fun i ↦ (u * q t i).re) :=
    ⟨h', ht, hline', fun i ↦ Complex.ext (by simp) (by simpa using him i)⟩
  have hperp := hRC.perpendicular hI' hcard
  obtain ⟨k', hk', l', hl', hkl'⟩ := one_lt_card.1 (show 1 < (univ.erase o).card by
    rw [card_erase_of_mem (mem_univ o), card_univ]; omega)
  have hC : Crossing m s (fun t i ↦ u * q t i) (fun t i ↦ u * v t i) (fun t i ↦ u * a t i) o t
      (inertia m (fun i ↦ u * q t i)) (fun i ↦ (u * q t i).re) (fun i ↦ (u * v t i).im) := by
    refine ⟨h', ht, fun r hr ↦ hI' r hr t ht, fun r hr i j n hi hj hn ↦ ?_, hRC.position,
      fun i ↦ Complex.ext ?_ ?_⟩
    · have h1 := hline' r hr i j n hi hj hn
      have h2 := Complex.conj_eq_iff_im.2 h1
      rw [map_mul, Complex.conj_conj] at h2
      rw [h2]; ring
    · have := hperp i
      rw [this]; simp
    · simp
  have heq := equality_of_crossing (mem_erase.1 hk').1 (mem_erase.1 hl').1 hkl' hC
    fun r hr ↦ speed_eq_potential h' hI' hr
  obtain ⟨ω, hω⟩ := uniform_rotation_of_equality h' hI' ⟨t, ht, heq⟩
  refine ⟨ω, fun x hx r hr i ↦ ?_⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; simp)
  refine mul_left_cancel₀ hu0 ?_
  rw [hω x hx r hr i]; ring

end Saari
