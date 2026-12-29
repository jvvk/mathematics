/-
Pentagram petal probability (MO 470132): the algebraic core of the computer-assisted proof that
P(A_0^2 < A_1 A_2) < 1/2.

Normalised half-gaps `a b c d e` (sum 1), `s x = sin (π x)`. The petal areas are
`A_k = 2 s(g_k)^2 s(g_{k+4})^2 s(g_{k+2}) / (s(g_{k+1}+g_{k+4}) s(g_k+g_{k+3}))` with the gaps rotated by `k`
(hand derivation in ATTEMPTS.md; not formalised here). Formalised in this file:

* `ptolemy`: `sin z sin y + sin(x+y+z) sin x = sin(x+y) sin(x+z)`.
* `ratio_factor`: `A_0^2/(A_1 A_2) = D^2 q^3 (q + C)` with `C = s(u)/s(d)`, `D = s(a)s(u)/(s(t)s(a+d))`,
  `q = s(e)/s(b)`, `u = a + c`, `t = b + e`.
* `q_strictMonoOn`: with `t` fixed, `q = s(e)/s(t-e)` is strictly increasing in `e ∈ (0,t)`.
* `slice_angle`: the crossing point `e*` of a slice is `arg(1 + q* e^{iπt}) / π`.
* `root_bracket`: the enclosure of the quartic root used by the interval certificate.

Not formalised (proved in the paper, checked by the interval program `certify.cpp`): the reduction of the
probability to `24 ∫∫∫ E`, the strip bounds and the trapezoidal-rule error, and the finite interval sum.
-/
import Mathlib

open Real

noncomputable section

namespace Pentagram

/-- `s x = sin (π x)`. -/
def s (x : ℝ) : ℝ := Real.sin (π * x)

/-- Ptolemy's identity in sine form. -/
theorem ptolemy (x y z : ℝ) :
    Real.sin z * Real.sin y + Real.sin (x + y + z) * Real.sin x =
      Real.sin (x + y) * Real.sin (x + z) := by
  simp only [Real.sin_add, Real.cos_add]
  linear_combination (-(Real.sin y * Real.sin z)) * Real.sin_sq_add_cos_sq x

/-- Petal area at vertex `P_0` in terms of the half-gaps. -/
def area (a b c d e : ℝ) : ℝ := 2 * s a ^ 2 * s e ^ 2 * s c / (s (b + e) * s (a + d))

/-- `s (1 - x) = s x`. -/
lemma s_one_sub (x : ℝ) : s (1 - x) = s x := by
  unfold s; rw [mul_sub, mul_one, Real.sin_pi_sub]

/-- The factorisation `A_0^2 / (A_1 A_2) = D^2 q^3 (q + C)`. -/
theorem ratio_factor (a b c d e : ℝ) (hsum : a + b + c + d + e = 1)
    (ha : s a ≠ 0) (hb : s b ≠ 0) (hc : s c ≠ 0) (hd : s d ≠ 0) (he : s e ≠ 0)
    (hbe : s (b + e) ≠ 0) (had : s (a + d) ≠ 0) (hac : s (c + a) ≠ 0) :
    area a b c d e ^ 2 / (area b c d e a * area c d e a b) =
      (s a * s (a + c) / (s (b + e) * s (a + d))) ^ 2 * (s e / s b) ^ 3 *
        (s e / s b + s (a + c) / s d) := by
  -- the one trigonometric input: s(e)s(d) + s(a+c)s(b) = s(b+d)s(b+e)
  have key : s e * s d + s (a + c) * s b = s (d + b) * s (b + e) := by
    have hu : a + c = 1 - (π * b + π * d + π * e) / π := by
      field_simp; linarith
    have h1 : s (a + c) = Real.sin (π * b + π * d + π * e) := by
      rw [hu, s_one_sub]; unfold s; congr 1; field_simp
    rw [h1]
    have := ptolemy (π * b) (π * d) (π * e)
    unfold s
    rw [show π * (d + b) = π * b + π * d by ring, show π * (b + e) = π * b + π * e by ring]
    linarith
  have hca : s (c + a) = s (a + c) := by rw [add_comm]
  unfold area
  rw [hca]
  rw [hca] at hac
  field_simp
  linarith [key]

lemma s_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < s x := by
  unfold s; apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

/-- `s(y) s(t-x) - s(x) s(t-y) = s(t) s(y-x)`. -/
lemma cross_identity (t x y : ℝ) : s y * s (t - x) - s x * s (t - y) = s t * s (y - x) := by
  unfold s
  simp only [mul_sub, Real.sin_sub]
  ring

/-- `q(e) = s(e)/s(t-e)` is strictly increasing on `(0,t)` for `0 < t < 1`. -/
theorem q_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (fun e => s e / s (t - e)) (Set.Ioo 0 t) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioo] at hx hy
  have p1 := s_pos (sub_pos.2 hx.2) (by linarith : t - x < 1)
  have p2 := s_pos (sub_pos.2 hy.2) (by linarith : t - y < 1)
  have p3 : 0 < s t * s (y - x) := mul_pos (s_pos ht0 ht1) (s_pos (by linarith) (by linarith))
  rw [div_lt_div_iff₀ p1 p2]
  have := cross_identity t x y
  linarith

/-- The quartic `F(q) = D^2 q^3 (q + C)`. -/
def F (C D q : ℝ) : ℝ := D ^ 2 * q ^ 3 * (q + C)

lemma F_lt {C D x y : ℝ} (hC : 0 < C) (hD : D ≠ 0) (hx : 0 < x) (hxy : x < y) : F C D x < F C D y := by
  unfold F
  have hD2 : 0 < D ^ 2 := by positivity
  have h3 : x ^ 3 < y ^ 3 := by gcongr
  have : x ^ 3 * (x + C) < y ^ 3 * (y + C) := by
    have : 0 < x + C := by linarith
    have hy : 0 < y := by linarith
    calc x ^ 3 * (x + C) < y ^ 3 * (x + C) := by gcongr
      _ < y ^ 3 * (y + C) := by have : 0 < y ^ 3 := by positivity
                                gcongr
  nlinarith

/-- On a slice, the event `R < 1` (that is `F(q(e)) < 1`) holds exactly for `e < e*`, where `q(e*) = q*`
is the root of `F = 1`. So the slice is the interval `(0, e*)`. -/
theorem slice_set {t C D qs es : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hC : 0 < C) (hD : D ≠ 0)
    (hes : es ∈ Set.Ioo 0 t) (hq : s es / s (t - es) = qs) (hF : F C D qs = 1)
    {e : ℝ} (he : e ∈ Set.Ioo 0 t) :
    F C D (s e / s (t - e)) < 1 ↔ e < es := by
  have mono := q_strictMonoOn ht0 ht1
  have qpos : ∀ x ∈ Set.Ioo (0 : ℝ) t, 0 < s x / s (t - x) := fun x hx =>
    div_pos (s_pos hx.1 (by linarith [hx.2])) (s_pos (sub_pos.2 hx.2) (by linarith [hx.1]))
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have m := mono hes he hlt
      simp only at m
      have := F_lt hC hD (qpos es hes) m
      rw [hq, hF] at this
      linarith
    · subst heq; rw [hq, hF] at h; linarith
  · intro hlt
    have m := mono he hes hlt
    simp only at m
    have := F_lt hC hD (qpos e he) m
    rw [hq, hF] at this
    exact this

lemma cplx_eq {q c sn r c' sn' : ℝ} (h1 : 1 + q * c = r * c') (h2 : q * sn = r * sn') :
    (1 + (q : ℂ) * ((c : ℂ) + (sn : ℂ) * Complex.I)) = (r : ℂ) * ((c' : ℂ) + (sn' : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp <;> linarith

/-- The crossing point as an angle: `arg (1 + q (cos πt + i sin πt)) = π e` when `q = s(e)/s(t-e)`. -/
theorem slice_angle {t e : ℝ} (ht1 : t < 1) (he : e ∈ Set.Ioo 0 t) :
    Complex.arg (1 + ((s e / s (t - e) : ℝ) : ℂ) *
      ((Real.cos (π * t) : ℂ) + (Real.sin (π * t) : ℂ) * Complex.I)) = π * e := by
  have hb := s_pos (sub_pos.2 he.2) (by linarith [he.1])
  have ht := s_pos (by linarith [he.1, he.2] : 0 < t) ht1
  have hre : s (t - e) + s e * Real.cos (π * t) = s t * Real.cos (π * e) := by
    unfold s; rw [show π * t = π * (t - e) + π * e by ring]
    simp only [Real.sin_add, Real.cos_add]
    linear_combination (-(Real.sin (π * (t - e)))) * Real.sin_sq_add_cos_sq (π * e)
  have him : s e * Real.sin (π * t) = s t * Real.sin (π * e) := by
    unfold s; rw [show π * t = π * (t - e) + π * e by ring]
    simp only [Real.sin_add]
    ring
  rw [cplx_eq (r := s t / s (t - e)) (c' := Real.cos (π * e)) (sn' := Real.sin (π * e))]
  · rw [Complex.arg_real_mul _ (div_pos ht hb)]
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by nlinarith [Real.pi_pos, he.1], by nlinarith [Real.pi_pos, he.1, he.2]⟩
  · field_simp; ring_nf at hre ⊢; linarith
  · field_simp; ring_nf at him ⊢; linarith

/-- Root enclosure used by the certificate: if `F(q) ∈ [Fl, Fh]` with `Fl > 0`, then the positive root `q*` of
`F = 1` lies in `[q / max 1 Fh, q / min 1 Fl]`. -/
theorem root_bracket {C D q qs Fl Fh : ℝ} (hC : 0 < C) (hD : D ≠ 0) (hq : 0 < q) (hqs : 0 < qs)
    (hF : F C D qs = 1) (hl : Fl ≤ F C D q) (hh : F C D q ≤ Fh) (hFl : 0 < Fl) :
    q / max 1 Fh ≤ qs ∧ qs ≤ q / min 1 Fl := by
  -- G(x) = F(x)/x = D^2 x^2 (x + C) is increasing too
  have G : ∀ x y, 0 < x → x ≤ y → F C D x / x ≤ F C D y / y := by
    intro x y hx hxy
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have e1 : F C D x / x = D ^ 2 * x ^ 2 * (x + C) := by unfold F; field_simp
    have e2 : F C D y / y = D ^ 2 * y ^ 2 * (y + C) := by unfold F; field_simp
    rw [e1, e2]
    have : x ^ 2 * (x + C) ≤ y ^ 2 * (y + C) := by
      have : 0 ≤ x + C := by linarith
      calc x ^ 2 * (x + C) ≤ y ^ 2 * (x + C) := by gcongr
        _ ≤ y ^ 2 * (y + C) := by gcongr
    have : 0 ≤ D ^ 2 := sq_nonneg D
    nlinarith
  have hFq : 0 < F C D q := lt_of_lt_of_le hFl hl
  rcases le_total 1 (F C D q) with h1 | h1
  · -- F(q) ≥ 1: q/F(q) ≤ q* ≤ q
    have hle : qs ≤ q := by
      by_contra h; push Not at h; have := F_lt hC hD hq h; linarith
    have hG := G qs q hqs hle
    rw [hF] at hG
    have lo : q / F C D q ≤ qs := by
      rw [div_le_iff₀ hFq]; rw [div_le_div_iff₀ hqs hq] at hG; linarith
    constructor
    · calc q / max 1 Fh ≤ q / F C D q := by
            apply div_le_div_of_nonneg_left hq.le hFq (le_trans hh (le_max_right 1 Fh))
        _ ≤ qs := lo
    · calc qs ≤ q := hle
        _ ≤ q / min 1 Fl := by
            rw [le_div_iff₀ (lt_min one_pos hFl)]
            nlinarith [min_le_left 1 Fl]
  · -- F(q) ≤ 1: q ≤ q* ≤ q/F(q)
    have hle : q ≤ qs := by
      by_contra h; push Not at h; have := F_lt hC hD hqs h; linarith
    have hG := G q qs hq hle
    rw [hF] at hG
    have hi : qs ≤ q / F C D q := by
      rw [le_div_iff₀ hFq]; rw [div_le_div_iff₀ hq hqs] at hG; linarith
    constructor
    · calc q / max 1 Fh ≤ q := by
            rw [div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left 1 Fh))]
            nlinarith [le_max_left 1 Fh]
        _ ≤ qs := hle
    · calc qs ≤ q / F C D q := hi
        _ ≤ q / min 1 Fl := by
            apply div_le_div_of_nonneg_left hq.le (lt_min one_pos hFl)
            exact le_trans (min_le_right 1 Fl) hl

end Pentagram
