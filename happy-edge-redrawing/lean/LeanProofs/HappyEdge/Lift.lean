import LeanProofs.HappyEdge.Compression

/-!
# Lifting, the margin `b`, and the compressed covering map

Formalises the covering-space and coordinate steps of Sections 3 and 4 of the happy-edge paper.

* `lift_end_eq_of_simplyConnected`: the endpoint step of Lemma 3 (zero net turning). Two paths with the same
  endpoints inside a simply connected subset of the base lift, from one starting point, to paths with the
  same endpoint. In the paper the subset is the sphere minus the current arc of the happy edge.
* `margin`: the function `b(x) = min (1/4) (dist (x, K') / 2)`; it is continuous, lies in `(0, 1/4]`, and every
  point of `K'` in the band `0 < y < 1` has `b(x) < y < 1 - b(x)`.
* `cover` and `squeeze`: `π(x + iy) = exp (x + 2π i y)` and `F(x + iy) = π (x + i φ_{b(x)} y)`. We prove that
  `F` agrees with `π` on the band `b(x) ≤ y ≤ 1 - b(x)`, preserves the modulus, is injective, and never takes
  a value on the closed ray `[0, ∞)`, which is `e₀` in the paper's coordinates.
* `common_point_pullback`: a common point of two compressed lifts comes from a common point of the original
  curves (Lemma 4(3)), and compressed lifts that agree come from curves that agree (Lemma 4(4)).
-/

open Real Complex

namespace HappyEdge

/-- Endpoint step of Lemma 3: paths in a simply connected subset with common endpoints have lifts, from a
common starting point, with a common endpoint. -/
theorem lift_end_eq_of_simplyConnected {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (U : Set X) [SimplyConnectedSpace U]
    (γ₀ γ₁ : C(unitInterval, X)) (h0 : γ₀ 0 = γ₁ 0) (h1 : γ₀ 1 = γ₁ 1)
    (hU₀ : ∀ t, γ₀ t ∈ U) (hU₁ : ∀ t, γ₁ t ∈ U) (e : E) (he₀ : γ₀ 0 = p e) (he₁ : γ₁ 0 = p e) :
    cov.liftPath γ₀ e he₀ 1 = cov.liftPath γ₁ e he₁ 1 := by
  apply cov.liftPath_apply_one_eq_of_homotopicRel
  let P₀ : Path (⟨γ₀ 0, hU₀ 0⟩ : U) ⟨γ₀ 1, hU₀ 1⟩ :=
    { toFun := Set.codRestrict γ₀ U hU₀
      continuous_toFun := γ₀.continuous.codRestrict hU₀
      source' := rfl
      target' := rfl }
  let P₁ : Path (⟨γ₀ 0, hU₀ 0⟩ : U) ⟨γ₀ 1, hU₀ 1⟩ :=
    { toFun := Set.codRestrict γ₁ U hU₁
      continuous_toFun := γ₁.continuous.codRestrict hU₁
      source' := Subtype.ext h0.symm
      target' := Subtype.ext h1.symm }
  have h : P₀.toContinuousMap.HomotopicRel P₁.toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic P₀ P₁
  have h' := h.comp_continuousMap ⟨Subtype.val, continuous_subtype_val⟩
  convert h' using 1 <;> ext <;> rfl

/-- The margin `b(x)` of Section 4, for a set `K'` of the strip. -/
noncomputable def margin (K' : Set ℂ) (x : ℝ) : ℝ := min (1 / 4) (Metric.infDist (x : ℂ) K' / 2)

theorem continuous_margin (K' : Set ℂ) : Continuous (margin K') :=
  continuous_const.min ((Metric.continuous_infDist_pt K').comp continuous_ofReal |>.div_const 2)

theorem margin_le (K' : Set ℂ) (x : ℝ) : margin K' x ≤ 1 / 4 := min_le_left _ _

/-- `b(x) > 0` when `K'` is closed, nonempty and misses the real line (which lies over the interior of `e₀`). -/
theorem margin_pos {K' : Set ℂ} (hc : IsClosed K') (hne : K'.Nonempty)
    (hline : ∀ x : ℝ, (x : ℂ) ∉ K') (x : ℝ) : 0 < margin K' x := by
  have := (hc.notMem_iff_infDist_pos hne).1 (hline x)
  exact lt_min (by norm_num) (by linarith)

/-- Every point `x + iy` of `K'` with `0 < y < 1` lies strictly inside the band `b(x) < y < 1 - b(x)`,
provided `K'` is invariant under the deck translation `z ↦ z - i` and misses the real line. -/
theorem margin_band {K' : Set ℂ} (hc : IsClosed K') (hshift : ∀ z ∈ K', z - Complex.I ∈ K')
    (hline : ∀ x : ℝ, (x : ℂ) ∉ K') {z : ℂ} (hz : z ∈ K') (h0 : 0 < z.im) (h1 : z.im < 1) :
    margin K' z.re < z.im ∧ z.im < 1 - margin K' z.re := by
  have hpos := margin_pos hc ⟨z, hz⟩ hline z.re
  have d1 : Metric.infDist (z.re : ℂ) K' ≤ z.im := by
    refine (Metric.infDist_le_dist_of_mem hz).trans (le_of_eq ?_)
    rw [Complex.dist_eq]
    have : (z.re : ℂ) - z = -(z.im * Complex.I) := by
      apply Complex.ext <;> simp
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0]
  have d2 : Metric.infDist (z.re : ℂ) K' ≤ 1 - z.im := by
    refine (Metric.infDist_le_dist_of_mem (hshift z hz)).trans (le_of_eq ?_)
    rw [Complex.dist_eq]
    have : (z.re : ℂ) - (z - Complex.I) = ((1 - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have m1 : margin K' z.re ≤ Metric.infDist (z.re : ℂ) K' / 2 := min_le_right _ _
  constructor <;> linarith

/-- The covering map `π(x + iy) = exp (x + 2π i y)` of `ℂ*`. -/
noncomputable def cover (z : ℂ) : ℂ := Complex.exp (z.re + 2 * π * Complex.I * z.im)

/-- The compressed map `F(x + iy) = π (x + i φ_{b(x)} y)`. -/
noncomputable def squeeze (bf : ℝ → ℝ) (z : ℂ) : ℂ := Complex.exp (z.re + 2 * π * Complex.I * phi (bf z.re) z.im)

/-- `F = π` on the band `b(x) ≤ y ≤ 1 - b(x)`: everything that already avoids `e₀` stays where it is. -/
theorem squeeze_eq_cover {bf : ℝ → ℝ} (hb4 : ∀ x, bf x ≤ 1 / 4) {z : ℂ} (h1 : bf z.re ≤ z.im)
    (h2 : z.im ≤ 1 - bf z.re) : squeeze bf z = cover z := by
  simp only [squeeze, cover, phi_eq_self (hb4 z.re) h1 h2]

/-- `F` preserves the modulus, so heights (distances to the poles) are unchanged. -/
theorem norm_squeeze (bf : ℝ → ℝ) (z : ℂ) : ‖squeeze bf z‖ = Real.exp z.re := by
  rw [squeeze, Complex.norm_exp]; simp

theorem norm_cover (z : ℂ) : ‖cover z‖ = Real.exp z.re := by
  rw [cover, Complex.norm_exp]; simp

/-- `F` is injective (both coordinates are recovered: height from the modulus, `φ` from the argument). -/
theorem squeeze_injective {bf : ℝ → ℝ} (hb : ∀ x, 0 < bf x) (hb4 : ∀ x, bf x ≤ 1 / 4) :
    Function.Injective (squeeze bf) := by
  intro z w h
  have hre : z.re = w.re := by
    have := congrArg norm h
    rw [norm_squeeze, norm_squeeze] at this
    exact Real.exp_injective this
  unfold squeeze at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, intCast_re, intCast_im,
    re_ofNat, im_ofNat] at him
  have hp : phi (bf z.re) z.im = phi (bf w.re) w.im + n := by
    have hπ : (2 * π) ≠ 0 := by positivity
    have : 2 * π * phi (bf z.re) z.im = 2 * π * (phi (bf w.re) w.im + n) := by linarith
    exact mul_left_cancel₀ hπ this
  rw [hre] at hp
  have r1 := phi_mem_Ioo (hb w.re) (hb4 w.re) z.im
  have r2 := phi_mem_Ioo (hb w.re) (hb4 w.re) w.im
  have hn0 : n = 0 := by
    have : (n : ℝ) < 1 := by linarith [r1.2, r2.1]
    have : (-1 : ℝ) < n := by linarith [r1.1, r2.2]
    have h1 : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    have h2 : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  rw [hn0, Int.cast_zero, add_zero] at hp
  have him' : z.im = w.im := (phi_strictMono (hb w.re) (hb4 w.re)).injective hp
  exact Complex.ext hre him'

/-- `F` never takes a value on the closed ray `[0, ∞)`, so compressed curves avoid `e₀` away from the poles. -/
theorem squeeze_not_ray {bf : ℝ → ℝ} (hb : ∀ x, 0 < bf x) (hb4 : ∀ x, bf x ≤ 1 / 4) (z : ℂ) :
    ¬ (0 ≤ (squeeze bf z).re ∧ (squeeze bf z).im = 0) := by
  rintro ⟨hre, him⟩
  set t := phi (bf z.re) z.im with ht
  have ⟨t0, t1⟩ := phi_mem_Ioo (hb z.re) (hb4 z.re) z.im
  have hexp : squeeze bf z = Real.exp z.re * (Real.cos (2 * π * t) + Real.sin (2 * π * t) * Complex.I) := by
    rw [squeeze, ← ht]
    have : (z.re : ℂ) + 2 * π * Complex.I * t = z.re + ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp] at hre him
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, mul_zero, sub_zero,
    zero_mul, add_zero, mul_one, zero_add] at hre him
  have hE := Real.exp_pos z.re
  have hs : Real.sin (2 * π * t) = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · linarith
    · exact h
  -- sin (2πt) = 0 with 0 < t < 1 forces t = 1/2, where cos (2πt) = -1 < 0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
  have hk' : (k : ℝ) = 2 * t := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp at hk; linarith
  have hk1 : k = 1 := by
    have a : (0 : ℝ) < k := by linarith
    have c : (k : ℝ) < 2 := by linarith
    have a' : 0 < k := by exact_mod_cast a
    have c' : k < 2 := by exact_mod_cast c
    omega
  have hc : Real.cos (2 * π * t) = -1 := by
    have : 2 * π * t = π := by rw [← hk, hk1]; simp
    rw [this, Real.cos_pi]
  rw [hc] at hre
  nlinarith

/-- Lemma 4(3): a common point of two compressed lifts comes from a common point of the original curves.
Here `π` is any map with `π ∘ ĉ = c` and `π ∘ d̂ = d`, and `F` is injective. -/
theorem common_point_pullback {A B C S T : Type*} (π' : B → C) {F : B → A} (hF : Function.Injective F)
    (ch : S → B) (dh : T → B) {s : S} {t : T} (h : F (ch s) = F (dh t)) : π' (ch s) = π' (dh t) := by
  rw [hF h]

/-- Lemma 4(4): if two compressed lifts agree, the original curves agree. -/
theorem compressed_eq_imp {A B C S : Type*} (π' : B → C) {F : B → A} (hF : Function.Injective F)
    (ch dh : S → B) (h : F ∘ ch = F ∘ dh) : π' ∘ ch = π' ∘ dh := by
  have : ch = dh := funext fun s => hF (congrFun h s)
  rw [this]

end HappyEdge
