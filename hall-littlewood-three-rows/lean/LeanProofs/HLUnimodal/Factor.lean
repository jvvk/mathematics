import Mathlib

/-!
Theorem 7.2, first step: a real polynomial with `W(1) ≠ 0` whose complex roots all have modulus `1`
is `c (X+1)^a ∏ (X^2 - 2x X + 1)` with `-1 < x < 1`.
-/

open Polynomial ComplexConjugate

namespace HLUnimodal

/-- The real quadratic with roots `e^{±iθ}`, `x = cos θ`. -/
noncomputable def circQuad (x : ℝ) : ℝ[X] := X ^ 2 - C (2 * x) * X + 1

lemma circQuad_monic (x : ℝ) : (circQuad x).Monic := by
  unfold circQuad; monicity!

lemma circQuad_natDegree (x : ℝ) : (circQuad x).natDegree = 2 := by
  unfold circQuad; compute_degree!

lemma aeval_conj_eq_zero {W : ℝ[X]} {z : ℂ} (h : aeval z W = 0) : aeval (conj z) W = 0 := by
  have := aeval_algHom_apply (Complex.conjAe.toAlgHom) z W
  change aeval (conj z) W = conj (aeval z W) at this
  rw [this, h, map_zero]

lemma roots_sub {W V F : ℝ[X]} (hW : W = F * V) (hroots : ∀ z : ℂ, aeval z W = 0 → ‖z‖ = 1) :
    ∀ z : ℂ, aeval z V = 0 → ‖z‖ = 1 := by
  intro z hz; apply hroots; rw [hW, map_mul, hz, mul_zero]

theorem circle_factor : ∀ (n : ℕ) (W : ℝ[X]), W.natDegree = n → W.eval 1 ≠ 0 →
    (∀ z : ℂ, aeval z W = 0 → ‖z‖ = 1) →
    ∃ (c : ℝ) (a : ℕ) (xs : Multiset ℝ), (∀ x ∈ xs, -1 < x ∧ x < 1) ∧
      W = C c * (X + 1) ^ a * (xs.map circQuad).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn h1 hroots
  have hW0 : W ≠ 0 := by rintro rfl; simp at h1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨W.coeff 0, 0, 0, by simp, ?_⟩
    rw [eq_C_of_natDegree_eq_zero (hn.trans h0)]; simp
  -- a complex root
  have hdeg : 0 < (W.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map]; exact natDegree_pos_iff_degree_pos.mp (hn ▸ hpos)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hza : aeval z W = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hz1 : ‖z‖ = 1 := hroots z hza
  by_cases him : z.im = 0
  · -- z = -1
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hre : W.eval z.re = 0 := by
      have := hza
      rw [hzre, show ((z.re : ℂ)) = algebraMap ℝ ℂ z.re from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval] at this
      simpa using this
    have habs : |z.re| = 1 := by
      rw [hzre, Complex.norm_real, Real.norm_eq_abs] at hz1; exact hz1
    have hm1 : z.re = -1 := by
      rcases abs_eq (zero_le_one) |>.mp habs with h | h
      · exact absurd (h ▸ hre) h1
      · exact h
    have hroot : IsRoot W (-1) := by rw [← hm1]; exact hre
    set V := W /ₘ (X - C (-1)) with hV
    have hWV : W = (X + 1) * V := by
      have := (mul_divByMonic_eq_iff_isRoot).mpr hroot
      rw [← hV] at this
      rw [← this]; simp
    have hVn : V.natDegree = n - 1 := by
      rw [hV, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hn]
    have hV1 : V.eval 1 ≠ 0 := by
      intro h; apply h1; rw [hWV, eval_mul, h, mul_zero]
    obtain ⟨c, a, xs, hxs, hfac⟩ := ih (n - 1) (by omega) V hVn hV1 (roots_sub hWV hroots)
    refine ⟨c, a + 1, xs, hxs, ?_⟩
    rw [hWV, hfac]; ring
  · -- a conjugate pair
    set x := z.re with hx
    have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z; rw [hz1, Complex.normSq_apply] at this; nlinarith
    have hxb : -1 < x ∧ x < 1 := by
      have : 0 < z.im ^ 2 := by positivity
      constructor <;> nlinarith
    have hQmap : (circQuad x).map (algebraMap ℝ ℂ) = (X - C z) * (X - C (conj z)) := by
      have hs : z + conj z = 2 * (x : ℂ) := by rw [Complex.add_conj, hx]; push_cast; ring
      have hp : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
      simp only [circQuad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_mul, map_C, Polynomial.map_one]
      have : (X - C z) * (X - C (conj z)) = X ^ 2 - C (z + conj z) * X + C (z * conj z) := by
        simp only [map_add, map_mul]; ring
      rw [this, hs, hp]; simp
    have hdvd : circQuad x ∣ W := by
      rw [← map_dvd_map' (algebraMap ℝ ℂ), hQmap]
      have hr1 : IsRoot (W.map (algebraMap ℝ ℂ)) z := hz
      set R := W.map (algebraMap ℝ ℂ) /ₘ (X - C z) with hR
      have hWR : (X - C z) * R = W.map (algebraMap ℝ ℂ) := mul_divByMonic_eq_iff_isRoot.mpr hr1
      have hcz : IsRoot (W.map (algebraMap ℝ ℂ)) (conj z) := by
        have := aeval_conj_eq_zero hza
        rwa [aeval_def, eval₂_eq_eval_map] at this
      have hne : conj z - z ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        exact him (by linarith)
      have hRc : IsRoot R (conj z) := by
        have := hcz
        rw [← hWR, IsRoot, eval_mul] at this
        simp only [eval_sub, eval_X, eval_C] at this
        exact (mul_eq_zero.mp this).resolve_left hne
      have := mul_divByMonic_eq_iff_isRoot.mpr hRc
      rw [← hWR, ← this, ← mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨V, hWV⟩ := hdvd
    have hV0 : V ≠ 0 := by rintro rfl; exact hW0 (by simpa using hWV)
    have hVn : V.natDegree = n - 2 := by
      have := natDegree_mul (circQuad_monic x).ne_zero hV0
      rw [← hWV, circQuad_natDegree, hn] at this; omega
    have hV1 : V.eval 1 ≠ 0 := by
      intro h; apply h1; rw [hWV, eval_mul, h, mul_zero]
    obtain ⟨c, a, xs, hxs, hfac⟩ := ih (n - 2) (by omega) V hVn hV1 (roots_sub hWV hroots)
    refine ⟨c, a, x ::ₘ xs, ?_, ?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hxb
      · exact hxs y hy
    · rw [hWV, hfac, Multiset.map_cons, Multiset.prod_cons]; ring

end HLUnimodal
