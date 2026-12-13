import LeanProofs.HLUnimodal.Core
import LeanProofs.HLUnimodal.Factor

/-!
**Theorem 7.2.** Let `W ≠ 0` be a real polynomial with nonnegative coefficients whose complex roots
all have modulus `1`. Then `W(1+t)` has positive coefficients in degrees `0, …, deg W` and is
log-concave.
This file proves the inequalities (`LCIneq`); `Report.lean` adds nonnegativity and states the result
in the paper's form.
-/

open Polynomial Finset

namespace HLUnimodal

lemma logConcave_C_mul (K : ℝ) (f : ℝ[X]) (hf : LCIneq f) : LCIneq (C K * f) := by
  intro r
  simp only [coeff_C_mul]
  have := mul_le_mul_of_nonneg_left (hf r) (sq_nonneg K)
  nlinarith [this]

lemma comp_one_add_X_coeff (p : ℝ[X]) (k : ℕ) :
    (p.comp (1 + X)).coeff k = ∑ i ∈ range (p.natDegree + 1), p.coeff i * (i.choose k : ℝ) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, finsetSum_coeff]
  apply sum_congr rfl; intro i _
  rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, add_comm, coeff_X_add_one_pow]

lemma eval_one_pos (W : ℝ[X]) (hW : W ≠ 0) (hpos : ∀ i, 0 ≤ W.coeff i) : 0 < W.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  have hl : 0 < W.leadingCoeff := lt_of_le_of_ne (hpos _) (leadingCoeff_ne_zero.mpr hW).symm
  have := single_le_sum (fun i _ ↦ hpos i) (mem_range.mpr (Nat.lt_succ_self W.natDegree))
  exact lt_of_lt_of_le hl this

/-- `u = 1/(2-2x) - 1/4`: `(1+t)^2 - 2x(1+t) + 1 = (2-2x) ((1+t/2)^2 + u t^2)`. -/
noncomputable def uOf (x : ℝ) : ℝ := 1 / (2 - 2 * x) - 1 / 4

lemma uOf_nonneg (x : ℝ) (hx : -1 < x ∧ x < 1) : 0 ≤ uOf x := by
  unfold uOf
  have h : 0 < 2 - 2 * x := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by norm_num) h]; linarith

lemma circQuad_comp (x : ℝ) (hx : x < 1) :
    (circQuad x).comp (1 + X) = C (2 - 2 * x) * (hh ^ 2 + C (uOf x) * X ^ 2) := by
  have h : (2 : ℝ) - 2 * x ≠ 0 := by linarith
  have key : (2 - 2 * x) * (1 / 4 + uOf x) = 1 := by unfold uOf; field_simp; ring
  have f3 : (2 - 2 * C x) * (C (1 / 4 : ℝ) + C (uOf x)) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, ← C_sub, ← C_add, ← C_mul, key, C_1]
  have f1 : C (1 / 2 : ℝ) * 2 = 1 := by rw [← map_ofNat C 2, ← C_mul]; norm_num
  have f2 : C (1 / 2 : ℝ) ^ 2 = C (1 / 4) := by rw [← C_pow]; norm_num
  simp only [circQuad, hh, add_comp, sub_comp, pow_comp, X_comp, mul_comp, C_comp, one_comp]
  simp only [map_sub, map_mul, map_ofNat]
  linear_combination (-(2 - 2 * C x) * X) * f1 + (-(2 - 2 * C x) * X ^ 2) * f2 + (-(X ^ 2)) * f3

lemma Phi_coeff_zero (n ε : ℕ) (e : ℕ → ℝ) : (Phi n ε e).coeff 0 = e 0 := by
  rw [Phi_coeff, sum_range_succ']
  simp [w]

lemma multiset_toList_map_prod (g : ℝ → ℝ[X]) (M : Multiset ℝ) :
    (M.toList.map g).prod = (M.map g).prod := by
  conv_rhs => rw [← Multiset.coe_toList M]
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- `W(1+t) = W(1) · Φ` for a list `L` of nonnegative `u`'s, and `deg W = 2 |L| + ε`. -/
theorem W_rep (W : ℝ[X]) (h1 : W.eval 1 ≠ 0) (hroots : ∀ z : ℂ, aeval z W = 0 → ‖z‖ = 1) :
    ∃ (n ε : ℕ) (L : List ℝ), ε ≤ 1 ∧ L.length = n ∧ (∀ a ∈ L, 0 ≤ a) ∧
      W.natDegree = 2 * n + ε ∧ W.comp (1 + X) = C (W.eval 1) * Phi n ε (E L) := by
  obtain ⟨c, a, xs, hxs, hfac⟩ := circle_factor W.natDegree W rfl h1 hroots
  set g : ℝ → ℝ[X] := fun t ↦ hh ^ 2 + C t * X ^ 2 with hg
  set L := (xs.map uOf).toList ++ List.replicate (a / 2) 0 with hL
  have hc : c ≠ 0 := by
    rintro rfl; apply h1; rw [hfac]; simp
  have hlen : L.length = Multiset.card xs + a / 2 := by simp [hL]
  refine ⟨L.length, a % 2, L, Nat.le_of_lt_succ (Nat.mod_lt _ two_pos), rfl, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · rw [Multiset.mem_toList, Multiset.mem_map] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact uOf_nonneg x (hxs x hx)
    · rw [List.eq_of_mem_replicate h]
  · have hp0 : (xs.map circQuad).prod ≠ 0 :=
      (Multiset.prod_ne_zero (by
        intro h0; obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h0
        exact (circQuad_monic x).ne_zero hx))
    have hq0 : C c * (X + 1 : ℝ[X]) ^ a ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (X_add_C_ne_zero 1))
    have h1d : (X + 1 : ℝ[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
    have hdeg : W.natDegree = a + 2 * Multiset.card xs := by
      conv_lhs => rw [hfac]
      rw [natDegree_mul hq0 hp0, natDegree_C_mul hc, natDegree_pow, h1d,
        natDegree_multiset_prod_of_monic _ (by
          intro f hf; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf; exact circQuad_monic x)]
      simp [Multiset.map_map, circQuad_natDegree, mul_comm]
    rw [hdeg, hlen]; have := Nat.div_add_mod a 2; omega
  · -- the product formula, up to the constant K
    set K := c * 2 ^ a * (xs.map fun x ↦ 2 - 2 * x).prod with hK
    have hPhi : Phi L.length (a % 2) (E L)
        = hh ^ (a % 2) * ((xs.map (g ∘ uOf)).prod * (hh ^ 2) ^ (a / 2)) := by
      rw [Phi_E _ _ L rfl, hL, List.map_append, List.prod_append, multiset_toList_map_prod,
        Multiset.map_map, List.map_replicate, List.prod_replicate]
      simp [hg]
    have hcomp : W.comp (1 + X) = C K * Phi L.length (a % 2) (E L) := by
      rw [hPhi, hfac, mul_comp, mul_comp, C_comp, pow_comp, multiset_prod_comp, Multiset.map_map]
      have hX : (X + 1 : ℝ[X]).comp (1 + X) = C 2 * hh := by
        simp only [add_comp, X_comp, one_comp, hh, mul_add, mul_one, ← mul_assoc, ← C_mul]
        norm_num; rw [show (C (2 : ℝ) : ℝ[X]) = 2 from map_ofNat C 2]; ring
      have hmap : xs.map ((fun p ↦ p.comp (1 + X)) ∘ circQuad)
          = xs.map (fun x ↦ C (2 - 2 * x) * (g ∘ uOf) x) :=
        Multiset.map_congr rfl (fun x hx ↦ circQuad_comp x (hxs x hx).2)
      rw [hX, hmap, Multiset.prod_map_mul, mul_pow, ← C_pow]
      have hCprod : (xs.map fun x ↦ C (2 - 2 * x)).prod = C (xs.map fun x ↦ 2 - 2 * x).prod := by
        rw [map_multiset_prod C, Multiset.map_map]; rfl
      rw [hCprod, hK, C_mul, C_mul]
      have hpow : hh ^ a = hh ^ (a % 2) * (hh ^ 2) ^ (a / 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; have := Nat.div_add_mod a 2; omega
      rw [hpow]; ring
    have hKv : K = W.eval 1 := by
      have := congrArg (fun p ↦ p.coeff 0) hcomp
      simp only [coeff_C_mul, Phi_coeff_zero, E_zero, mul_one] at this
      rw [← this, coeff_zero_eq_eval_zero, eval_comp]; simp
    rw [hcomp, hKv]

lemma Phi_coeff_one (n ε : ℕ) (L : List ℝ) :
    (Phi n ε (E L)).coeff 1 = ((2 * n + ε : ℕ) : ℝ) / 2 := by
  rw [Phi_coeff, sum_range_succ']
  have : ∀ j ∈ range n, E L (j + 1) * w (2 * (n - (j + 1)) + ε) (j + 1) 1 = 0 := by
    intro j _; simp only [w]; rw [ite_eq_right (by omega)]; simp
  rw [sum_eq_zero this, E_zero]
  simp [w]; ring

lemma Phi_coeff_two (n ε : ℕ) (L : List ℝ) (hn : 1 ≤ n) :
    (Phi n ε (E L)).coeff 2 = ((2 * n + ε).choose 2 : ℝ) / 4 + E L 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Phi_coeff, sum_range_succ', sum_range_succ']
  have : ∀ j ∈ range m, E L (j + 1 + 1) * w (2 * (m + 1 - (j + 1 + 1)) + ε) (j + 1 + 1) 2 = 0 := by
    intro j _; simp [w]
  rw [sum_eq_zero this, E_zero]
  simp [w]; ring

/-- The bound `8 E_1 ≤ D (D-1)` (equation (E1) of the paper), from the nonnegative coefficients of
`W`. -/
theorem E1_bound (W : ℝ[X]) (hpos : ∀ i, 0 ≤ W.coeff i) (hK : 0 < W.eval 1) (n ε : ℕ) (L : List ℝ)
    (hn : 1 ≤ n) (hdeg : W.natDegree = 2 * n + ε)
        (hcomp : W.comp (1 + X) = C (W.eval 1) * Phi n ε (E L)) :
    8 * E L 1 ≤ ((2 * n + ε : ℕ) : ℝ) * (((2 * n + ε : ℕ) : ℝ) - 1) := by
  set D := 2 * n + ε with hD
  set K := W.eval 1
  have c1 : K * ((D : ℝ) / 2) = ∑ i ∈ range (D + 1), W.coeff i * (i : ℝ) := by
    have := comp_one_add_X_coeff W 1
    rw [hcomp, coeff_C_mul, Phi_coeff_one, hdeg] at this
    rw [this]; apply sum_congr rfl; intro i _; simp
  have c2 : K * (((D.choose 2 : ℕ) : ℝ) / 4 + E L 1) = ∑ i ∈ range (D + 1), W.coeff i *
      (i.choose 2 : ℝ) := by
    have := comp_one_add_X_coeff W 2
    rw [hcomp, coeff_C_mul, Phi_coeff_two n ε L hn, hdeg] at this
    exact this
  have hb : ∑ i ∈ range (D + 1), W.coeff i * (i.choose 2 : ℝ)
      ≤ ((D : ℝ) - 1) / 2 * ∑ i ∈ range (D + 1), W.coeff i * (i : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum; intro i hi
    have hiD : (i : ℝ) ≤ D := by exact_mod_cast (by simp at hi; omega : i ≤ D)
    rw [Nat.cast_choose_two]
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : (i : ℝ) * (i - 1) / 2 ≤ ((D : ℝ) - 1) / 2 * i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (hpos i)]
  rw [Nat.cast_choose_two] at c2
  have h8 : K * (E L 1 * 8) ≤ K * ((D : ℝ) * (D - 1)) := by nlinarith
  have := le_of_mul_le_mul_left h8 hK
  linarith

/-- **Theorem 7.2.** -/
theorem circle_lcIneq (W : ℝ[X]) (hW : W ≠ 0) (hpos : ∀ i, 0 ≤ W.coeff i)
    (hroots : ∀ z : ℂ, aeval z W = 0 → ‖z‖ = 1) :
    (∀ s ≤ W.natDegree, 0 < (W.comp (1 + X)).coeff s) ∧ LCIneq (W.comp (1 + X)) := by
  have hK := eval_one_pos W hW hpos
  obtain ⟨n, ε, L, hε, hlen, hu, hdeg, hcomp⟩ := W_rep W hK.ne' hroots
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [hcomp, coeff_C_mul]
    apply mul_pos hK
    rw [Phi_coeff]
    have hterm : ∀ j ∈ range (n + 1), 0 ≤ E L j * w (2 * (n - j) + ε) j s := by
      intro j _
      apply mul_nonneg (E_nonneg L hu j)
      simp only [w]; split_ifs <;> positivity
    have := single_le_sum hterm (mem_range.mpr (Nat.succ_pos n))
    have h0 : 0 < E L 0 * w (2 * (n - 0) + ε) 0 s := by
      rw [E_zero, one_mul]
      simp only [w, Nat.mul_zero, zero_le, ite_true, Nat.sub_zero]
      have : 0 < (2 * n + ε).choose s := Nat.choose_pos (by omega)
      positivity
    linarith
  · rw [hcomp]
    apply logConcave_C_mul
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      intro r
      rw [Phi_coeff_eq_zero 0 ε _ (r + 2) (by omega), mul_zero]; exact sq_nonneg _
    · exact core n ε hn hε L hlen hu (E1_bound W hpos hK n ε L hn hdeg hcomp)

end HLUnimodal
