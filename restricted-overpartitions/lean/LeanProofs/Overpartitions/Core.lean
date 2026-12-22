/-
Restricted overpartitions: the p-adic module argument (conditional core).

Alanazi and Saikia, arXiv 2612.27900, conjecture that
  P_{13,2}(4·13^k·m − 1) ≡ 0 (mod 13^k)  and  P_{7,4}(4·7^k·m − 1) ≡ 0 (mod 7^(1+⌊k/2⌋)).

This file formalises the part of the proof (V. Jandhyala, "Two conjectures of Alanazi and Saikia on restricted
overpartitions modulo powers of 7 and 13", Sections 5-7; equation numbers are those of that paper)
that sits above the modular-forms theory:

* the module `L e j` of p-adically convergent combinations of the basis blocks `e r`, weighted by
  `p ^ (j + ⌊r/2⌋)` (Section 5), as the closure of a span in `ℤ_[p]⟦X⟧` with the coefficientwise
  (pi) topology;
* the induction over blocks from the modular equation for `U_p` (Section 6, equation (6.2));
* the passage from "U gains a factor p (resp. U² gains p)" to every power k, and the extraction
  of the coefficient `P(4 p^k m − 1)` (Section 7).

The modular-forms inputs are hypotheses of the final theorems, each named after the equation it
stands for:
* `hrec`  : equation (6.2), the modular equation of `y` under `U_p` (Atkin; see e.g. Paule and Radu,
            "The Andrews-Sellers family of partition congruences", Adv. Math. 230 (2012), Lemma 3.3 for p = 5);
* `hS`, `hcv`, `hc1` : Lemma 6.1, integrality and p-adic size of the coefficients of the
            elementary symmetric functions (from the valence formula and the
            eta transformation law);
* `hbase1`, `hbase` : equation (5.1) for the blocks r ≤ p, Proposition 5.1 (the finite computation and
            the trace bound of Section 4);
* `hA` / `hA2`, `hstart*` : the certificate's matrix facts (A ≡ 0 mod 13; A² ≡ 0 mod 7) and the
            starting memberships of `U g`;
* `hshift` : `e (r+1) = y · e r` for r ≥ 1 (the definition of the blocks);
* `P` is an arbitrary integer sequence: the identification with the overpartition counts, and for the
  7 case the second starting membership `hstart2` (U² g ∈ p² L), are inputs, not conclusions;
* `F = X · Σ P(n) Xⁿ` : the generating function identity (1.1) of the source paper, as the
            definition of the series whose coefficients are `P`.
No modular-forms fact is assumed beyond these hypotheses.
-/
import Mathlib

namespace Overpartitions

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Atkin's operator -/

/-- `U h (Σ cₙ qⁿ) = Σ c_{hn} qⁿ`. -/
noncomputable def U (h : ℕ) : PowerSeries ℤ_[p] →ₗ[ℤ_[p]] PowerSeries ℤ_[p] where
  toFun x := mk fun n => coeff (h * n) x
  map_add' x y := by ext n; simp
  map_smul' c x := by ext n; simp

@[simp] lemma coeff_U (h n : ℕ) (x : PowerSeries ℤ_[p]) :
    coeff n (U h x) = coeff (h * n) x := by
  simp only [U, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

lemma continuous_U (h : ℕ) : Continuous (U (p := p) h) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp only [coeff_U]
  exact (WithPiTopology.continuous_coeff _ _).tendsto x

lemma coeff_U_iterate (h k m : ℕ) (x : PowerSeries ℤ_[p]) :
    coeff m ((U h)^[k] x) = coeff (h ^ k * m) x := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_U, ih, show h ^ k * (h * m) = h ^ (k + 1) * m by ring]

/-! ### The module `L` -/

/-- The weight `w_r = ⌊r/2⌋` of block `r`. -/
def w (r : ℕ) : ℕ := r / 2

variable {d : ℕ}

/-- Generators of `p^j L`: the series `p^(j + w r) e_{r,i}` for `r ≥ 1`. -/
def gens (e : ℕ → Fin d → PowerSeries ℤ_[p]) (j : ℕ) : Set (PowerSeries ℤ_[p]) :=
  {x | ∃ r, 1 ≤ r ∧ ∃ i, x = ((p : ℤ_[p]) ^ (j + w r)) • e r i}

/-- `L e j` is `p^j L` in the notation of Section 5: the closed `ℤ_[p]`-span of the
generators (coefficientwise p-adic convergence). -/
noncomputable def L (e : ℕ → Fin d → PowerSeries ℤ_[p]) (j : ℕ) :
    Submodule ℤ_[p] (PowerSeries ℤ_[p]) :=
  (Submodule.span ℤ_[p] (gens e j)).topologicalClosure

variable (e : ℕ → Fin d → PowerSeries ℤ_[p])

lemma isClosed_L (j : ℕ) : IsClosed (L e j : Set (PowerSeries ℤ_[p])) :=
  Submodule.isClosed_topologicalClosure _

lemma gen_mem_L {j r : ℕ} (hr : 1 ≤ r) (i : Fin d) :
    ((p : ℤ_[p]) ^ (j + w r)) • e r i ∈ L e j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, hr, i, rfl⟩)

/-- A continuous linear map sending the generators into a closed submodule sends `L` there. -/
lemma map_L_le {j : ℕ} {T : Submodule ℤ_[p] (PowerSeries ℤ_[p])}
    (f : PowerSeries ℤ_[p] →ₗ[ℤ_[p]] PowerSeries ℤ_[p]) (hf : Continuous f)
    (hT : IsClosed (T : Set (PowerSeries ℤ_[p]))) (h : ∀ x ∈ gens e j, f x ∈ T) :
    ∀ x ∈ L e j, f x ∈ T := by
  intro x hx
  have hle : L e j ≤ T.comap f :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun y hy => h y hy)
      (hT.preimage hf)
  exact hle hx

lemma L_antitone {m n : ℕ} (hmn : m ≤ n) : L e n ≤ L e m := by
  intro x hx
  have := map_L_le e LinearMap.id continuous_id (isClosed_L e m) (j := n) ?_ x hx
  · simpa using this
  rintro y ⟨r, hr, i, rfl⟩
  have hsplit : (p : ℤ_[p]) ^ (n + w r) = (p : ℤ_[p]) ^ (n - m) * (p : ℤ_[p]) ^ (m + w r) := by
    rw [← pow_add]; congr 1; omega
  simp only [LinearMap.id_apply]
  rw [hsplit, mul_smul]
  exact Submodule.smul_mem _ _ (gen_mem_L e hr i)

lemma L_pow_smul (m j : ℕ) {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) :
    (p : ℤ_[p]) ^ m • x ∈ L e (j + m) := by
  refine map_L_le e ((p : ℤ_[p]) ^ m • LinearMap.id)
    ((continuous_const_smul ((p : ℤ_[p]) ^ m)).congr fun _ => rfl) (isClosed_L e _) ?_ x hx
  rintro y ⟨r, hr, i, rfl⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add]
  have : m + (j + w r) = (j + m) + w r := by omega
  rw [this]
  exact gen_mem_L e hr i

lemma L_smul_of_norm {c : ℤ_[p]} {m j : ℕ} (hc : ‖c‖ ≤ (p : ℝ) ^ (-(m : ℤ)))
    {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) : c • x ∈ L e (j + m) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at hc
  obtain ⟨u, rfl⟩ := hc
  rw [mul_smul]
  exact Submodule.smul_mem _ _ (L_pow_smul e m j hx)

/-- Every member of `L e j` has all coefficients divisible by `p^j`. -/
lemma norm_coeff_le_of_mem_L {j : ℕ} {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) (n : ℕ) :
    ‖coeff n x‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
  let T : Submodule ℤ_[p] (PowerSeries ℤ_[p]) :=
    { carrier := {z | ∀ n, ‖coeff n z‖ ≤ (p : ℝ) ^ (-(j : ℤ))}
      add_mem' := by
        intro a b ha hb n
        rw [map_add]
        exact (PadicInt.nonarchimedean _ _).trans (max_le (ha n) (hb n))
      zero_mem' := by
        intro n
        simp only [map_zero, norm_zero]
        positivity
      smul_mem' := by
        intro c a ha n
        rw [map_smul, smul_eq_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one c)).trans (ha n) }
  have hT : IsClosed (T : Set (PowerSeries ℤ_[p])) := by
    have : (T : Set (PowerSeries ℤ_[p])) =
        ⋂ n, {z | ‖coeff n z‖ ≤ (p : ℝ) ^ (-(j : ℤ))} := by
      ext z; simp [T]
    rw [this]
    exact isClosed_iInter fun n =>
      isClosed_le (continuous_norm.comp (WithPiTopology.continuous_coeff _ n)) continuous_const
  refine map_L_le e LinearMap.id continuous_id hT ?_ x hx n
  rintro y ⟨r, hr, i, rfl⟩ n
  simp only [LinearMap.id_apply, map_smul, smul_eq_mul, norm_mul, PadicInt.norm_p_pow]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  calc (p : ℝ) ^ (-((j + w r : ℕ) : ℤ)) * ‖coeff n (e r i)‖
      ≤ (p : ℝ) ^ (-((j + w r : ℕ) : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
        rw [mul_one]
        exact zpow_le_zpow_right₀ hp1 (by push_cast; omega)

/-! ### Multiplication by `y` -/

variable {y : PowerSeries ℤ_[p]}

lemma y_pow_mul (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i) (t r : ℕ) (hr : 1 ≤ r)
    (i : Fin d) : y ^ t * e r i = e (r + t) i := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_assoc, hshift r hr, ih (r + 1) (by omega)]
    congr 1
    omega

/-- `p^⌈t/2⌉ y^t` preserves `L` (Section 6: `w_{s+t} - w_s ≤ ⌈t/2⌉`). -/
lemma L_mul_y_pow (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i) (t j : ℕ)
    {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) :
    (p : ℤ_[p]) ^ ((t + 1) / 2) • (y ^ t * x) ∈ L e j := by
  refine map_L_le e ((p : ℤ_[p]) ^ ((t + 1) / 2) • LinearMap.mulLeft ℤ_[p] (y ^ t))
    (((continuous_const.mul continuous_id).const_smul ((p : ℤ_[p]) ^ ((t + 1) / 2))).congr
      fun _ => rfl) (isClosed_L e j) ?_ x hx
  rintro z ⟨r, hr, i, rfl⟩
  simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul_comm, y_pow_mul e hshift t r hr,
    smul_smul, ← pow_add]
  have hsplit : (t + 1) / 2 + (j + w r) = ((t + 1) / 2 + w r - w (r + t)) + (j + w (r + t)) := by
    unfold w; omega
  rw [hsplit, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (gen_mem_L e (by omega) i)

/-- A polynomial `Σ c_t y^t` in `y`, scaled by `p^D`, maps `L e j` into `L e (j + ext)` when every
coefficient is small enough: `⌈t/2⌉ + ext ≤ v_t + D` with `‖c_t‖ ≤ p^(-v_t)`. -/
lemma L_poly_mul (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i) (T : ℕ) (c : ℕ → ℤ_[p])
    (D ext j : ℕ)
    (hc : ∀ t < T, ∃ v : ℕ, ‖c t‖ ≤ (p : ℝ) ^ (-(v : ℤ)) ∧ (t + 1) / 2 + ext ≤ v + D)
    {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) :
    (p : ℤ_[p]) ^ D • ((∑ t ∈ range T, C (c t) * y ^ t) * x) ∈ L e (j + ext) := by
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨v, hv, hle⟩ := hc t (Finset.mem_range.mp ht)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at hv
  obtain ⟨u, hu⟩ := hv
  rw [← hu]
  have hz := L_mul_y_pow e hshift t j hx
  have key : (p : ℤ_[p]) ^ D • (C (u * (p : ℤ_[p]) ^ v) * y ^ t * x) =
      (u * (p : ℤ_[p]) ^ (v + D - (t + 1) / 2)) •
        ((p : ℤ_[p]) ^ ((t + 1) / 2) • (y ^ t * x)) := by
    rw [mul_assoc, ← smul_eq_C_mul, smul_smul, smul_smul]
    congr 1
    rw [mul_comm ((p : ℤ_[p]) ^ D), mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  rw [key, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  exact L_antitone e (by omega) (L_pow_smul e _ j hz)

/-! ### The induction over blocks (Section 6) -/

section Blocks

variable (Ssym : ℕ → PowerSeries ℤ_[p]) (c : ℕ → ℕ → ℤ_[p]) (A : Fin d → Fin d → ℤ_[p])
  (T a : ℕ)

/-- Equation (5.1) for every block `r ≥ 2`: `U(p^(w r) e_r) ∈ p L`. -/
theorem U_block_mem (h5 : 5 ≤ p) (ha : 1 ≤ a)
    (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i)
    (hrec : ∀ r, p < r → ∀ i, U p (e r i) =
      ∑ k ∈ range p, ((-1 : ℤ_[p]) ^ k) • (Ssym (k + 1) * U p (e (r - (k + 1)) i)))
    (hS : ∀ k, 1 ≤ k → k ≤ p → Ssym k = ∑ t ∈ range T, C (c k t) * y ^ t)
    (hcv : ∀ k t, 1 ≤ k → k ≤ p → 1 ≤ t → ‖c k t‖ ≤ (p : ℝ) ^ (-((a * (t - 1) : ℕ) : ℤ)))
    (hc1 : ∀ k, 1 ≤ k → k < p → ‖c k 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)))
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1)
    (hbase : ∀ r, 2 ≤ r → r ≤ p → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1) :
    ∀ r, 2 ≤ r → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1 := by
  have hone : ∀ (c : ℤ_[p]), ‖c‖ ≤ (p : ℝ) ^ (-((0 : ℕ) : ℤ)) := fun c => by
    simpa using PadicInt.norm_le_one c
  -- `U e_1 ∈ L`
  have hU1 : ∀ i, U p (e 1 i) ∈ L e 0 := by
    intro i
    have h1 : ∑ l, A i l • e 1 l ∈ L e 0 := by
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      simpa [w] using gen_mem_L e (j := 0) (le_refl 1) l
    have := Submodule.add_mem _ (L_antitone e (Nat.zero_le 1) (hbase1 i)) h1
    simpa using this
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr i
  by_cases hrp : r ≤ p
  · exact hbase r hr hrp i
  replace hrp : p < r := not_le.mp hrp
  rw [map_smul, hrec r hrp i, Finset.smul_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' : k < p := Finset.mem_range.mp hk
  set s := r - (k + 1) with hs
  have hs1 : 1 ≤ s := by omega
  have hws : w s ≤ w r := by unfold w; omega
  -- rewrite `p^(w r) • ((-1)^k • (S * U e_s))` as `(-1)^k • (p^(w r - w s) • (S * U(p^(w s) e_s)))`
  have hre : (p : ℤ_[p]) ^ (w r) • (((-1 : ℤ_[p]) ^ k) • (Ssym (k + 1) * U p (e s i))) =
      ((-1 : ℤ_[p]) ^ k) • ((p : ℤ_[p]) ^ (w r - w s) •
        ((∑ t ∈ range T, C (c (k + 1) t) * y ^ t) * U p ((p : ℤ_[p]) ^ (w s) • e s i))) := by
    rw [hS (k + 1) (by omega) (by omega), map_smul, mul_smul_comm, smul_smul, smul_smul,
      smul_smul, mul_comm ((p : ℤ_[p]) ^ (w r)), mul_assoc, ← pow_add, Nat.sub_add_cancel hws]
  rw [hre]
  refine Submodule.smul_mem _ _ ?_
  by_cases hs2 : 2 ≤ s
  · -- input block `s ≥ 2`: induction hypothesis, no extra factor needed
    have hin := ih s (by omega) hs2 i
    have := L_poly_mul e hshift T (c (k + 1)) (w r - w s) 0 1 ?_ hin
    · simpa using this
    intro t _
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · exact ⟨0, hone _, by omega⟩
      · by_cases hkp : k + 1 < p
        · exact ⟨1, hc1 (k + 1) (by omega) hkp, by omega⟩
        · refine ⟨0, hone _, ?_⟩
          have : 2 ≤ w r - w s := by unfold w; omega
          omega
    · refine ⟨a * (t - 1), hcv (k + 1) t (by omega) (by omega) (by omega), ?_⟩
      have : t - 1 ≤ a * (t - 1) := Nat.le_mul_of_pos_left _ ha
      omega
  · -- input block `s = 1`: forces `k + 1 = p`, and the gap `w r - w 1 ≥ 2` gives the factor p
    have hs1' : s = 1 := by omega
    have hkp : k + 1 = p := by omega
    have hgap : 2 ≤ w r - w s := by rw [hs1']; unfold w; omega
    have hin : U p ((p : ℤ_[p]) ^ (w s) • e s i) ∈ L e 0 := by
      rw [hs1']; simpa [w] using hU1 i
    have := L_poly_mul e hshift T (c (k + 1)) (w r - w s) 1 0 ?_ hin
    · simpa using this
    intro t _
    rcases Nat.lt_or_ge t 2 with ht | ht
    · exact ⟨0, hone _, by omega⟩
    · refine ⟨a * (t - 1), hcv (k + 1) t (by omega) (by omega) (by omega), ?_⟩
      have : t - 1 ≤ a * (t - 1) := Nat.le_mul_of_pos_left _ ha
      omega

end Blocks

/-! ### From one block to all of `L` (Section 7) -/

section Action

variable (A : Fin d → Fin d → ℤ_[p])

lemma U_e1_mem (i : Fin d) :
    U p (e 1 i) = (U p (e 1 i) - ∑ l, A i l • e 1 l) + ∑ l, A i l • e 1 l := by
  abel

lemma e1_mem (l : Fin d) : e 1 l ∈ L e 0 := by
  simpa [w] using gen_mem_L e (j := 0) (le_refl 1) l

/-- With `A ≡ 0 (mod p)`, `U` gains a factor `p` on all of `L`. -/
theorem U_L_succ
    (hblocks : ∀ r, 2 ≤ r → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1)
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1)
    (hA : ∀ i l, ‖A i l‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ))) (j : ℕ) :
    ∀ x ∈ L e j, U p x ∈ L e (j + 1) := by
  refine map_L_le e (U p) (continuous_U p) (isClosed_L e _) ?_
  rintro x ⟨r, hr, i, rfl⟩
  rw [pow_add, mul_smul, map_smul, add_comm j 1]
  refine L_pow_smul e j 1 ?_
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    simp only [w, Nat.reduceDiv, pow_zero, one_smul]
    rw [U_e1_mem e A i]
    refine Submodule.add_mem _ (hbase1 i) (Submodule.sum_mem _ fun l _ => ?_)
    simpa using L_smul_of_norm e (hA i l) (e1_mem e l)
  · exact hblocks r h i

/-- Without any hypothesis on `A`, `U` preserves every `L e j`. -/
theorem U_L_le
    (hblocks : ∀ r, 2 ≤ r → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1)
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1) (j : ℕ) :
    ∀ x ∈ L e j, U p x ∈ L e j := by
  refine map_L_le e (U p) (continuous_U p) (isClosed_L e _) ?_
  rintro x ⟨r, hr, i, rfl⟩
  rw [pow_add, mul_smul, map_smul]
  have h0 : U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 0 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      simp only [w, Nat.reduceDiv, pow_zero, one_smul]
      rw [U_e1_mem e A i]
      exact Submodule.add_mem _ (L_antitone e (Nat.zero_le 1) (hbase1 i))
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (e1_mem e l))
    · exact L_antitone e (Nat.zero_le 1) (hblocks r h i)
  simpa using L_pow_smul e j 0 h0

/-- With `A² ≡ 0 (mod p)`, `U²` gains a factor `p` on all of `L`. -/
theorem U2_L_succ
    (hblocks : ∀ r, 2 ≤ r → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1)
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1)
    (hA2 : ∀ i m, ‖∑ l, A i l * A l m‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ))) (j : ℕ) :
    ∀ x ∈ L e j, U p (U p x) ∈ L e (j + 1) := by
  have hcont : Continuous ((U p).comp (U (p := p) p)) := (continuous_U p).comp (continuous_U p)
  refine map_L_le e ((U p).comp (U p)) hcont (isClosed_L e _) ?_
  rintro x ⟨r, hr, i, rfl⟩
  simp only [LinearMap.comp_apply]
  rw [pow_add, mul_smul, map_smul, map_smul, add_comm j 1]
  refine L_pow_smul e j 1 ?_
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    simp only [w, Nat.reduceDiv, pow_zero, one_smul]
    set ℓ : Fin d → PowerSeries ℤ_[p] := fun l => U p (e 1 l) - ∑ m, A l m • e 1 m with hℓ
    have hUe : ∀ l, U p (e 1 l) = ℓ l + ∑ m, A l m • e 1 m := fun l => by simp [hℓ]
    have hℓL : ∀ l, ℓ l ∈ L e 1 := hbase1
    have hUℓ : U p (ℓ i) ∈ L e 1 := U_L_le e A hblocks hbase1 1 _ (hℓL i)
    rw [hUe i, map_add, map_sum]
    refine Submodule.add_mem _ hUℓ ?_
    simp only [map_smul, hUe, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hℓL l)) ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    exact Submodule.sum_mem _ fun m _ => by simpa using L_smul_of_norm e (hA2 i m) (e1_mem e m)
  · exact U_L_le e A hblocks hbase1 1 _ (hblocks r h i)

end Action

/-! ### Coefficient extraction and the two congruences -/

/-- The coefficient of `q^m` in `U_p^k U_4 F`, for `F = X · Σ P(n) Xⁿ`, is `P(4 p^k m − 1)`. -/
lemma coeff_iterate_U4 (P : ℕ → ℤ) (k m : ℕ) (hm : 1 ≤ m) :
    coeff m ((U (p := p) p)^[k] (U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p])))) =
      (P (4 * p ^ k * m - 1) : ℤ_[p]) := by
  have hpos : 1 ≤ 4 * p ^ k * m :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hp.out.pos k)) hm
  rw [coeff_U_iterate, coeff_U, show 4 * (p ^ k * m) = (4 * p ^ k * m - 1) + 1 by
    rw [Nat.sub_add_cancel hpos]; ring, coeff_succ_X_mul, coeff_mk]

lemma dvd_of_mem_L {j : ℕ} {x : PowerSeries ℤ_[p]} (hx : x ∈ L e j) {m : ℕ} {z : ℤ}
    (hz : coeff m x = (z : ℤ_[p])) : (p : ℤ) ^ j ∣ z := by
  have := norm_coeff_le_of_mem_L e hx m
  rw [hz] at this
  exact PadicInt.norm_int_le_pow_iff_dvd.mp this

section Main

variable (Ssym : ℕ → PowerSeries ℤ_[p]) (c : ℕ → ℕ → ℤ_[p]) (A : Fin d → Fin d → ℤ_[p])
  (T a : ℕ) (P : ℕ → ℤ)

/-- **Gain of one factor per step** (the 13 case). Under the modular inputs (5.1), Lemma 6.1, (6.2) and
`A ≡ 0 (mod p)`, if `U_p U_4 F ∈ p L` then `p^k ∣ P(4 p^k m − 1)` for all `k, m ≥ 1`. -/
theorem congruence_gain_one (h5 : 5 ≤ p) (ha : 1 ≤ a)
    (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i)
    (hrec : ∀ r, p < r → ∀ i, U p (e r i) =
      ∑ k ∈ range p, ((-1 : ℤ_[p]) ^ k) • (Ssym (k + 1) * U p (e (r - (k + 1)) i)))
    (hS : ∀ k, 1 ≤ k → k ≤ p → Ssym k = ∑ t ∈ range T, C (c k t) * y ^ t)
    (hcv : ∀ k t, 1 ≤ k → k ≤ p → 1 ≤ t → ‖c k t‖ ≤ (p : ℝ) ^ (-((a * (t - 1) : ℕ) : ℤ)))
    (hc1 : ∀ k, 1 ≤ k → k < p → ‖c k 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)))
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1)
    (hbase : ∀ r, 2 ≤ r → r ≤ p → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1)
    (hA : ∀ i l, ‖A i l‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)))
    (hstart : U p (U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p]))) ∈ L e 1) :
    ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → (p : ℤ) ^ k ∣ P (4 * p ^ k * m - 1) := by
  have hblocks := U_block_mem e Ssym c A T a h5 ha hshift hrec hS hcv hc1 hbase1 hbase
  set g := U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p]))
  have hiter : ∀ k, (U (p := p) p)^[k + 1] g ∈ L e (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact U_L_succ e A hblocks hbase1 hA _ _ ih
  intro k hk m hm
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact dvd_of_mem_L e (hiter k) (coeff_iterate_U4 P (k + 1) m hm)

/-- **Gain of one factor per two steps** (the 7 case). Under the modular inputs (5.1), Lemma 6.1, (6.2) and
`A² ≡ 0 (mod p)`, if `U_p g ∈ p L` and `U_p² g ∈ p² L` for `g = U_4 F`, then
`p^(1 + ⌊k/2⌋) ∣ P(4 p^k m − 1)` for all `k, m ≥ 1`. -/
theorem congruence_gain_half (h5 : 5 ≤ p) (ha : 1 ≤ a)
    (hshift : ∀ r, 1 ≤ r → ∀ i, y * e r i = e (r + 1) i)
    (hrec : ∀ r, p < r → ∀ i, U p (e r i) =
      ∑ k ∈ range p, ((-1 : ℤ_[p]) ^ k) • (Ssym (k + 1) * U p (e (r - (k + 1)) i)))
    (hS : ∀ k, 1 ≤ k → k ≤ p → Ssym k = ∑ t ∈ range T, C (c k t) * y ^ t)
    (hcv : ∀ k t, 1 ≤ k → k ≤ p → 1 ≤ t → ‖c k t‖ ≤ (p : ℝ) ^ (-((a * (t - 1) : ℕ) : ℤ)))
    (hc1 : ∀ k, 1 ≤ k → k < p → ‖c k 1‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)))
    (hbase1 : ∀ i, U p (e 1 i) - ∑ l, A i l • e 1 l ∈ L e 1)
    (hbase : ∀ r, 2 ≤ r → r ≤ p → ∀ i, U p ((p : ℤ_[p]) ^ (w r) • e r i) ∈ L e 1)
    (hA2 : ∀ i m, ‖∑ l, A i l * A l m‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)))
    (hstart1 : U p (U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p]))) ∈ L e 1)
    (hstart2 : U p (U p (U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p])))) ∈ L e 2) :
    ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → (p : ℤ) ^ (1 + k / 2) ∣ P (4 * p ^ k * m - 1) := by
  have hblocks := U_block_mem e Ssym c A T a h5 ha hshift hrec hS hcv hc1 hbase1 hbase
  set g := U 4 (X * PowerSeries.mk fun n => (P n : ℤ_[p]))
  have hiter : ∀ k, 1 ≤ k → (U (p := p) p)^[k] g ∈ L e (1 + k / 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · simpa using hstart1
      · simpa using hstart2
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have := U2_L_succ e A hblocks hbase1 hA2 _ _ (ih k (by omega) (by omega))
      rw [show k + 2 = 2 + k by ring, Function.iterate_add_apply]
      have hk2 : 1 + (2 + k) / 2 = 1 + k / 2 + 1 := by omega
      rw [hk2]
      simpa using this
  intro k hk m hm
  exact dvd_of_mem_L e (hiter k hk) (coeff_iterate_U4 P k m hm)

end Main

end Overpartitions
