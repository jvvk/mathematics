import LeanProofs.HLUnimodal.CoeffMoments
import LeanProofs.HLUnimodal.Moments

/-!
Theorem 7.2, the core: for `u_i ≥ 0` (`n ≥ 1` of them), `ε ≤ 1`, `D = 2n + ε` and
`8 E_1 ≤ D (D-1)`, the polynomial `F = Σ_j E_j t^{2j} (1+t/2)^{D-2j}` is log-concave.
-/

open Polynomial Finset

namespace HLUnimodal

lemma ULC.succ_le {f : ℕ → ℝ} (h : ULC f) (k : ℕ) : f (k + 1) ≤ f 1 * f k := by
  rcases (h.nonneg (k + 1)).eq_or_lt with h1 | h1
  · rw [← h1]; exact mul_nonneg (h.nonneg 1) (h.nonneg k)
  have hpos : ∀ j ≤ k + 1, 0 < f j := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact h1
    | of_succ i _ ih => exact h.init i ih
  have := lc_ratio_anti h.lc hpos 0 k (Nat.zero_le k) le_rfl
  rw [h.zero, mul_one, zero_add] at this
  exact this

lemma ULC.anti {f : ℕ → ℝ} (h : ULC f) (i j : ℕ) (hij : i ≤ j) :
    f j * f 1 ^ i ≤ f i * f 1 ^ j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 := h.succ_le j
    have c0 : 0 ≤ f 1 ^ i := pow_nonneg (h.nonneg 1) _
    calc f (j + 1) * f 1 ^ i ≤ f 1 * f j * f 1 ^ i := mul_le_mul_of_nonneg_right h1 c0
      _ = f 1 * (f j * f 1 ^ i) := by ring
      _ ≤ f 1 * (f i * f 1 ^ j) := mul_le_mul_of_nonneg_left ih (h.nonneg 1)
      _ = f i * f 1 ^ (j + 1) := by ring

lemma sum_range_restrict {g : ℕ → ℝ} {K n : ℕ} (hK : K ≤ n) (hz : ∀ j, K < j → j ≤ n → g j = 0) :
    ∑ j ∈ range (n + 1), g j = ∑ j ∈ range (K + 1), g j := by
  symm
  apply sum_subset
  · intro j hj; simp at hj ⊢; omega
  · intro j hj hj'; simp at hj hj'; exact hz j (by omega) (by omega)

lemma sum_antidiagonal_range (f : ℕ → ℕ → ℝ[X]) (n : ℕ) :
    ∑ p ∈ antidiagonal n, f p.1 p.2 = ∑ j ∈ range (n + 1), f (n - j) j := by
  rw [← Nat.sum_antidiagonal_swap]
  exact Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦ f p.2 p.1) n

/-- `Phi` of a list: `(1+t/2)^ε ∏ ((1+t/2)^2 + u_i t^2)`. -/
lemma Phi_E (n ε : ℕ) (u : List ℝ) (hlen : u.length = n) :
    Phi n ε (E u) = hh ^ ε * (u.map fun a ↦ hh ^ 2 + C a * X ^ 2).prod := by
  rw [prod_add_smul, hlen,
      sum_antidiagonal_range (fun i j ↦ C (E u j) * (X ^ 2) ^ j * (hh ^ 2) ^ i),
    mul_sum, Phi]
  apply sum_congr rfl; intro j hj
  rw [← pow_mul, ← pow_mul, pow_add]; ring

/-- The comparison polynomial: `Phi` with `E_j = C(n,j) v^j` is `(1+t/2)^ε (1 + t + (1/4+v) t^2)^n`.
-/
lemma Phi_replicate (n ε : ℕ) (v : ℝ) :
    Phi n ε (fun j ↦ (n.choose j : ℝ) * v ^ j) = hh ^ ε * tri (1 / 4 + v) ^ n := by
  have hE : (fun j ↦ (n.choose j : ℝ) * v ^ j) =
      E (List.replicate n v) := funext fun j ↦ (E_replicate v n j).symm
  rw [hE, Phi_E n ε (List.replicate n v) (by simp), List.map_replicate, List.prod_replicate]
  congr 2
  simp only [hh, tri, map_add]
  rw [show C (1 / 4 : ℝ) = C (1 / 2) * C (1 / 2) by rw [← C_mul]; norm_num]
  have h2 : C (1 / 2 : ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  linear_combination X * h2

lemma moment1 (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    ∑ j ∈ range (n + 1), p j * (s - 2 * j)
      = s * ∑ j ∈ range (n + 1), p j - 2 * ∑ j ∈ range (n + 1), p j * j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring

lemma moment2 (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    ∑ j ∈ range (n + 1), p j * ((s - 2 * j) * (s - 2 * j - 1))
      = s * (s - 1) * ∑ j ∈ range (n + 1), p j - 2 * (2 * s - 1) * ∑ j ∈ range (n + 1), p j * j
        + 4 * ∑ j ∈ range (n + 1), p j * (j : ℝ) ^ 2 := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro j _; ring

/-- The transfer: equal means and a smaller second moment pass the moment inequality from `H` to
`F`. -/
lemma transfer (a s P Q μ μH σ σH : ℝ) (ha : 0 < a) (hP : 0 < P) (hQ : 0 < Q)
    (hmean : μH * P = μ * Q) (hsec : σ * Q ≤ σH * P)
    (hH : a * Q * (s * (s - 1) * Q - 2 * (2 * s - 1) * μH + 4 * σH) ≤ (a + 1) *
        (s * Q - 2 * μH) ^ 2) :
    a * P * (s * (s - 1) * P - 2 * (2 * s - 1) * μ + 4 * σ) ≤ (a + 1) * (s * P - 2 * μ) ^ 2 := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  have lhs : a * P * (s * (s - 1) * P - 2 * (2 * s - 1) * μ + 4 * σ) * Q ^ 2
      ≤ P ^ 2 * (a * Q * (s * (s - 1) * Q - 2 * (2 * s - 1) * μH + 4 * σH)) := by
    have e : a * P * (s * (s - 1) * P - 2 * (2 * s - 1) * μ + 4 * σ) * Q ^ 2
        = a * P * (s * (s - 1) * P * Q ^ 2 - 2 * (2 * s - 1) * (μ * Q) * Q + 4 * (σ * Q) *
            Q) := by ring
    rw [e, ← hmean]
    have : 4 * (σ * Q) * Q ≤ 4 * (σH * P) * Q := by nlinarith
    have hk : 0 ≤ a * P := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hk]
  have rhs : (a + 1) * (s * P - 2 * μ) ^ 2 * Q ^ 2 = P ^ 2 * ((a + 1) * (s * Q - 2 * μH) ^ 2) := by
    have : (s * P - 2 * μ) * Q = P * (s * Q - 2 * μH) := by linear_combination 2 * hmean
    have e : (a + 1) * (s * P - 2 * μ) ^ 2 * Q ^ 2 = (a + 1) * ((s * P - 2 * μ) * Q) ^ 2 := by ring
    rw [e, this]; ring
  have : a * P * (s * (s - 1) * P - 2 * (2 * s - 1) * μ + 4 * σ) * Q ^ 2
      ≤ (a + 1) * (s * P - 2 * μ) ^ 2 * Q ^ 2 := by
    rw [rhs]; exact lhs.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg P))
  exact le_of_mul_le_mul_right this hQ2

lemma Phi_coeff_eq_zero (n ε : ℕ) (e : ℕ → ℝ) (k : ℕ) (hk : 2 * n + ε < k) :
    (Phi n ε e).coeff k = 0 := by
  rw [Phi_coeff]
  apply sum_eq_zero; intro j hj
  simp at hj
  simp only [w]
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp

/-- **Core of Theorem 7.2.** -/
theorem core (n ε : ℕ) (hn : 1 ≤ n) (hε : ε ≤ 1) (u : List ℝ) (hlen : u.length = n)
    (hu : ∀ a ∈ u, 0 ≤ a)
    (hE1 : 8 * E u 1 ≤ ((2 * n + ε : ℕ) : ℝ) * (((2 * n + ε : ℕ) : ℝ) - 1)) :
    LCIneq (Phi n ε (E u)) := by
  intro r
  by_cases hr : r + 2 ≤ 2 * n + ε
  swap
  · rw [Phi_coeff_eq_zero n ε _ (r + 2) (by omega), mul_zero]; exact sq_nonneg _
  have hα := newton u hu
  have hEα : ∀ j, E u j = (n.choose j : ℝ) * α u j := fun j ↦ by rw [E_eq_choose_mul_α, hlen]
  set b : ℕ → ℝ := fun j ↦ w (2 * (n - j) + ε) j (r + 2) with hb
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j; simp only [hb, w]; split_ifs <;> positivity
  have hbpos : ∀ j, j ≤ n → 2 * j ≤ r + 2 → 0 < b j := by
    intro j hj h2
    simp only [hb, w, ite_eq_left h2]
    have : 0 < (2 * (n - j) + ε).choose (r + 2 - 2 * j) := Nat.choose_pos (by omega)
    positivity
  set K := min n ((r + 2) / 2) with hK
  have hKn : K ≤ n := min_le_left _ _
  have hbz : ∀ j, K < j → j ≤ n → b j = 0 := by
    intro j h1 _
    have : r + 2 < 2 * j := by omega
    simp only [hb, w]; rw [ite_eq_right (by omega)]
  have hbK : ∀ j ≤ K, 0 < b j := fun j hj ↦ hbpos j (by omega) (by omega)
  set pF : ℕ → ℝ := fun j ↦ E u j * b j with hpF
  set q : ℝ → ℕ → ℝ := fun v j ↦ (n.choose j : ℝ) * v ^ j * b j with hq
  have hpF0 : ∀ j, 0 ≤ pF j := fun j ↦ mul_nonneg (E_nonneg u hu j) (hb0 j)
  set α1 := α u 1 with hα1
  have hα10 : 0 ≤ α1 := hα.nonneg 1
  set φ : ℝ → ℝ := fun v ↦ (∑ j ∈ range (K + 1), q v j * j) * (∑ j ∈ range (K + 1), pF j)
      - (∑ j ∈ range (K + 1), pF j * j) * (∑ j ∈ range (K + 1), q v j) with hφ
  have hφc : Continuous φ := by simp only [hφ, hq]; fun_prop
  have hφ0 : φ 0 ≤ 0 := by
    have h1 : ∑ j ∈ range (K + 1), q 0 j * j = 0 := by
      apply sum_eq_zero; intro j _
      rcases j with _ | j <;> simp [hq]
    have h2 : 0 ≤ ∑ j ∈ range (K + 1), pF j * j :=
        sum_nonneg fun j _ ↦ mul_nonneg (hpF0 j) (Nat.cast_nonneg j)
    have h3 : 0 ≤ ∑ j ∈ range (K + 1), q 0 j := sum_nonneg fun j _ ↦ by
      simp only [hq]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg le_rfl _))
          (hb0 j)
    simp only [hφ, h1, zero_mul, zero_sub, neg_nonpos]
    exact mul_nonneg h2 h3
  have hφ1 : 0 ≤ φ α1 := by
    have := mean_le_of_antitone K pF (q α1)
      (fun i j hij ↦ by
        simp only [hpF, hq, hEα]
        have h := hα.anti i j hij
        have hc : 0 ≤ (n.choose j : ℝ) * (n.choose i : ℝ) * b i * b j :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hb0 i))
              (hb0 j)
        nlinarith [mul_le_mul_of_nonneg_left h hc])
    simp only [hφ]; linarith
  obtain ⟨v, ⟨hv0, hvα⟩, hφv⟩ := intermediate_value_Icc hα10 hφc.continuousOn ⟨hφ0, hφ1⟩
  -- the comparison trinomial
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1E : α1 = E u 1 / n := by simp [hα1, α, hlen]
  have hγm : 1 / 4 + v ≤ ((n : ℝ) + 1) / 2 := by
    have hD : (((2 * n + ε : ℕ) : ℝ)) * (((2 * n + ε : ℕ) : ℝ) - 1) ≤ 2 * n * (2 * n + 1) := by
      have he : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
      have he0 : (0 : ℝ) ≤ ε := Nat.cast_nonneg ε
      push_cast; nlinarith
    have : α1 ≤ (2 * n + 1) / 4 := by
      rw [hα1E, div_le_iff₀ hn0]; nlinarith
    linarith
  have hγ : 0 < 1 / 4 + v := by linarith
  have hH : LCIneq (Phi n ε (fun j ↦ (n.choose j : ℝ) * v ^ j)) := by
    rw [Phi_replicate]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h0 | h1
    · subst h0; rw [pow_zero, one_mul]; exact trinomial_lcIneq n hn _ hγ hγm
    · subst h1; rw [pow_one]
      exact logConcave_linear_mul (1 / 2) (by norm_num) _ (tri_pow_ULC n hn _ hγ hγm)
  have hHr := (Phi_lc_iff n ε r _ hr).mp (hH r)
  apply (Phi_lc_iff n ε r (E u) hr).mpr
  simp only at hHr ⊢
  -- rewrite both in terms of the weights pF and q v
  have epF : ∀ j, E u j * w (2 * (n - j) + ε) j (r + 2) = pF j := fun j ↦ rfl
  have eq : ∀ j, (n.choose j : ℝ) * v ^ j * w (2 * (n - j) + ε) j (r + 2) = q v j := fun j ↦ rfl
  simp only [epF] at ⊢
  simp only [eq] at hHr
  have hL : ∀ j : ℕ, ((r : ℝ) + 2 - 2 * j) = ((r : ℝ) + 2) - 2 * j := fun j ↦ rfl
  rw [moment1 n pF ((r : ℝ) + 2), moment2 n pF ((r : ℝ) + 2)]
  rw [moment1 n (q v) ((r : ℝ) + 2), moment2 n (q v) ((r : ℝ) + 2)] at hHr
  -- restrict to K
  have zF : ∀ (f : ℕ → ℝ), ∑ j ∈ range (n + 1), pF j * f j = ∑ j ∈ range (K + 1), pF j * f j :=
    fun f ↦ sum_range_restrict hKn (fun j h1 h2 ↦ by simp [hpF, hbz j h1 h2])
  have zH : ∀ (f : ℕ → ℝ), ∑ j ∈ range (n + 1), q v j * f j = ∑ j ∈ range (K + 1), q v j * f j :=
    fun f ↦ sum_range_restrict hKn (fun j h1 h2 ↦ by simp [hq, hbz j h1 h2])
  have zF0 : ∑ j ∈ range (n + 1), pF j = ∑ j ∈ range (K + 1), pF j := by
    simpa using zF (fun _ ↦ 1)
  have zH0 : ∑ j ∈ range (n + 1), q v j = ∑ j ∈ range (K + 1), q v j := by
    simpa using zH (fun _ ↦ 1)
  rw [zF0, zF (fun j ↦ (j : ℝ)), zF (fun j ↦ (j : ℝ) ^ 2)]
  rw [zH0, zH (fun j ↦ (j : ℝ)), zH (fun j ↦ (j : ℝ) ^ 2)] at hHr
  have hb00 : 0 < b 0 := hbK 0 (Nat.zero_le _)
  have hP : 0 < ∑ j ∈ range (K + 1), pF j := by
    have := single_le_sum (fun j _ ↦ hpF0 j) (mem_range.mpr (Nat.succ_pos K))
    have h0 : pF 0 = b 0 := by simp [hpF, E_zero]
    linarith
  have hq0 : ∀ j, 0 ≤ q v j := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0 _)) (hb0 j)
  have hQ : 0 < ∑ j ∈ range (K + 1), q v j := by
    have := single_le_sum (fun j _ ↦ hq0 j) (mem_range.mpr (Nat.succ_pos K))
    have h0 : q v 0 = b 0 := by simp [hq]
    linarith
  have hmean : (∑ j ∈ range (K + 1), q v j * j) * (∑ j ∈ range (K + 1), pF j)
      = (∑ j ∈ range (K + 1), pF j * j) * (∑ j ∈ range (K + 1), q v j) := by
    simp only [hφ] at hφv; linarith
  have hsec : (∑ j ∈ range (K + 1), pF j * (j : ℝ) ^ 2) * (∑ j ∈ range (K + 1), q v j)
      ≤ (∑ j ∈ range (K + 1), q v j * (j : ℝ) ^ 2) * (∑ j ∈ range (K + 1), pF j) := by
    rcases hv0.eq_or_lt with hv | hv
    · -- v = 0: the mean under pF is 0, so is the second moment
      subst hv
      have hm0 : ∑ j ∈ range (K + 1), q 0 j * j = 0 := by
        apply sum_eq_zero; intro j _
        rcases j with _ | j <;> simp [hq]
      rw [hm0, zero_mul] at hmean
      have hμ : ∑ j ∈ range (K + 1), pF j * j = 0 := by
        rcases mul_eq_zero.mp hmean.symm with h | h
        · exact h
        · linarith
      have hterm : ∀ j ∈ range (K + 1), pF j * j = 0 :=
        (sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hpF0 j) (Nat.cast_nonneg j)).mp hμ
      have hσ : ∑ j ∈ range (K + 1), pF j * (j : ℝ) ^ 2 = 0 := by
        apply sum_eq_zero; intro j hj
        rw [sq, ← mul_assoc, hterm j hj, zero_mul]
      rw [hσ, zero_mul]
      exact mul_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (hq0 j) (sq_nonneg _)) hP.le
    · -- v > 0: relatively log-concave weights
      apply second_moment_le K pF (q v) (fun j ↦ α u j / v ^ j)
      · intro j hj
        have : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        exact mul_pos (mul_pos this (pow_pos hv _)) (hbK j hj)
      · intro j; exact div_nonneg (hα.nonneg j) (pow_nonneg hv.le _)
      · intro j
        rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hl := hα.lc j
        have e : (v ^ (j + 1)) ^ 2 = v ^ j * v ^ (j + 2) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
      · intro j hj
        have : 0 < α u (j + 1) := by
          have := (div_pos_iff.mp hj)
          rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · exact absurd h2 (not_lt.mpr (pow_nonneg hv.le _))
        exact div_pos (hα.init j this) (pow_pos hv _)
      · intro j
        simp only [hpF, hq, hEα j]
        field_simp
      · exact hmean.symm
  exact transfer _ _ _ _ _ _ _ _ (by
      have : ((r + 2 : ℕ) : ℝ) ≤ ((2 * n + ε : ℕ) : ℝ) := by exact_mod_cast hr
      push_cast at this ⊢; linarith) hP hQ hmean hsec hHr

end HLUnimodal
