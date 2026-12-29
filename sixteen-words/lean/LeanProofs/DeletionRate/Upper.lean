import LeanProofs.DeletionRate.Words

/-!
# The upper bound on `H n (n - m)`

Fix `1 ≤ m ≤ n` and `M` with `(1 + r) ^ m (1 - r) ^ (n - m) ≤ M` on `[0, 1]`. For every input `xs` of length `n`,
the set `A xs` of its length-`m` subsequences has `mu`-mass at least `p = 1 / (8 m n ^ 2 M)` (`mass_A`): if one bit
occurs at least `m` times, the constant word alone suffices; otherwise `exists_good_r` and `Gv_le` with `mu_ge` give
the bound. Drawing `D = ⌈(n + 1) / p⌉` words independently from `mu` misses a fixed input with probability at most
`(1 - p) ^ D ≤ exp (-(n + 1)) < 2 ^ (-n)`, so some draw covers every input (`H_upper`).
-/

namespace DeletionCover.Rate

open Finset

theorem card_filter_getD (b : Bool) : ∀ xs : List Bool,
    ((range xs.length).filter fun j => xs.getD j false = b).card = xs.count b
  | [] => by simp
  | a :: l => by
    have ih := card_filter_getD b l
    rw [card_filter] at ih ⊢
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.count_cons]
    by_cases h : a = b <;> simp [h]

theorem one_le_bound {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {M : ℝ} (hM1 : 1 ≤ M) :
    8 ≤ 8 * (m : ℝ) * n ^ 2 * M := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm1 hmn
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hnM : (1 : ℝ) ≤ (n : ℝ) ^ 2 * M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) hM1
  have : (1 : ℝ) ≤ m * ((n : ℝ) ^ 2 * M) := one_le_mul_of_one_le_of_one_le hm hnM
  nlinarith

/-- Every input of length `n` keeps `mu`-mass at least `1 / (8 m n ^ 2 M)` on its length-`m` subsequences. -/
theorem mass_A {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {M : ℝ}
    (hM : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 + r) ^ m * (1 - r) ^ (n - m) ≤ M)
    (xs : List Bool) (hxs : xs.length = n) :
    1 / (8 * m * n ^ 2 * M) ≤ ∑ w ∈ (words m).filter (fun w => w.Sublist xs), mu m w := by
  have hM1 : 1 ≤ M := by simpa using hM 0 le_rfl zero_le_one
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm1 hmn
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hQ := one_le_bound hm1 hmn hM1
  set A := (words m).filter (fun w => w.Sublist xs) with hA
  have hmu0 : 0 ≤ ∑ w ∈ A, mu m w := sum_nonneg fun w _ => mu_nonneg m w
  set x : ℕ → Bool := fun j => xs.getD j false with hxdef
  have hx : ∀ j (h : j < xs.length), x j = xs[j] := fun j h => List.getD_eq_getElem _ _ h
  by_cases hc : ∀ b : Bool, ((range n).filter fun j => x j = b).card < m
  · obtain ⟨r, hr0, hr1, hG⟩ := exists_good_r x m hc hm1 hmn
    have hGl := Gv_le n x xs hxs hx m hm1 hr0.le hr1.le
    have h1r : 0 ≤ 1 - r := by linarith
    have hsum : ∑ w ∈ A, (1 / 2) * r ^ tsw w ≤ m * (1 + r) ^ (m - 1) * ∑ w ∈ A, mu m w := by
      rw [mul_sum]; apply sum_le_sum; intro w hw
      have := mu_ge hm1 (mem_filter.mp hw).1 hr0.le
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hpow : (1 + r) ^ m = (1 + r) * (1 + r) ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have key : 1 / (8 * (n : ℝ) ^ 2) ≤ M * (m * ∑ w ∈ A, mu m w) := by
      calc 1 / (8 * (n : ℝ) ^ 2) ≤ Gv n x m r := hG
        _ ≤ (1 - r) ^ (n - m) * (1 + r) * ∑ w ∈ A, (1 / 2) * r ^ tsw w := hGl
        _ ≤ (1 - r) ^ (n - m) * (1 + r) * (m * (1 + r) ^ (m - 1) * ∑ w ∈ A, mu m w) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ((1 + r) ^ m * (1 - r) ^ (n - m)) * (m * ∑ w ∈ A, mu m w) := by rw [hpow]; ring
        _ ≤ M * (m * ∑ w ∈ A, mu m w) :=
            mul_le_mul_of_nonneg_right (hM r hr0.le hr1.le) (by positivity)
    rw [div_le_iff₀ (by positivity)] at key
    rw [div_le_iff₀ (by positivity)]
    have : (∑ w ∈ A, mu m w) * (8 * m * n ^ 2 * M) = M * (m * ∑ w ∈ A, mu m w) * (8 * n ^ 2) := by ring
    linarith
  · push_neg at hc
    obtain ⟨b, hb⟩ := hc
    rw [← hxs, hxdef, card_filter_getD] at hb
    have hrep : List.replicate m b ∈ A := by
      rw [hA, mem_filter, mem_words]
      exact ⟨List.length_replicate, List.replicate_sublist_iff.mpr hb⟩
    have hmu : mu m (List.replicate m b) = 1 / (2 * m) := by
      unfold mu; rw [tsw_replicate]; simp
    calc 1 / (8 * (m : ℝ) * n ^ 2 * M) ≤ 1 / (2 * m) :=
          one_div_le_one_div_of_le (by positivity) (by
            have hnM : (1 : ℝ) ≤ (n : ℝ) ^ 2 * M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) hM1
            nlinarith [mul_le_mul_of_nonneg_left hnM (by positivity : (0 : ℝ) ≤ 8 * m)])
      _ = mu m (List.replicate m b) := hmu.symm
      _ ≤ ∑ w ∈ A, mu m w := single_le_sum (fun w _ => mu_nonneg m w) hrep

/-- The upper bound: for `1 ≤ m ≤ n`, any `M` bounding `(1 + r) ^ m (1 - r) ^ (n - m)` on `[0, 1]` gives
`H n (n - m) ≤ 8 m n ^ 2 (n + 1) M + 1`. -/
theorem H_upper {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {M : ℝ}
    (hM : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 + r) ^ m * (1 - r) ^ (n - m) ≤ M) :
    (H n (n - m) : ℝ) ≤ 8 * m * n ^ 2 * (n + 1) * M + 1 := by
  classical
  have hM1 : 1 ≤ M := by simpa using hM 0 le_rfl zero_le_one
  have hQ8 := one_le_bound hm1 hmn hM1
  have hQ : 0 < 8 * (m : ℝ) * n ^ 2 * M := by linarith
  set p : ℝ := 1 / (8 * m * n ^ 2 * M) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hQ]; linarith
  set D : ℕ := ⌈((n : ℝ) + 1) / p⌉₊ with hD
  have hDp : (n : ℝ) + 1 ≤ D * p := by
    have := Nat.le_ceil (((n : ℝ) + 1) / p); rw [div_le_iff₀ hp0] at this; linarith
  set F := Fintype.piFinset (fun _ : Fin D => words m) with hF
  -- the draw has total weight one
  have hWsum : ∑ f ∈ F, ∏ i, mu m (f i) = 1 := by
    rw [hF, ← prod_univ_sum]; simp [sum_mu hm1]
  -- expected number of missed inputs
  have hfac : ∑ f ∈ F, (∏ i, mu m (f i)) *
        ∑ xs ∈ words n, (if ∀ i, ¬ (f i).Sublist xs then (1 : ℝ) else 0) =
      ∑ xs ∈ words n, ∏ _i : Fin D, ∑ w ∈ words m, mu m w * (if ¬ w.Sublist xs then 1 else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro xs _
    rw [hF, prod_univ_sum]
    apply sum_congr rfl; intro f _
    rw [prod_mul_distrib, Fintype.prod_boole]
    congr 1
    by_cases h : ∀ i, ¬ (f i).Sublist xs <;> simp [h]
  have hmiss : ∀ xs ∈ words n,
      ∏ _i : Fin D, ∑ w ∈ words m, mu m w * (if ¬ w.Sublist xs then 1 else 0) ≤ (1 - p) ^ D := by
    intro xs hxs
    have e1 := sum_filter_add_sum_filter_not (words m) (fun w => w.Sublist xs) (mu m)
    have e2 : ∑ w ∈ words m, mu m w * (if ¬ w.Sublist xs then 1 else 0) =
        ∑ w ∈ (words m).filter (fun w => ¬ w.Sublist xs), mu m w := by
      rw [sum_filter]; apply sum_congr rfl; intro w _; split_ifs <;> simp
    have hA := mass_A hm1 hmn hM xs (mem_words.mp hxs)
    rw [sum_mu hm1] at e1
    have hnn : 0 ≤ ∑ w ∈ words m, mu m w * (if ¬ w.Sublist xs then (1 : ℝ) else 0) :=
      sum_nonneg fun w _ => mul_nonneg (mu_nonneg m w) (by split_ifs <;> norm_num)
    calc ∏ _i : Fin D, ∑ w ∈ words m, mu m w * (if ¬ w.Sublist xs then 1 else 0)
        ≤ ∏ _i : Fin D, (1 - p) :=
          Finset.prod_le_prod₀ (fun _ _ => hnn) (fun _ _ => by rw [e2]; linarith)
      _ = (1 - p) ^ D := by simp
  have hE : (1 - p) ^ D ≤ Real.exp (-((n : ℝ) + 1)) := by
    calc (1 - p) ^ D ≤ Real.exp (-p) ^ D :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) D
      _ = Real.exp (D * (-p)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h2n : Real.exp (-((n : ℝ) + 1)) * 2 ^ n < 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (2 : ℝ) ^ n < 2 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ Real.exp 1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) he.le _
      _ = Real.exp ((n : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hexp : ∑ f ∈ F, (∏ i, mu m (f i)) *
      ∑ xs ∈ words n, (if ∀ i, ¬ (f i).Sublist xs then (1 : ℝ) else 0) < ∑ f ∈ F, (∏ i, mu m (f i)) * 1 := by
    rw [hfac]
    simp only [mul_one]; rw [hWsum]
    calc _ ≤ ∑ _xs ∈ words n, (1 - p) ^ D := sum_le_sum hmiss
      _ = (1 - p) ^ D * 2 ^ n := by rw [← mul_one ((1 - p) ^ D), ← mul_sum, sum_words_one, mul_one]
      _ ≤ Real.exp (-((n : ℝ) + 1)) * 2 ^ n := mul_le_mul_of_nonneg_right hE (by positivity)
      _ < 1 := h2n
  obtain ⟨f, hfF, hlt⟩ := exists_lt_of_sum_lt hexp
  have hW0 : 0 ≤ ∏ i, mu m (f i) := prod_nonneg fun i _ => mu_nonneg m (f i)
  have hmiss0 : ∑ xs ∈ words n, (if ∀ i, ¬ (f i).Sublist xs then (1 : ℝ) else 0) < 1 :=
    lt_of_mul_lt_mul_left hlt hW0
  -- the draw is a cover
  set S := (univ : Finset (Fin D)).image f with hS
  have hcov : Covers S n := by
    intro xs hxs
    by_contra hno
    push Not at hno
    have hall : ∀ i, ¬ (f i).Sublist xs := fun i => hno (f i) (mem_image_of_mem f (mem_univ i))
    have : (1 : ℝ) ≤ ∑ xs ∈ words n, (if ∀ i, ¬ (f i).Sublist xs then (1 : ℝ) else 0) := by
      have h1 := single_le_sum (f := fun xs => if ∀ i, ¬ (f i).Sublist xs then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_words.mpr hxs)
      simpa [hall] using h1
    linarith
  have hunif : Uniform S (n - (n - m)) := by
    rw [Nat.sub_sub_self hmn]
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact mem_words.mp (Fintype.mem_piFinset.mp hfF i)
  have hHD : (H n (n - m) : ℝ) ≤ D := by
    have h1 := H_le hcov hunif
    have h2 : S.card ≤ D := by
      calc S.card ≤ (univ : Finset (Fin D)).card := card_image_le
        _ = D := by simp
    exact_mod_cast h1.trans h2
  have hDlt : (D : ℝ) < ((n : ℝ) + 1) / p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hval : ((n : ℝ) + 1) / p = 8 * m * n ^ 2 * (n + 1) * M := by
    rw [hp]; field_simp
  linarith

end DeletionCover.Rate
