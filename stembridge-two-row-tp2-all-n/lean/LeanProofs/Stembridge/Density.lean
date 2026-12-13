import LeanProofs.Stembridge.Bridge

/-!
# From the parametrisation to every `TP₂` matrix (Lemma 2.2) and the main theorem

* `Fab_A_nonneg` : `F_{a,b}(A(x)) ≥ 0` for every `x ≥ 1` (charging + bridge + normalisation).
* `Fab_nonneg_of_pos` : positive `TP₂` matrices are `D₁ A(x) D₂` with `x_{kl}` the ratio of
  adjacent `2 × 2` minors, which telescopes.
* `TP2_mul` : `2 × 2` Cauchy-Binet, `TP₂` is closed under products.
* `stembridge_two_row` : `F_{a,b}(M) ≥ 0` for every `TP₂` matrix, through `K_ε M K_ε` with
  `K_ε = (ε^{|i-j|})`. (Deviation recorded: the paper uses `ε^{(i-j)^2}`; `ε^{|i-j|}` is also `TP₂`
  and its check is linear, so it is used here.)
-/

open Finset Function Equiv Filter Topology

namespace Stembridge2Row

variable {n : ℕ}

/-- `TP₂`: nonnegative entries and nonnegative `2 × 2` minors. -/
def TP2 (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i i' j j' : Fin n, i < i' → j < j' → M i j' * M i' j ≤ M i j * M i' j'

/-- `F_{a,b}(M) = ab · S_{a,b}(M) - n · C_n(M)`. For `n = a + b` and `2 ≤ b < a` it equals `φ^{(a,b)}[M]`
by Lemma 2.1 (cited); outside that range it is not the immanant. -/
noncomputable def Fab (a b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (a * b : ℕ) * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ σ.cycleType = {a, b}), wt M σ -
    n * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ σ.cycleType = {n}), wt M σ

/-- The theorem on the parametrisation: `F_{a,b}(A(x)) ≥ 0` for all `x ≥ 1`. -/
theorem Fab_A_nonneg {a b : ℕ} (hs : Shape a b n) (hb2 : 2 ≤ b) {x : Cut n → ℝ}
    (hx : ∀ c, 1 ≤ x c) : 0 ≤ Fab a b (A x) := by
  have hn2 : 2 ≤ n := by have := hs.hn; omega
  have key := source_le_target hx hs
  rw [sum_sources hn2 (W x), sum_targets hs hb2 (W x)] at key
  have hκ := mon_pos hx (dd n)
  unfold Fab
  simp_rw [wt_A_eq, ← sum_mul]
  nlinarith

/-- Scaling rows and columns by positive numbers scales `F` by a positive number. -/
lemma Fab_scale (a b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (d₁ d₂ : Fin n → ℝ) :
    Fab a b (fun i j ↦ d₁ i * M i j * d₂ j) = (∏ i, d₁ i) * (∏ j, d₂ j) * Fab a b M := by
  have hwt : ∀ σ : Perm (Fin n), wt (fun i j ↦ d₁ i * M i j * d₂ j) σ =
      (∏ i, d₁ i) * (∏ j, d₂ j) * wt M σ := by
    intro σ
    simp only [wt, prod_mul_distrib]
    rw [Equiv.prod_comp σ d₂]
    ring
  simp only [Fab, hwt, ← mul_sum]
  ring

section Telescope

lemma prod_range_ratio (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0) (i : ℕ) :
    ∏ k ∈ range i, (f (k + 1) / f k) = f i / f 0 := by
  induction i with
  | zero => simp [div_self (hf 0)]
  | succ i ih =>
    rw [prod_range_succ, ih]
    field_simp [hf i, hf 0]

/-- Double telescoping of the adjacent minor ratios. -/
lemma prod_ratio_rect (g : ℕ → ℕ → ℝ) (hg : ∀ k l, g k l ≠ 0) (i j : ℕ) :
    ∏ k ∈ range i, ∏ l ∈ range j, (g k l * g (k + 1) (l + 1) / (g k (l + 1) * g (k + 1) l)) =
      g i j * g 0 0 / (g i 0 * g 0 j) := by
  have inner : ∀ k, ∏ l ∈ range j, (g k l * g (k + 1) (l + 1) / (g k (l + 1) * g (k + 1) l)) =
      (g (k + 1) j / g k j) / (g (k + 1) 0 / g k 0) := by
    intro k
    rw [← prod_range_ratio (fun l ↦ g (k + 1) l / g k l)
      (fun l ↦ div_ne_zero (hg _ _) (hg _ _)) j]
    refine prod_congr rfl fun l _ ↦ ?_
    field_simp [hg k l, hg (k + 1) (l + 1), hg k (l + 1), hg (k + 1) l]
  simp_rw [inner]
  have := prod_range_ratio (fun k ↦ g k j / g k 0) (fun k ↦ div_ne_zero (hg _ _) (hg _ _)) i
  rw [show (fun k ↦ (g (k + 1) j / g k j) / (g (k + 1) 0 / g k 0)) =
      (fun k ↦ (g (k + 1) j / g (k + 1) 0) / (g k j / g k 0)) by
    funext k; field_simp [hg k j, hg (k + 1) 0, hg k 0, hg (k + 1) j]]
  rw [this]
  field_simp [hg i j, hg 0 0, hg i 0, hg 0 j]

end Telescope

/-- Lemma 2.2, positive case: a `TP₂` matrix with positive entries satisfies `F ≥ 0`. -/
theorem Fab_nonneg_of_pos {a b : ℕ} (hs : Shape a b n) (hb2 : 2 ≤ b)
    (M : Matrix (Fin n) (Fin n) ℝ) (hpos : ∀ i j, 0 < M i j) (hM : TP2 M) : 0 ≤ Fab a b M := by
  have hn : 0 < n := by have := hs.hn; have := hs.hb; omega
  -- extend `M` to `ℕ × ℕ`
  set g : ℕ → ℕ → ℝ := fun i j ↦ if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 1
  have hg : ∀ k l, 0 < g k l := by
    intro k l; simp only [g]; split_ifs <;> simp [hpos]
  have hgM : ∀ i j : Fin n, g i.val j.val = M i j := by
    intro i j; simp [g, i.isLt, j.isLt]
  set R : ℕ → ℕ → ℝ := fun k l ↦ g k l * g (k + 1) (l + 1) / (g k (l + 1) * g (k + 1) l)
  set x : Cut n → ℝ := fun c ↦
    if c.1.val + 1 < n ∧ c.2.val + 1 < n then R c.1.val c.2.val else 1
  have hx : ∀ c, 1 ≤ x c := by
    intro c
    simp only [x]
    split_ifs with h
    · simp only [R]
      rw [le_div_iff₀ (mul_pos (hg _ _) (hg _ _)), one_mul]
      have := hM.2 c.1 ⟨c.1.val + 1, h.1⟩ c.2 ⟨c.2.val + 1, h.2⟩
        (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp))
      rw [← hgM, ← hgM, ← hgM, ← hgM] at this
      simpa using this
    · exact le_rfl
  -- `A(x)_{ij} = M_{ij} M_{00} / (M_{i0} M_{0j})`
  have hA : ∀ i j : Fin n, A x i j = g i.val j.val * g 0 0 / (g i.val 0 * g 0 j.val) := by
    intro i j
    rw [← prod_ratio_rect g (fun k l ↦ (hg k l).ne')]
    unfold A
    rw [show (univ.filter fun c : Cut n ↦ c.1.val < i.val ∧ c.2.val < j.val) =
        (univ.filter fun k : Fin n ↦ k.val < i.val) ×ˢ (univ.filter fun l : Fin n ↦ l.val < j.val)
        by rw [← filter_product, univ_product_univ], prod_product]
    have hconv : ∀ (F : ℕ → ℝ) (r : ℕ), r ≤ n →
        ∏ k ∈ univ.filter (fun k : Fin n ↦ k.val < r), F k.val = ∏ k ∈ range r, F k := by
      intro F r hr
      rw [prod_filter, Fin.prod_univ_eq_prod_range (fun k ↦ if k < r then F k else 1),
        ← prod_filter]
      congr 1
      ext k; simp only [mem_filter, mem_range]; omega
    have hin : ∀ k ∈ univ.filter (fun k : Fin n ↦ k.val < i.val),
        ∏ l ∈ univ.filter (fun l : Fin n ↦ l.val < j.val), x (k, l) =
          ∏ l ∈ range j.val, R k.val l := by
      intro k hk
      rw [← hconv (R k.val) j.val j.isLt.le]
      refine prod_congr rfl fun l hl ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hk hl
      simp only [x]
      rw [if_pos ⟨by omega, by omega⟩]
    rw [prod_congr rfl hin, hconv (fun k ↦ ∏ l ∈ range j.val, R k l) i.val i.isLt.le]
  -- `M = D₁ A(x) D₂`
  set d₁ : Fin n → ℝ := fun i ↦ g i.val 0 / g 0 0
  set d₂ : Fin n → ℝ := fun j ↦ g 0 j.val
  have hMA : M = fun i j ↦ d₁ i * A x i j * d₂ j := by
    funext i j
    rw [hA, ← hgM]
    simp only [d₁, d₂]
    field_simp [(hg i.val 0).ne', (hg 0 0).ne', (hg 0 j.val).ne']
  rw [hMA, Fab_scale]
  refine mul_nonneg (mul_nonneg (prod_nonneg fun i _ ↦ ?_) (prod_nonneg fun j _ ↦ ?_))
    (Fab_A_nonneg hs hb2 hx)
  · exact (div_pos (hg _ _) (hg _ _)).le
  · exact (hg _ _).le

/-- `2 × 2` Cauchy-Binet in the form needed: `TP₂` is closed under products. -/
lemma TP2_mul {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : TP2 P) (hQ : TP2 Q) : TP2 (P * Q) := by
  refine ⟨fun i j ↦ ?_, fun i i' j j' hi hj ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (hP.1 _ _) (hQ.1 _ _)
  · simp only [Matrix.mul_apply]
    rw [← sub_nonneg, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    -- symmetrise in the two summation indices
    set D : Fin n → Fin n → ℝ := fun p q ↦
      P i p * Q p j * (P i' q * Q q j') - P i p * Q p j' * (P i' q * Q q j)
    have hsym : ∑ p, ∑ q, D p q = ∑ p, ∑ q, D q p := sum_comm
    have hpair : ∀ p q, 0 ≤ D p q + D q p := by
      intro p q
      have hmn : D p q + D q p =
          (P i p * P i' q - P i q * P i' p) * (Q p j * Q q j' - Q p j' * Q q j) := by
        simp only [D]; ring
      rw [hmn]
      rcases lt_trichotomy p q with hpq | rfl | hpq
      · have h1 := hP.2 i i' p q hi hpq
        have h2 := hQ.2 p q j j' hpq hj
        exact mul_nonneg (by linarith) (by linarith)
      · ring_nf; exact le_rfl
      · have h1 := hP.2 i i' q p hi hpq
        have h2 := hQ.2 q p j j' hpq hj
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ ∑ p, ∑ q, (D p q + D q p) :=
      sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ hpair p q
    simp only [sum_add_distrib] at this
    have hgoal : ∑ p, ∑ q, D p q = ∑ x, ∑ y,
        (P i x * Q x j * (P i' y * Q y j') - P i x * Q x j' * (P i' y * Q y j)) := rfl
    linarith

/-- `K_ε = (ε^{|i-j|})`. -/
noncomputable def K (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ε ^ ((i.val - j.val) + (j.val - i.val))

lemma K_TP2 {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : TP2 (K (n := n) ε) := by
  refine ⟨fun i j ↦ (pow_pos h0 _).le, fun i i' j j' hi hj ↦ ?_⟩
  simp only [K, ← pow_add]
  apply pow_le_pow_of_le_one h0.le h1
  rw [Fin.lt_def] at hi hj
  omega

lemma K_zero : K (n := n) 0 = 1 := by
  funext i j
  simp only [K, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · have : (i.val - j.val) + (j.val - i.val) ≠ 0 := by
      intro h'; exact h (Fin.ext (by omega))
    simp [zero_pow this]

lemma continuous_Fab (a b : ℕ) : Continuous (Fab (n := n) a b) := by
  unfold Fab wt
  fun_prop

lemma continuous_K : Continuous fun ε : ℝ ↦ K (n := n) ε := by
  unfold K
  fun_prop

/-- **Theorem 1.1** (two rows, `b ≥ 2`): `φ^{(a,b)}[M] = F_{a,b}(M) ≥ 0` for every `TP₂` matrix. -/
theorem stembridge_two_row {a b : ℕ} (hb2 : 2 ≤ b) (hba : b < a)
    (M : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) (hM : TP2 M) : 0 ≤ Fab a b M := by
  have hs : Shape a b (a + b) := ⟨rfl, by omega, hba⟩
  by_cases hpos : ∃ p q, 0 < M p q
  · obtain ⟨p, q, hpq⟩ := hpos
    -- `F` along the curve `ε ↦ K_ε M K_ε` is continuous and equals `F(M)` at `ε = 0`
    have hcont : Continuous fun ε : ℝ ↦ Fab a b (K ε * M * K ε) :=
      (continuous_Fab a b).comp ((continuous_K.matrix_mul continuous_const).matrix_mul continuous_K)
    have hlim : Tendsto (fun ε : ℝ ↦ Fab a b (K ε * M * K ε)) (𝓝[>] 0) (𝓝 (Fab a b M)) := by
      have := hcont.tendsto 0
      simp only [K_zero, Matrix.one_mul, Matrix.mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have hK := K_TP2 (n := a + b) hε.1 hε.2.le
    refine Fab_nonneg_of_pos hs hb2 _ (fun i j ↦ ?_) (TP2_mul (TP2_mul hK hM) hK)
    -- entries of `K M K` are positive
    simp only [Matrix.mul_apply]
    have hterm : 0 < (K ε i p * M p q) * K ε q j :=
      mul_pos (mul_pos (pow_pos hε.1 _) hpq) (pow_pos hε.1 _)
    calc (0 : ℝ) < (K ε i p * M p q) * K ε q j := hterm
      _ ≤ (∑ k, K ε i k * M k q) * K ε q j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_pos hε.1 _).le
          exact single_le_sum (f := fun k ↦ K ε i k * M k q)
            (fun k _ ↦ mul_nonneg (pow_pos hε.1 _).le (hM.1 _ _)) (mem_univ p)
      _ ≤ ∑ k, (∑ l, K ε i l * M l k) * K ε k j := by
          exact single_le_sum (f := fun k ↦ (∑ l, K ε i l * M l k) * K ε k j)
            (fun k _ ↦ mul_nonneg (sum_nonneg fun l _ ↦
              mul_nonneg (pow_pos hε.1 _).le (hM.1 _ _)) (pow_pos hε.1 _).le) (mem_univ q)
  · -- `M = 0`, so every weight vanishes
    push Not at hpos
    have hzero : M = 0 := by
      funext i j; exact le_antisymm (hpos i j) (hM.1 i j)
    have hwt : ∀ σ : Perm (Fin (a + b)), wt M σ = 0 := by
      intro σ
      rw [wt, hzero]
      exact prod_eq_zero (mem_univ ⟨0, by omega⟩) rfl
    simp [Fab, hwt]

end Stembridge2Row
