import Mathlib

/-!
# The quiz show bound only gets better

Yao, Lidbetter and Baykal-Gürsoy (arXiv:2607.12867v1, §6.3) conjectured that in the quiz show game
with fixed main
pot `M` and consolation pot `C = 1`, the ratio `v / v_k` of the game value to the bound of their
Theorem 4 is
non-decreasing in `M`. We prove it for the planar form of the game.

Questions are `0, …, n-1` with success probabilities `α 0 ≤ … ≤ α (n-1)` in `(0,1)`. Put `c i = (1 -
α i)/α i`
(the odds against question `i`), `g S = 1 - ∏_{i∈S} α i`, and `h S (s,u) = ∑_{i∈S} max (s * c i) u`.

* `F` is the planar feasible set `{(s,u) ≥ 0 : h S (s,u) ≤ g S for all S ⊆ {0,…,n-1}}`, and `v M` is
  the
  maximum of `M s + u` over `F`. That this is the value of the quiz show game is the paper's Lemma
  2, which rests on
  two classical polymatroid facts (Agnetis–Detti–Pranzo–Sodhi 2009; Edmonds 1970) and is cited, not
  formalised.
* `vk M` is the bound of Theorem 4 of the source, written literally: `a i = M α i/(1 - α i)`, `b i =
  1`,
  `k = min {ℓ : ∑_{i>ℓ} 1/b i ≤ ∑_{i≤ℓ} 1/a i}` (0-indexed) and `vk = λ_k f` with
  `λ_k = (a_k + b_k)/(a_k ∑_{i≤k} 1/a_i + b_k ∑_{i>k} 1/b_i)` and `f = g {0,…,n-1}`.

Main results:
* `vk_eq_W`: `vk M` is the largest of the lines `σ_j (M + c_j)`, the support function of the bigger
  polygon `G`;
* `v_le_vk`: `v ≤ vk` (Theorem 4's bound, in planar form);
* `key`: if `P k < M (n-k)` then every maximiser `(s,u)` of `M s + u` over `F` has `u ≤ c_k s` (the
  paper's Lemma 4);
* `ratio_monotone`: `M ↦ v M / vk M` is monotone on `(0, ∞)` (the conjecture).
-/

namespace QuizShowRatio

open Finset Filter Topology

variable (n : ℕ) (α : ℕ → ℝ)

/-- Standing hypotheses: at least one question, probabilities in `(0,1)`, sorted. -/
structure Hyp : Prop where
  n_pos : 0 < n
  pos : ∀ i < n, 0 < α i
  lt_one : ∀ i < n, α i < 1
  mono : ∀ i j, i ≤ j → j < n → α i ≤ α j

/-- Odds against question `i`. -/
noncomputable def c (i : ℕ) : ℝ := (1 - α i) / α i

/-- Probability of at least one wrong answer among the questions in `S`. -/
noncomputable def g (S : Finset ℕ) : ℝ := 1 - ∏ i ∈ S, α i

/-- `h S (s,u) = ∑_{i∈S} max (s c_i) u`. -/
noncomputable def h (S : Finset ℕ) (p : ℝ × ℝ) : ℝ := ∑ i ∈ S, max (p.1 * c α i) p.2

/-- The planar feasible set. -/
def F : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ S ⊆ range n, h α S p ≤ g α S}

/-- The objective `M s + u`. -/
def obj (M : ℝ) (p : ℝ × ℝ) : ℝ := M * p.1 + p.2

/-- The value of the game in planar form. -/
noncomputable def v (M : ℝ) : ℝ := sSup (obj M '' F n α)

/-- Prefix sums `P k = c_0 + … + c_{k-1}`. -/
noncomputable def P (k : ℕ) : ℝ := ∑ i ∈ range k, c α i

/-- `f = g {0,…,n-1}`. -/
noncomputable def f : ℝ := g α (range n)

/-- The corner `Q_k = σ_k (1, c_k)` of `G` has `σ_k = f / (P k + (n-k) c_k)`. -/
noncomputable def σ (k : ℕ) : ℝ := f n α / (P α k + ((n : ℝ) - k) * c α k)

/-- The value of `M s + u` at the corner `Q_k`. -/
noncomputable def line (k : ℕ) (M : ℝ) : ℝ := σ n α k * (M + c α k)

variable {n α}

/-! ### Basic facts -/

lemma c_pos (H : Hyp n α) {i : ℕ} (hi : i < n) : 0 < c α i :=
  div_pos (by linarith [H.lt_one i hi]) (H.pos i hi)

lemma c_anti (H : Hyp n α) {i j : ℕ} (hij : i ≤ j) (hj : j < n) : c α j ≤ c α i := by
  have hi : i < n := lt_of_le_of_lt hij hj
  unfold c
  rw [div_le_div_iff₀ (H.pos j hj) (H.pos i hi)]
  nlinarith [H.mono i j hij hj]

lemma c_ge (H : Hyp n α) {i : ℕ} (hi : i < n) : 1 - α i ≤ c α i := by
  unfold c
  rw [le_div_iff₀ (H.pos i hi)]
  nlinarith [H.pos i hi, H.lt_one i hi]

lemma prod_pos (H : Hyp n α) {S : Finset ℕ} (hS : S ⊆ range n) : 0 < ∏ i ∈ S, α i :=
  Finset.prod_pos fun i hi => H.pos i (mem_range.1 (hS hi))

lemma prod_le_one (H : Hyp n α) {S : Finset ℕ} (hS : S ⊆ range n) : ∏ i ∈ S, α i ≤ 1 :=
  Finset.prod_le_one₀ (fun i hi => (H.pos i (mem_range.1 (hS hi))).le)
    fun i hi => (H.lt_one i (mem_range.1 (hS hi))).le

lemma P_nonneg (H : Hyp n α) {k : ℕ} (hk : k ≤ n) : 0 ≤ P α k :=
  sum_nonneg fun i hi => (c_pos H (lt_of_lt_of_le (mem_range.1 hi) hk)).le

lemma P_succ (k : ℕ) : P α (k + 1) = P α k + c α k := by
  simp [P, sum_range_succ]

lemma f_pos (H : Hyp n α) : 0 < f n α := by
  unfold f g
  have h0 : (0 : ℕ) ∈ range n := mem_range.2 H.n_pos
  rw [← mul_prod_erase _ _ h0]
  have h1 := prod_le_one H (S := (range n).erase 0) (erase_subset _ _)
  have h2 := prod_pos H (S := (range n).erase 0) (erase_subset _ _)
  nlinarith [H.lt_one 0 H.n_pos, H.pos 0 H.n_pos]

/-! ### `F` is compact, so `v` is attained -/

lemma h_continuous (S : Finset ℕ) : Continuous (h α S) := by
  unfold h
  fun_prop

lemma F_bound (H : Hyp n α) {p : ℝ × ℝ} (hp : p ∈ F n α) : p.1 ≤ 1 ∧ p.2 ≤ 1 := by
  obtain ⟨h1, h2, hS⟩ := hp
  have h0 := hS {0} (by simpa using H.n_pos)
  simp [h, g] at h0
  have hc := c_pos H H.n_pos
  have ha := H.pos 0 H.n_pos
  have hl := H.lt_one 0 H.n_pos
  have e1 : p.1 * c α 0 ≤ 1 - α 0 := h0.1
  have e2 : p.2 ≤ 1 - α 0 := h0.2
  refine ⟨?_, by linarith⟩
  have : p.1 * c α 0 * α 0 = p.1 * (1 - α 0) := by
    unfold c; field_simp
  nlinarith

lemma F_compact (H : Hyp n α) : IsCompact (F n α) := by
  have hc : IsClosed (F n α) := by
    have : F n α = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2} ∩
        ⋂ S ∈ (range n).powerset, {p | h α S p ≤ g α S} := by
      ext p; simp [F, and_assoc]
    rw [this]
    refine ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter ?_
    exact isClosed_biInter fun S _ => isClosed_le (h_continuous S) continuous_const
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset hc ?_
  intro p hp
  have hb := F_bound H hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨hb.1, hb.2⟩⟩

lemma zero_mem_F (H : Hyp n α) : ((0 : ℝ), (0 : ℝ)) ∈ F n α := by
  refine ⟨le_rfl, le_rfl, fun S hS => ?_⟩
  simp only [h, zero_mul, max_self, sum_const_zero, g]
  linarith [prod_le_one H hS]

lemma exists_max (H : Hyp n α) (M : ℝ) : ∃ p ∈ F n α, IsMaxOn (obj M) (F n α) p :=
  (F_compact H).exists_isMaxOn ⟨_, zero_mem_F H⟩ (by unfold obj; fun_prop)

lemma v_eq {M : ℝ} {p : ℝ × ℝ} (hp : p ∈ F n α) (hmax : IsMaxOn (obj M) (F n α) p) :
    v n α M = obj M p := by
  refine IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmax hq

lemma le_v (H : Hyp n α) (M : ℝ) {q : ℝ × ℝ} (hq : q ∈ F n α) : obj M q ≤ v n α M := by
  obtain ⟨p, hp, hmax⟩ := exists_max H M
  rw [v_eq hp hmax]
  exact hmax hq

/-- `v` is 1-Lipschitz, hence continuous. -/
lemma v_lipschitz (H : Hyp n α) : LipschitzWith 1 (v n α) := by
  refine LipschitzWith.of_le_add_mul 1 fun M M' => ?_
  obtain ⟨p, hp, hmax⟩ := exists_max H M
  rw [v_eq hp hmax]
  have h1 := le_v H M' hp
  have hb := F_bound H hp
  have h0 := hp.1
  unfold obj at *
  have : (M - M') * p.1 ≤ dist M M' * 1 := by
    rw [Real.dist_eq]
    calc (M - M') * p.1 ≤ |M - M'| * p.1 := by gcongr; exact le_abs_self _
      _ ≤ |M - M'| * 1 := by gcongr; exact hb.1
  simp only [NNReal.coe_one, one_mul] at *
  linarith

/-! ### The key lemma -/

/-- The derivative of `h S` along `(1, -m)` at `(s,u)`. -/
noncomputable def D (S : Finset ℕ) (s u m : ℝ) : ℝ := ∑ i ∈ S, if u ≤ s * c α i then c α i else -m

/-- Near `0⁺`, `h S` moves linearly along `(1,-m)`. -/
lemma h_eventually (H : Hyp n α) {S : Finset ℕ} (hS : S ⊆ range n) {s u m : ℝ} (hm : 0 < m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), h α S (s + ε, u - m * ε) = h α S (s, u) + ε * D (α := α) S s u m := by
  have hterm : ∀ i ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      max ((s + ε) * c α i) (u - m * ε) =
        max (s * c α i) u + ε * (if u ≤ s * c α i then c α i else -m) := by
    intro i hi
    have hc := c_pos H (mem_range.1 (hS hi))
    by_cases hA : u ≤ s * c α i
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [hA, ite_true, max_eq_left hA]
      rw [max_eq_left (by nlinarith)]
      ring
    · push Not at hA
      have hcont : Tendsto (fun ε : ℝ => (s + ε) * c α i - (u - m * ε)) (𝓝[>] 0)
          (𝓝 (s * c α i - u)) := by
        have : Continuous (fun ε : ℝ => (s + ε) * c α i - (u - m * ε)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hcont.eventually (gt_mem_nhds (by linarith : s * c α i - u < 0))] with ε hε
      simp only [show ¬ u ≤ s * c α i from not_le.2 hA, ite_false, max_eq_right hA.le]
      rw [max_eq_right (by linarith)]
      ring
  filter_upwards [(eventually_all_finset S).2 hterm] with ε hε
  simp only [h, D, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl hε

/-- One-element marginals of `g` at a tight set. -/
lemma tight_mem (H : Hyp n α) {S : Finset ℕ} (hS : S ⊆ range n) {p : ℝ × ℝ} (hp : p ∈ F n α)
    (ht : h α S p = g α S) {j : ℕ} (hj : j ∈ S) :
    (∏ i ∈ S, α i) * c α j ≤ max (p.1 * c α j) p.2 := by
  have hjn := mem_range.1 (hS hj)
  have he := hp.2.2 (S.erase j) ((erase_subset _ _).trans hS)
  have hsplit : h α S p = max (p.1 * c α j) p.2 + h α (S.erase j) p := by
    unfold h; rw [← add_sum_erase _ _ hj]
  have hprod : ∏ i ∈ S, α i = α j * ∏ i ∈ S.erase j, α i := (mul_prod_erase _ _ hj).symm
  have hcj : (∏ i ∈ S, α i) * c α j = (∏ i ∈ S.erase j, α i) * (1 - α j) := by
    rw [hprod]; unfold c; field_simp [(H.pos j hjn).ne']
  unfold g at ht he
  rw [hcj]
  rw [hprod] at ht
  nlinarith

lemma tight_not_mem (H : Hyp n α) {S : Finset ℕ} (hS : S ⊆ range n) {p : ℝ × ℝ} (hp : p ∈ F n α)
    (ht : h α S p = g α S) {i : ℕ} (hi : i < n) (hiS : i ∉ S) :
    max (p.1 * c α i) p.2 ≤ (∏ j ∈ S, α j) * (1 - α i) := by
  have he := hp.2.2 (insert i S) (insert_subset (mem_range.2 hi) hS)
  unfold h g at he ht
  rw [sum_insert hiS, prod_insert hiS] at he
  nlinarith

/-- At a tight set, the derivative along `(1,-m)` is non-positive when `(s,u)` is steep. -/
lemma D_nonpos (H : Hyp n α) {k : ℕ} (hk : k < n) {S : Finset ℕ} (hS : S ⊆ range n) {s u m : ℝ}
    (hp : (s, u) ∈ F n α) (ht : h α S (s, u) = g α S) (hsteep : c α k * s < u) (hm : 0 < m)
    (hmL : P α k < m * ((n : ℝ) - k)) : D (α := α) S s u m ≤ 0 := by
  classical
  unfold D
  rw [sum_ite, sum_const, nsmul_eq_mul]
  set A := S.filter (fun i => u ≤ s * c α i) with hA
  set B := S.filter (fun i => ¬ u ≤ s * c α i) with hB
  rcases A.eq_empty_or_nonempty with hAe | ⟨j, hj⟩
  · rw [hAe, sum_empty]
    have := Nat.cast_nonneg (α := ℝ) B.card
    nlinarith
  have hjS : j ∈ S := (mem_filter.1 hj).1
  have hjA : u ≤ s * c α j := (mem_filter.1 hj).2
  have hjn := mem_range.1 (hS hjS)
  set π := ∏ i ∈ S, α i with hπ
  have hπpos : 0 < π := prod_pos H hS
  have hcj := c_pos H hjn
  have hck := c_pos H hk
  have hπs : π ≤ s := by
    have := tight_mem H hS hp ht hjS
    simp only at this
    rw [max_eq_left hjA] at this
    nlinarith
  have hs : 0 < s := lt_of_lt_of_le hπpos hπs
  -- the `A` part sits inside `range k`
  have hAsub : A ⊆ range k := by
    intro i hi
    have hiS := (mem_filter.1 hi).1
    have hiA := (mem_filter.1 hi).2
    have hin := mem_range.1 (hS hiS)
    rw [Finset.mem_range]
    by_contra hki
    push Not at hki
    have := c_anti H hki hin
    nlinarith
  have hAsum : ∑ i ∈ A, c α i ≤ P α k :=
    sum_le_sum_of_subset_of_nonneg hAsub fun i hi _ => (c_pos H (lt_of_lt_of_le (mem_range.1 hi) hk.le)).le
  -- every question `k, …, n-1` is in `S` and in the `B` part
  have hBsup : Finset.Ico k n ⊆ B := by
    intro i hi
    obtain ⟨hki, hin⟩ := Finset.mem_Ico.1 hi
    have hcik := c_anti H hki hin
    have hiS : i ∈ S := by
      by_contra hiS
      have h1 := tight_not_mem H hS hp ht hin hiS
      simp only at h1
      have h2 : u ≤ π * (1 - α i) := le_trans (le_max_right _ _) h1
      have h3 : c α k * π ≤ c α k * s := mul_le_mul_of_nonneg_left hπs hck.le
      have h4 : 1 - α i ≤ 1 - α k := by linarith [H.mono k i hki hin]
      have h5 := c_ge H hk
      nlinarith
    refine mem_filter.2 ⟨hiS, ?_⟩
    have : s * c α i ≤ s * c α k := mul_le_mul_of_nonneg_left hcik hs.le
    linarith
  have hcard : ((n : ℝ) - k) ≤ B.card := by
    have := card_le_card hBsup
    rw [Nat.card_Ico] at this
    have : ((n - k : ℕ) : ℝ) ≤ B.card := by exact_mod_cast this
    rwa [Nat.cast_sub hk.le] at this
  nlinarith

/-- **Key lemma.** If `P k < M (n-k)`, every maximiser `(s,u)` of `M s + u` over `F` has `u ≤ c_k s`. -/
theorem key (H : Hyp n α) {k : ℕ} (hk : k < n) {M : ℝ} (hL : P α k < M * ((n : ℝ) - k))
    {p : ℝ × ℝ} (hp : p ∈ F n α) (hmax : IsMaxOn (obj M) (F n α) p) : p.2 ≤ c α k * p.1 := by
  by_contra hsteep
  push Not at hsteep
  obtain ⟨s, u⟩ := p
  simp only at hsteep
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have hP0 := P_nonneg H hk.le
  have hck := c_pos H hk
  have hs0 : 0 ≤ s := hp.1
  have hu : 0 < u := lt_of_le_of_lt (mul_nonneg hck.le hs0) hsteep
  set m := (P α k / ((n : ℝ) - k) + M) / 2 with hm_def
  have hPk : P α k / ((n : ℝ) - k) < M := by rwa [div_lt_iff₀ hnk]
  have hmM : m < M := by rw [hm_def]; linarith
  have hmL : P α k < m * ((n : ℝ) - k) := by
    have : P α k / ((n : ℝ) - k) < m := by rw [hm_def]; linarith
    rwa [div_lt_iff₀ hnk] at this
  have hm : 0 < m := by
    have : 0 ≤ P α k / ((n : ℝ) - k) := div_nonneg hP0 hnk.le
    rw [hm_def]; linarith
  -- each constraint survives the move along `(1, -m)` for small `ε > 0`
  have hcons : ∀ S ∈ (range n).powerset, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      h α S (s + ε, u - m * ε) ≤ g α S := by
    intro S hS
    have hS' : S ⊆ range n := mem_powerset.1 hS
    have hle := hp.2.2 S hS'
    rcases eq_or_lt_of_le hle with ht | hlt
    · have hD := D_nonpos H hk hS' hp ht hsteep hm hmL
      filter_upwards [h_eventually H hS' hm, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
      rw [hε, ht]
      nlinarith
    · have hT : Tendsto (fun ε : ℝ => ε * D (α := α) S s u m) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous (fun ε : ℝ => ε * D (α := α) S s u m) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [h_eventually H hS' hm,
        hT.eventually (gt_mem_nhds (show (0 : ℝ) < g α S - h α S (s, u) by linarith))] with ε hε hsmall
      rw [hε]
      linarith
  have hU : Tendsto (fun ε : ℝ => u - m * ε) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous (fun ε : ℝ => u - m * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  obtain ⟨ε, hall, hpos, hu'⟩ := (((eventually_all_finset _).2 hcons).and
    (hpos_ev.and (hU.eventually (lt_mem_nhds hu)))).exists
  have hmem : (s + ε, u - m * ε) ∈ F n α := by
    refine ⟨by simp only; linarith [show (0 : ℝ) < ε from hpos], by simp only; linarith, ?_⟩
    intro S hS
    exact hall S (mem_powerset.2 hS)
  have h2 : obj M (s + ε, u - m * ε) ≤ obj M (s, u) := hmax hmem
  simp only [obj] at h2
  have hε : (0 : ℝ) < ε := hpos
  nlinarith [mul_pos (sub_pos.2 hmM) hε]

/-! ### The bigger polygon `G` and the bound of Theorem 4 -/

/-- Each term of `h` is at least either branch of its maximum, so `h_V ≥ P k s + (n-k) u`. -/
lemma h_ge {k : ℕ} (hk : k ≤ n) (s u : ℝ) :
    P α k * s + ((n : ℝ) - k) * u ≤ h α (range n) (s, u) := by
  unfold h P
  rw [← sum_range_add_sum_Ico _ hk]
  have h1 : ∑ i ∈ range k, c α i * s ≤ ∑ i ∈ range k, max (s * c α i) u :=
    sum_le_sum fun i _ => by rw [mul_comm]; exact le_max_left _ _
  have h2 : ∑ _i ∈ Finset.Ico k n, u ≤ ∑ i ∈ Finset.Ico k n, max (s * c α i) u :=
    sum_le_sum fun i _ => le_max_right _ _
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk] at h2
  rw [← sum_mul] at h1
  simp only
  linarith

/-- The value of `h_V` at the corner `t (1, c_k)`. -/
lemma h_corner (H : Hyp n α) {k : ℕ} (hk : k < n) {t : ℝ} (ht : 0 ≤ t) :
    h α (range n) (t, t * c α k) = t * (P α k + ((n : ℝ) - k) * c α k) := by
  unfold h P
  rw [← sum_range_add_sum_Ico _ hk.le]
  have h1 : ∑ i ∈ range k, max ((t, t * c α k).1 * c α i) (t, t * c α k).2 = ∑ i ∈ range k, t * c α i := by
    refine sum_congr rfl fun i hi => ?_
    have := c_anti H (mem_range.1 hi).le hk
    simp only
    exact max_eq_left (mul_le_mul_of_nonneg_left this ht)
  have h2 : ∑ i ∈ Finset.Ico k n, max ((t, t * c α k).1 * c α i) (t, t * c α k).2 =
      ∑ _i ∈ Finset.Ico k n, t * c α k := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hki, hin⟩ := Finset.mem_Ico.1 hi
    have := c_anti H hki hin
    simp only
    exact max_eq_right (mul_le_mul_of_nonneg_left this ht)
  rw [h1, h2, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk.le, ← mul_sum]
  ring

lemma den_pos (H : Hyp n α) {k : ℕ} (hk : k < n) : 0 < P α k + ((n : ℝ) - k) * c α k := by
  have : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  nlinarith [P_nonneg H hk.le, c_pos H hk]

lemma σ_pos (H : Hyp n α) {k : ℕ} (hk : k < n) : 0 < σ n α k :=
  div_pos (f_pos H) (den_pos H hk)

/-- `G`'s support function: if `L_k ≤ M ≤ R_k`, no point of `G` beats the corner `Q_k`. -/
lemma supp_le (H : Hyp n α) {k : ℕ} (hk : k < n) {M : ℝ} (hL : P α k ≤ M * ((n : ℝ) - k))
    (hR : M * ((n : ℝ) - k - 1) ≤ P α (k + 1)) {s u : ℝ} (hG : h α (range n) (s, u) ≤ f n α) :
    M * s + u ≤ line n α k M := by
  have hX := h_ge (α := α) hk.le s u
  have hY := h_ge (α := α) (Nat.succ_le_of_lt hk) s u
  push_cast at hY
  rw [P_succ] at hY hR
  have hD := den_pos H hk
  have hck := c_pos H hk
  set D := P α k + ((n : ℝ) - k) * c α k with hD_def
  set t := (M + c α k) / D with ht_def
  have htD : t * D = M + c α k := by rw [ht_def]; exact div_mul_cancel₀ _ hD.ne'
  have ha : 0 ≤ 1 - t * ((n : ℝ) - k - 1) := by
    have : t * ((n : ℝ) - k - 1) ≤ 1 := by
      rw [ht_def, div_mul_eq_mul_div, div_le_one hD]; nlinarith
    linarith
  have hb : 0 ≤ t * ((n : ℝ) - k) - 1 := by
    have : 1 ≤ t * ((n : ℝ) - k) := by
      rw [ht_def, div_mul_eq_mul_div, le_div_iff₀ hD]; nlinarith
    linarith
  have hline : line n α k M = t * f n α := by
    unfold line σ; rw [ht_def]; ring
  rw [hline]
  have e : M * s + u = (1 - t * ((n : ℝ) - k - 1)) * (P α k * s + ((n : ℝ) - k) * u) +
      (t * ((n : ℝ) - k) - 1) * ((P α k + c α k) * s + ((n : ℝ) - (k + 1)) * u) := by
    linear_combination (-s) * htD
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hX.trans hG) ha
  have h2 := mul_le_mul_of_nonneg_left (hY.trans hG) hb
  nlinarith

/-- The corners are in `G`, so each line `σ_j (M + c_j)` is at most the line of a corner satisfying the
interval conditions. -/
lemma line_le (H : Hyp n α) {k j : ℕ} (hk : k < n) (hj : j < n) {M : ℝ}
    (hL : P α k ≤ M * ((n : ℝ) - k)) (hR : M * ((n : ℝ) - k - 1) ≤ P α (k + 1)) :
    line n α j M ≤ line n α k M := by
  have hσ := σ_pos H hj
  have hc := h_corner H hj hσ.le
  have hG : h α (range n) (σ n α j, σ n α j * c α j) ≤ f n α := by
    rw [hc]; unfold σ; rw [div_mul_cancel₀ _ (den_pos H hj).ne']
  have := supp_le H hk hL hR hG
  unfold line at this ⊢
  linarith

/-! ### Theorem 4 of the source, written literally -/

section Literal
variable (n α)

/-- Main-prize weights `a_i = M α_i / (1 - α_i)` (with `C = 1`). -/
noncomputable def a (M : ℝ) (i : ℕ) : ℝ := M * α i / (1 - α i)

/-- Consolation weights `b_i = C = 1`. -/
def b (_i : ℕ) : ℝ := 1

/-- The condition defining `k` in Theorem 4 (0-indexed): `∑_{i>ℓ} 1/b_i ≤ ∑_{i≤ℓ} 1/a_i`. -/
def KCond (M : ℝ) (ℓ : ℕ) : Prop :=
  ∑ i ∈ Finset.Ico (ℓ + 1) n, 1 / b i ≤ ∑ i ∈ range (ℓ + 1), 1 / a α M i

/-- `k` is the least `ℓ` satisfying the condition. -/
noncomputable def kIdx (M : ℝ) : ℕ := sInf {ℓ | ℓ < n ∧ KCond n α M ℓ}

/-- `λ_k = (a_k + b_k)/(a_k ∑_{i≤k} 1/a_i + b_k ∑_{i>k} 1/b_i)`. -/
noncomputable def lam (M : ℝ) : ℝ :=
  (a α M (kIdx n α M) + b (kIdx n α M)) /
    (a α M (kIdx n α M) * ∑ i ∈ range (kIdx n α M + 1), 1 / a α M i +
      b (kIdx n α M) * ∑ i ∈ Finset.Ico (kIdx n α M + 1) n, 1 / b i)

/-- The bound `v_k = λ_k f` of Theorem 4. -/
noncomputable def vk (M : ℝ) : ℝ := lam n α M * f n α

end Literal

lemma inv_a (H : Hyp n α) {M : ℝ} (hM : 0 < M) {i : ℕ} (hi : i < n) : 1 / a α M i = c α i / M := by
  have := H.pos i hi
  have := H.lt_one i hi
  unfold a c
  field_simp

lemma sum_inv_a (H : Hyp n α) {M : ℝ} (hM : 0 < M) {ℓ : ℕ} (hℓ : ℓ < n) :
    ∑ i ∈ range (ℓ + 1), 1 / a α M i = P α (ℓ + 1) / M := by
  unfold P
  rw [sum_div]
  exact sum_congr rfl fun i hi => inv_a H hM (lt_of_lt_of_le (mem_range.1 hi) hℓ)

lemma sum_inv_b {ℓ : ℕ} (hℓ : ℓ < n) : ∑ i ∈ Finset.Ico (ℓ + 1) n, 1 / b i = (n : ℝ) - ℓ - 1 := by
  simp only [b, div_one, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hℓ]
  push_cast
  ring

lemma kcond_iff (H : Hyp n α) {M : ℝ} (hM : 0 < M) {ℓ : ℕ} (hℓ : ℓ < n) :
    KCond n α M ℓ ↔ M * ((n : ℝ) - ℓ - 1) ≤ P α (ℓ + 1) := by
  unfold KCond
  rw [sum_inv_b hℓ, sum_inv_a H hM hℓ, le_div_iff₀ hM, mul_comm]

lemma kIdx_spec (H : Hyp n α) {M : ℝ} (hM : 0 < M) :
    kIdx n α M < n ∧ M * ((n : ℝ) - kIdx n α M - 1) ≤ P α (kIdx n α M + 1) ∧
      P α (kIdx n α M) < M * ((n : ℝ) - kIdx n α M) := by
  have hne : {ℓ | ℓ < n ∧ KCond n α M ℓ}.Nonempty := by
    refine ⟨n - 1, Nat.sub_lt H.n_pos one_pos, (kcond_iff H hM (Nat.sub_lt H.n_pos one_pos)).2 ?_⟩
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 H.n_pos.ne')]; simp
    rw [this]
    simp only [sub_sub_cancel, sub_self, mul_zero]
    have := H.n_pos
    exact P_nonneg H (by omega)
  have hkdef : kIdx n α M = sInf {ℓ | ℓ < n ∧ KCond n α M ℓ} := rfl
  obtain ⟨hlt, hc⟩ := Nat.sInf_mem hne
  rw [← hkdef] at hlt hc
  refine ⟨hlt, (kcond_iff H hM hlt).1 hc, ?_⟩
  rcases Nat.eq_zero_or_pos (kIdx n α M) with h0 | hpos
  · rw [h0]
    simp only [P, range_zero, sum_empty, CharP.cast_eq_zero, sub_zero]
    exact mul_pos hM (by exact_mod_cast H.n_pos)
  · have hmin : kIdx n α M - 1 ∉ {ℓ | ℓ < n ∧ KCond n α M ℓ} :=
      Nat.notMem_of_lt_sInf (by rw [← hkdef]; omega)
    have hk1 : kIdx n α M - 1 < n := by omega
    have hnot : ¬ KCond n α M (kIdx n α M - 1) := fun h => hmin ⟨hk1, h⟩
    rw [kcond_iff H hM hk1, Nat.sub_add_cancel hpos] at hnot
    push Not at hnot
    have hcast : ((kIdx n α M - 1 : ℕ) : ℝ) = (kIdx n α M : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [hcast] at hnot
    linarith

/-- Theorem 4's bound is the corner line of its own `k`. -/
lemma vk_eq_line_kIdx (H : Hyp n α) {M : ℝ} (hM : 0 < M) : vk n α M = line n α (kIdx n α M) M := by
  obtain ⟨hk, -, -⟩ := kIdx_spec H hM
  set k := kIdx n α M
  have hck := c_pos H hk
  unfold vk lam line σ
  rw [sum_inv_a H hM hk, sum_inv_b hk]
  have ha : a α M k = M / c α k := by
    have := H.pos k hk; have := H.lt_one k hk
    unfold a c; field_simp
  rw [ha, P_succ]
  simp only [b]
  have hD := den_pos H hk
  field_simp
  ring

/-- **`vk` is the support function of `G`:** the largest corner line. -/
theorem vk_eq_line (H : Hyp n α) {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : k < n)
    (hL : P α k ≤ M * ((n : ℝ) - k)) (hR : M * ((n : ℝ) - k - 1) ≤ P α (k + 1)) :
    vk n α M = line n α k M := by
  obtain ⟨hk', hR', hL'⟩ := kIdx_spec H hM
  rw [vk_eq_line_kIdx H hM]
  exact le_antisymm (line_le H hk hk' hL hR) (line_le H hk' hk hL'.le hR')

lemma line_le_vk (H : Hyp n α) {M : ℝ} (hM : 0 < M) {j : ℕ} (hj : j < n) : line n α j M ≤ vk n α M := by
  obtain ⟨hk', hR', hL'⟩ := kIdx_spec H hM
  rw [vk_eq_line_kIdx H hM]
  exact line_le H hk' hj hL'.le hR'

/-- `vk = max_j σ_j (M + c_j)`. -/
theorem vk_eq_W (H : Hyp n α) {M : ℝ} (hM : 0 < M) :
    vk n α M = (range n).sup' (nonempty_range_iff.2 H.n_pos.ne') (fun j => line n α j M) := by
  obtain ⟨hk', -, -⟩ := kIdx_spec H hM
  refine le_antisymm ?_ (sup'_le _ _ fun j hj => line_le_vk H hM (mem_range.1 hj))
  rw [vk_eq_line_kIdx H hM]
  exact le_sup' (fun j => line n α j M) (mem_range.2 hk')

lemma vk_pos (H : Hyp n α) {M : ℝ} (hM : 0 < M) : 0 < vk n α M := by
  obtain ⟨hk', -, -⟩ := kIdx_spec H hM
  rw [vk_eq_line_kIdx H hM]
  exact mul_pos (σ_pos H hk') (by linarith [c_pos H hk'])

/-- Theorem 4's bound, in planar form: `v ≤ v_k`. -/
theorem v_le_vk (H : Hyp n α) {M : ℝ} (hM : 0 < M) : v n α M ≤ vk n α M := by
  obtain ⟨hk', hR', hL'⟩ := kIdx_spec H hM
  obtain ⟨p, hp, hmax⟩ := exists_max H M
  rw [v_eq hp hmax, vk_eq_line_kIdx H hM]
  have hG := hp.2.2 (range n) subset_rfl
  exact supp_le H hk' hL'.le hR' hG

/-! ### Monotonicity -/

lemma ratio_continuousOn (H : Hyp n α) : ContinuousOn (fun M => v n α M / vk n α M) (Set.Ioi 0) := by
  have hv : Continuous (v n α) := (v_lipschitz H).continuous
  have hW : Continuous (fun M => (range n).sup' (nonempty_range_iff.2 H.n_pos.ne') (fun j => line n α j M)) := by
    apply Continuous.finset_sup'_apply
    intro j _
    unfold line; fun_prop
  have hvk : ContinuousOn (vk n α) (Set.Ioi 0) :=
    hW.continuousOn.congr fun M hM => vk_eq_W H hM
  exact hv.continuousOn.div hvk fun M hM => (vk_pos H hM).ne'

/-- The chord step on one interval. -/
lemma ratio_le_of_interior (H : Hyp n α) {k : ℕ} (hk : k < n) {M M' : ℝ} (hM : 0 < M) (hMM : M ≤ M')
    (hL : P α k < M * ((n : ℝ) - k)) (hR : M' * ((n : ℝ) - k - 1) ≤ P α (k + 1)) :
    v n α M / vk n α M ≤ v n α M' / vk n α M' := by
  have hM' : 0 < M' := lt_of_lt_of_le hM hMM
  have hnk1 : (0 : ℝ) ≤ (n : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  have hnk : (0 : ℝ) ≤ (n : ℝ) - k := by linarith
  obtain ⟨p, hp, hmax⟩ := exists_max H M
  have hflat := key H hk hL hp hmax
  have hv := v_eq hp hmax
  have hv' := le_v H M' hp
  rw [vk_eq_line H hM hk hL.le (le_trans (mul_le_mul_of_nonneg_right hMM hnk1) hR),
    vk_eq_line H hM' hk (le_trans hL.le (mul_le_mul_of_nonneg_right hMM hnk)) hR]
  have hσ := σ_pos H hk
  have hck := c_pos H hk
  have hs := hp.1
  unfold line obj at *
  rw [hv, div_le_div_iff₀ (by positivity) (by positivity)]
  have key2 : (M * p.1 + p.2) * (M' + c α k) ≤ (M' * p.1 + p.2) * (M + c α k) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hMM) (sub_nonneg.2 hflat)]
  have h3 : (M' * p.1 + p.2) * (M + c α k) ≤ v n α M' * (M + c α k) :=
    mul_le_mul_of_nonneg_right hv' (by linarith)
  nlinarith

variable (n α) in
/-- The interval `I_k = {M > 0 : P_k ≤ M (n-k), M (n-k-1) ≤ P_{k+1}}`. -/
def I (k : ℕ) : Set ℝ := {M | 0 < M ∧ P α k ≤ M * ((n : ℝ) - k) ∧ M * ((n : ℝ) - k - 1) ≤ P α (k + 1)}

lemma mono_I (H : Hyp n α) {k : ℕ} (hk : k < n) :
    MonotoneOn (fun M => v n α M / vk n α M) (I n α k) := by
  rintro M ⟨hM, hL, -⟩ M' ⟨hM', -, hR'⟩ hMM
  have hnk1 : (0 : ℝ) ≤ (n : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  rcases lt_or_eq_of_le hL with hL | hL
  · exact ratio_le_of_interior H hk hM hMM hL hR'
  rcases eq_or_lt_of_le hMM with rfl | hlt
  · exact le_rfl
  -- left endpoint: pass to the limit from the right
  have hcont := (ratio_continuousOn H).continuousAt (Ioi_mem_nhds hM)
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi M))) ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with x ⟨hx1, hx2⟩
  have hnk : (0 : ℝ) < (n : ℝ) - k := by linarith
  exact ratio_le_of_interior H hk (hM.trans hx1) hx2.le (by rw [hL]; exact mul_lt_mul_of_pos_right hx1 hnk) hR'

variable (n α) in
/-- `S_k = (0, R_k]`. -/
def Sk (k : ℕ) : Set ℝ := {M | 0 < M ∧ M * ((n : ℝ) - k - 1) ≤ P α (k + 1)}

lemma mono_S (H : Hyp n α) : ∀ k, k < n → MonotoneOn (fun M => v n α M / vk n α M) (Sk n α k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine (mono_I H hk).mono fun M ⟨hM, hR⟩ => ⟨hM, ?_, hR⟩
    simp only [P, range_zero, sum_empty, CharP.cast_eq_zero, sub_zero]
    exact mul_nonneg hM.le (Nat.cast_nonneg n)
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    have hnk : (0 : ℝ) < (n : ℝ) - k - 1 := by
      have : (k : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hk
      linarith
    have hP1 : 0 < P α (k + 1) := by
      rw [P_succ]; linarith [P_nonneg H hk'.le, c_pos H hk']
    set R := P α (k + 1) / ((n : ℝ) - k - 1) with hR_def
    have hRpos : 0 < R := div_pos hP1 hnk
    have hRe : R * ((n : ℝ) - k - 1) = P α (k + 1) := by rw [hR_def]; field_simp
    have hunion : Sk n α (k + 1) = Sk n α k ∪ I n α (k + 1) := by
      ext M
      simp only [Sk, I, Set.mem_union, Set.mem_ofPred_eq]
      push_cast
      constructor
      · rintro ⟨hM, h2⟩
        by_cases h : M * ((n : ℝ) - k - 1) ≤ P α (k + 1)
        · exact Or.inl ⟨hM, h⟩
        · push Not at h
          refine Or.inr ⟨hM, ?_, ?_⟩ <;> nlinarith
      · rintro (⟨hM, h⟩ | ⟨hM, -, h⟩)
        · refine ⟨hM, ?_⟩
          rw [P_succ (k + 1)]
          nlinarith [c_pos H hk]
        · exact ⟨hM, by linarith⟩
    rw [hunion]
    refine (ih hk').union_right (mono_I H hk) (c := R) ⟨⟨hRpos, by rw [hRe]⟩, ?_⟩ ⟨⟨hRpos, ?_, ?_⟩, ?_⟩
    · rintro M ⟨hM, h⟩
      rw [hR_def, le_div_iff₀ hnk]; exact h
    · push_cast; linarith
    · push_cast
      rw [P_succ (k + 1)]
      nlinarith [c_pos H hk]
    · rintro M ⟨hM, h, -⟩
      push_cast at h
      rw [hR_def, div_le_iff₀ hnk]; linarith

/-- **The conjecture of Yao, Lidbetter and Baykal-Gürsoy:** `v / v_k` is non-decreasing in `M > 0`. -/
theorem ratio_monotone (H : Hyp n α) : MonotoneOn (fun M => v n α M / vk n α M) (Set.Ioi 0) := by
  have hn1 : n - 1 < n := Nat.sub_lt H.n_pos one_pos
  refine (mono_S H (n - 1) hn1).mono fun M hM => ⟨hM, ?_⟩
  have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 H.n_pos.ne')]; simp
  rw [this]
  simp only [sub_sub_cancel, sub_self, mul_zero]
  have := H.n_pos
  exact P_nonneg H (by omega)

end QuizShowRatio
