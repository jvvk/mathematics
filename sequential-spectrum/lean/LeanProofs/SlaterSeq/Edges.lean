/-
The random edges: one uniformly random pair in each row. Successful labellings, and Lemma 4.2: with high
probability every successful labelling has small error.
-/
import LeanProofs.SlaterSeq.Near
import LeanProofs.SlaterSeq.Swap

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- An outcome: one pair for each random slot. -/
abbrev Outcome (X Y H : Finset ℤ) (N : ℤ) : Type := ∀ d : slots H N, row X Y d

/-- `f` is successful for `k`: numbers of vertices and lengths of random edges are distinct and lie in
`[k, k + 2 N - 2]`. -/
structure Success (X Y H : Finset ℤ) (N : ℤ) (f : ℤ → ℤ) (k : ℤ) (ω : Outcome X Y H N) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ 2 * N
  inj : Set.InjOn f (X ∪ Y : Finset ℤ)
  range : ∀ z ∈ X ∪ Y, k ≤ f z ∧ f z ≤ k + 2 * N - 2
  injE : Function.Injective fun d ↦ len f (ω d)
  rangeE : ∀ d, k ≤ len f (ω d) ∧ len f (ω d) ≤ k + 2 * N - 2
  ne : ∀ d, ∀ z ∈ X ∪ Y, len f (ω d) ≠ f z

/-- Logarithms are eventually small against `q`. -/
lemma log_small (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → K * Real.log (1000 * (q : ℝ) ^ 20) ≤ δ * q := by
  have h1 : Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ) / q) Filter.atTop (nhds 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact this
  have h2 : Filter.Tendsto (fun q : ℕ ↦ |K| * Real.log 1000 / (q : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := ((h1.const_mul (|K| * 20)).add h2)
  simp only [mul_zero, add_zero] at h3
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 ((h3.eventually_lt_const hδ).and
    (Filter.eventually_ge_atTop 1))
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨h4, h5⟩ := hq₀ q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast h5
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast h5
  have h6 : |K| * 20 * (Real.log (q : ℝ) / q) + |K| * Real.log 1000 / q =
      |K| * (Real.log 1000 + 20 * Real.log q) / q := by ring
  rw [h6, div_lt_iff₀ hq0] at h4
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have h7 : 0 ≤ Real.log 1000 + 20 * Real.log q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1000 by norm_num)
    have := Real.log_nonneg hq1
    positivity
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) h7).trans h4.le

/-- The labellings of `X ∪ Y` with numbers in `[1, 4 N]`, extended by `0`. -/
noncomputable def labs (X Y : Finset ℤ) (N : ℤ) : Finset (ℤ → ℤ) :=
  (univ : Finset (↥(X ∪ Y) → ↥(Icc 1 (4 * N)))).image
    fun φ z ↦ if h : z ∈ X ∪ Y then (φ ⟨z, h⟩ : ℤ) else 0

lemma card_labs_le (X Y : Finset ℤ) {N : ℤ} (hN : 0 ≤ N) :
    (#(labs X Y N) : ℝ) ≤ (4 * (N : ℝ)) ^ (#X + #Y) := by
  refine (Nat.cast_le.2 card_image_le).trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Int.card_Icc]
  push_cast
  have h1 : (((4 * N + 1 - 1).toNat : ℕ) : ℝ) = 4 * N := by
    rw [add_sub_cancel_right]
    have : (((4 * N).toNat : ℕ) : ℤ) = 4 * N := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [h1]
  rcases eq_or_lt_of_le hN with h0 | h0
  · subst h0
    rcases Nat.eq_zero_or_pos (#(X ∪ Y)) with h2 | h2
    · have hX : #X = 0 := Nat.le_zero.1 (h2 ▸ card_le_card subset_union_left)
      have hY : #Y = 0 := Nat.le_zero.1 (h2 ▸ card_le_card subset_union_right)
      simp [h2, hX, hY]
    · rw [Int.cast_zero, mul_zero, zero_pow (by omega)]; positivity
  · have : (1 : ℝ) ≤ N := by exact_mod_cast h0
    exact pow_le_pow_right₀ (by linarith) (card_union_le _ _)

/-- `f` with the values outside `X ∪ Y` replaced by `0`. -/
noncomputable def cut (X Y : Finset ℤ) (f : ℤ → ℤ) : ℤ → ℤ := fun z ↦ if z ∈ X ∪ Y then f z else 0

lemma cut_eq {f : ℤ → ℤ} {z : ℤ} (hz : z ∈ X ∪ Y) : cut X Y f z = f z := if_pos hz

lemma len_cut {f : ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ X ×ˢ Y) : len (cut X Y f) z = len f z := by
  obtain ⟨h1, h2⟩ := mem_product.1 hz
  rw [len, len, cut_eq (mem_union_left _ h1), cut_eq (mem_union_right _ h2)]

lemma Success.cut {f : ℤ → ℤ} {k : ℤ} {ω : Outcome X Y H N} (h : Success X Y H N f k ω) :
    Success X Y H N (cut X Y f) k ω := by
  have hl : ∀ d, len (SlaterSeq.cut X Y f) (ω d) = len f (ω d) := fun d ↦
    len_cut (mem_filter.1 (ω d).2).1
  refine ⟨h.k1, h.k2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz z' hz' he
    rw [cut_eq (mem_coe.1 hz), cut_eq (mem_coe.1 hz')] at he
    exact h.inj hz hz' he
  · intro z hz; rw [cut_eq hz]; exact h.range z hz
  · simpa only [hl] using h.injE
  · intro d; rw [hl]; exact h.rangeE d
  · intro d z hz; rw [hl, cut_eq hz]; exact h.ne d z hz

lemma Success.cut_mem {f : ℤ → ℤ} {k : ℤ} {ω : Outcome X Y H N} (h : Success X Y H N f k ω) :
    SlaterSeq.cut X Y f ∈ labs X Y N := by
  refine mem_image.2 ⟨fun z ↦ ⟨f z, mem_Icc.2 ?_⟩, mem_univ _, ?_⟩
  · have h1 := h.range z z.2
    have h2 := h.k1
    have h3 := h.k2
    omega
  · funext z
    simp only [SlaterSeq.cut]
    split_ifs <;> rfl

/-- The swap lemma for the rows, in terms of `err`. -/
lemma card_fills_le (X Y H : Finset ℤ) (N : ℤ) (hne : ∀ d ∈ slots H N, (row X Y d).Nonempty)
    (f : ℤ → ℤ) (W : Finset ℤ) :
    (#{ω : Outcome X Y H N | Fills (fun (d : slots H N) (z : row X Y d) ↦ len f z) W ω} : ℝ) ≤
      Real.exp (-((1 - √2⁻¹) / 2) * err X Y (slots H N) f) *
        Fintype.card (Outcome X Y H N) := by
  have h := swap_lemma (D := slots H N) (R := fun d ↦ row X Y d) (fun d z ↦ len f z) W
    (fun d ↦ 1 - (#(nonmode X Y f d) : ℝ) / #(row X Y d)) ?_
  · refine h.trans (le_of_eq ?_)
    congr 3
    simp only [sub_sub_cancel]
    rw [err, ← sum_coe_sort (slots H N)]
  · intro d b
    have h0 : (0 : ℝ) < #(row X Y d) := by exact_mod_cast card_pos.2 (hne d d.2)
    rw [Fintype.card_coe, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne', le_sub_iff_add_le]
    have h1 : #{z : row X Y d | len f z = b} ≤ #(lev X Y f d b) :=
      card_le_card_of_injOn (fun z ↦ (z : ℤ × ℤ))
        (fun z hz ↦ mem_filter.2 ⟨z.2, (mem_filter.1 hz).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    have h2 := lev_le_mode X Y f d b
    have h3 : #(lev X Y f d (mode X Y f d)) + #(nonmode X Y f d) = #(row X Y d) :=
      card_filter_add_card_filter_not _
    have h4 : #{z : row X Y d | len f z = b} + #(nonmode X Y f d) ≤ #(row X Y d) := by omega
    exact_mod_cast h4

lemma gamma_pos : (0 : ℝ) < (1 - √2⁻¹) / 2 := by
  have : √2⁻¹ < (1 : ℝ) := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  linarith

lemma pow_eq_exp {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- **Lemma 4.2.** The outcomes with a successful labelling of large error are few. -/
theorem large_error {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g : ℤ), Good X Y H U N g q c C →
      (#{ω : Outcome X Y H N | ∃ f k, Success X Y H N f k ω ∧
        (q : ℝ) ^ 19 < err X Y (slots H N) f} : ℝ) ≤
        1 / 10 * Fintype.card (Outcome X Y H N) := by
  set γ : ℝ := (1 - √2⁻¹) / 2 with hγ
  have hγ0 : 0 < γ := gamma_pos
  obtain ⟨q₁, hq₁⟩ := log_small (500 * C) (half_pos hγ0)
  obtain ⟨q₂, hq₂⟩ := exists_nat_ge (20 / γ + 1)
  refine ⟨max q₁ q₂, fun q hq X Y H U N g h ↦ ?_⟩
  have hlog := hq₁ q ((le_max_left _ _).trans hq)
  have hqr : 20 / γ + 1 ≤ q := hq₂.trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have q1 : (1 : ℝ) ≤ q := by have : 0 < 20 / γ := by positivity
                              linarith
  have hq1 : 1 ≤ q := by exact_mod_cast q1
  have hγq : 20 ≤ γ * q := by
    have : 20 / γ ≤ q := by linarith
    rw [div_le_iff₀ hγ0] at this; linarith
  have hN0 : 0 < N := by rw [h.hN]; positivity
  have hNr : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [h.hN]; push_cast; ring
  have hne : ∀ d ∈ slots H N, (row X Y d).Nonempty := fun d hd ↦
    h.row_pos d (mem_sdiff.1 hd).1 (mem_sdiff.1 hd).2
  -- the possible sets of lengths
  let Wset : ℤ × Finset ℤ → Finset ℤ := fun p ↦ Icc p.1 (p.1 + 2 * N - 2) \ p.2
  let I : Finset (ℤ × Finset ℤ) := (Icc 1 (2 * N)).sigma
    (fun k ↦ (Icc k (k + 2 * N - 2)).powersetCard #H) |>.image fun p ↦ (p.1, p.2)
  let 𝓛 := (labs X Y N).filter fun f ↦ (q : ℝ) ^ 19 < err X Y (slots H N) f
  have hcov : ({ω : Outcome X Y H N | ∃ f k, Success X Y H N f k ω ∧
      (q : ℝ) ^ 19 < err X Y (slots H N) f} : Finset _) ⊆
      (𝓛 ×ˢ I).biUnion fun p ↦
        {ω : Outcome X Y H N | Fills (fun (d : slots H N) (z : row X Y d) ↦ len p.1 z) (Wset p.2) ω} := by
    intro ω hω
    obtain ⟨f, k, hs, he⟩ := (mem_filter.1 hω).2
    have hs' := hs.cut
    set W := univ.image fun d ↦ len (SlaterSeq.cut X Y f) (ω d) with hW
    have hWs : W ⊆ Icc k (k + 2 * N - 2) := by
      intro w hw
      obtain ⟨d, -, rfl⟩ := mem_image.1 hw
      exact mem_Icc.2 (hs'.rangeE d)
    have hWc : #W = #(slots H N) := by
      rw [hW, card_image_of_injective _ hs'.injE, card_univ, Fintype.card_coe]
    have hcard : #(Icc k (k + 2 * N - 2) \ W) = #H := by
      rw [card_sdiff_of_subset hWs, hWc, slots, card_sdiff_of_subset h.subH, Int.card_Icc,
        Int.card_Icc]
      have := card_le_card h.subH
      rw [Int.card_Icc] at this
      omega
    refine mem_biUnion.2 ⟨(SlaterSeq.cut X Y f, (k, Icc k (k + 2 * N - 2) \ W)), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_filter.2 ⟨hs.cut_mem, ?_⟩, ?_⟩
      · convert he using 1
        have hl : ∀ d, ∀ z ∈ row X Y d, len (SlaterSeq.cut X Y f) z = len f z := fun d z hz ↦
          len_cut (mem_filter.1 hz).1
        have hlev : ∀ d b, lev X Y (SlaterSeq.cut X Y f) d b = lev X Y f d b := fun d b ↦
          filter_congr fun z hz ↦ by rw [hl d z hz]
        have hm : ∀ d, mode X Y (SlaterSeq.cut X Y f) d = mode X Y f d := by
          intro d
          simp only [mode, hlev]
        refine sum_congr rfl fun d _ ↦ ?_
        congr 3
        exact filter_congr fun z hz ↦ by rw [hl d z hz, hm]
      · exact mem_image.2 ⟨⟨k, _⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨hs.k1, hs.k2⟩,
          mem_powersetCard.2 ⟨sdiff_subset, hcard⟩⟩, rfl⟩
    · refine mem_filter.2 ⟨mem_univ _, hs'.injE, ?_⟩
      simp only [Wset]
      rw [Finset.sdiff_sdiff_eq_self hWs]
  have hI : (#I : ℝ) ≤ (4 * (N : ℝ)) ^ (#H + 1) := by
    refine (Nat.cast_le.2 card_image_le).trans ?_
    rw [card_sigma]
    push_cast
    have h1 : ∀ k ∈ Icc 1 (2 * N), (#((Icc k (k + 2 * N - 2)).powersetCard #H) : ℝ) ≤
        (4 * (N : ℝ)) ^ #H := by
      intro k _
      rw [card_powersetCard, Int.card_Icc]
      refine (Nat.cast_le.2 (Nat.choose_le_pow _ _)).trans ?_
      push_cast
      gcongr
      have : (((k + 2 * N - 2 + 1 - k).toNat : ℕ) : ℤ) ≤ 4 * N := by omega
      exact_mod_cast this
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, pow_succ, mul_comm]
    gcongr
    have : (#(Icc 1 (2 * N)) : ℤ) ≤ 4 * N := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hbound : (#{ω : Outcome X Y H N | ∃ f k, Success X Y H N f k ω ∧
      (q : ℝ) ^ 19 < err X Y (slots H N) f} : ℝ) ≤
      (4 * (N : ℝ)) ^ (#X + #Y) * (4 * (N : ℝ)) ^ (#H + 1) *
        (Real.exp (-γ * (q : ℝ) ^ 19) * Fintype.card (Outcome X Y H N)) := by
    refine (Nat.cast_le.2 ((card_le_card hcov).trans card_biUnion_le)).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (Real.exp (-γ * (q : ℝ) ^ 19) *
      Fintype.card (Outcome X Y H N)) fun p hp ↦ ?_).trans ?_
    · have h2 := (mem_filter.1 (mem_product.1 hp).1).2
      refine (card_fills_le X Y H N hne p.1 (Wset p.2)).trans ?_
      rw [← hγ]
      gcongr ?_ * _
      refine Real.exp_le_exp.2 ?_
      nlinarith
    · rw [nsmul_eq_mul, card_product]
      push_cast
      gcongr
      exact (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (card_labs_le X Y hN0.le)
  refine hbound.trans ?_
  rw [← mul_assoc]
  gcongr
  have h4N : 0 < 4 * (N : ℝ) := by rw [hNr]; positivity
  rw [← pow_add, pow_eq_exp h4N, ← Real.exp_add]
  have e1 : Real.exp (-10) ≤ 1 / 10 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := Real.add_one_le_exp (10 : ℝ); linarith
  refine le_trans (Real.exp_le_exp.2 ?_) e1
  have hq18 : (1 : ℝ) ≤ (q : ℝ) ^ 18 := one_le_pow₀ q1
  have h5 : ((#X + #Y + (#H + 1) : ℕ) : ℝ) ≤ 500 * C * (q : ℝ) ^ 18 := by
    push_cast
    have := h.cardX hq1; have := h.cardY hq1; have := h.cardH
    have : 1 ≤ C * (q : ℝ) ^ 18 := one_le_mul_of_one_le_of_one_le hC hq18
    linarith
  have h6 : Real.log (4 * (N : ℝ)) ≤ Real.log (1000 * (q : ℝ) ^ 20) := by
    refine Real.log_le_log h4N ?_
    rw [hNr]; have : 0 < (q : ℝ) ^ 20 := by positivity
    linarith
  have h7 : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by
    rw [hNr]; have : 1 ≤ (q : ℝ) ^ 20 := one_le_pow₀ q1
    linarith)
  have h8 : ((#X + #Y + (#H + 1) : ℕ) : ℝ) * Real.log (4 * (N : ℝ)) ≤ γ / 2 * (q : ℝ) ^ 19 := by
    calc _ ≤ 500 * C * (q : ℝ) ^ 18 * Real.log (1000 * (q : ℝ) ^ 20) := by gcongr
      _ = 500 * C * Real.log (1000 * (q : ℝ) ^ 20) * (q : ℝ) ^ 18 := by ring
      _ ≤ γ / 2 * q * (q : ℝ) ^ 18 := by gcongr
      _ = _ := by ring
  have h9 : 20 ≤ γ * (q : ℝ) ^ 19 := by
    calc (20 : ℝ) ≤ γ * q := hγq
      _ ≤ _ := by gcongr; exact le_self_pow₀ q1 (by norm_num)
  linarith

end SlaterSeq
