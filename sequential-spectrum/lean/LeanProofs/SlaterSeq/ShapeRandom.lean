/-
Section 5, random part: Lemma 5.1 (few rows deviate) and Proposition 5.2 with high probability.
-/
import LeanProofs.SlaterSeq.Shape

namespace SlaterSeq

open Finset Classical

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]

/-- The number of outcomes with an event in one row. -/
lemma card_coord (i : ι) (P : R i → Prop) :
    (#{ω : ∀ i, R i | P (ω i)} : ℝ) =
      (#{a | P a} : ℝ) / Fintype.card (R i) * Fintype.card (∀ i, R i) := by
  have h := sum_update i fun ω : ∀ i, R i ↦ if P (ω i) then (1 : ℝ) else 0
  simp only [Function.update_self, sum_boole, sum_const, card_univ, nsmul_eq_mul] at h
  have h0 : (0 : ℝ) < Fintype.card (R i) := by exact_mod_cast Fintype.card_pos
  field_simp
  linarith

/-- If the expected number of events is at most `μ`, then more than `μ + t` occur with small
probability. -/
lemma card_many_le (P : ∀ i, R i → Prop) {μ t : ℝ} (ht : 0 ≤ t) (hι : 0 < Fintype.card ι)
    (hμ : ∑ i, (#{a | P i a} : ℝ) / Fintype.card (R i) ≤ μ) :
    (#{ω : ∀ i, R i | μ + t ≤ #{i | P i (ω i)}} : ℝ) ≤
      Real.exp (-(t ^ 2 / (2 * Fintype.card ι))) * Fintype.card (∀ i, R i) := by
  set ν := ∑ i, (#{a | P i a} : ℝ) / Fintype.card (R i) with hν
  have h := card_upper_le (R := R) (c := 1) one_pos ht hι (fun ω ↦ (#{i | P i (ω i)} : ℝ)) ν ?_ ?_
  · refine le_trans (Nat.cast_le.2 (card_le_card fun ω hω ↦ ?_)) (h.trans (le_of_eq ?_))
    · have := (mem_filter.1 hω).2
      exact mem_filter.2 ⟨mem_univ _, by linarith⟩
    · rw [one_pow, mul_one]
  · intro ω i a
    have key : ∀ ω ω' : ∀ i, R i, (∀ j, j ≠ i → ω j = ω' j) →
        (#{j | P j (ω j)} : ℝ) ≤ #{j | P j (ω' j)} + 1 := by
      intro ω ω' h
      have : ({j | P j (ω j)} : Finset ι) ⊆ insert i ({j | P j (ω' j)} : Finset ι) := by
        intro j hj
        by_cases hji : j = i
        · exact mem_insert.2 (.inl hji)
        · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [← h j hji]; exact (mem_filter.1 hj).2
      exact_mod_cast (card_le_card this).trans (card_insert_le _ _)
    have h1 := key (Function.update ω i a) ω fun j hj ↦ Function.update_of_ne hj _ _
    have h2 := key ω (Function.update ω i a) fun j hj ↦ (Function.update_of_ne hj _ _).symm
    rw [abs_le]; constructor <;> linarith
  · have e : ∑ ω : ∀ i, R i, (#{i | P i (ω i)} : ℝ) = ∑ i, (#{ω : ∀ i, R i | P i (ω i)} : ℝ) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (∀ i, R i))) (t := (univ : Finset ι)) (r := fun ω i ↦ P i (ω i))
      simp only [bipartiteAbove, bipartiteBelow] at this
      exact_mod_cast this
    rw [e, hν, sum_mul]
    exact sum_congr rfl fun i _ ↦ card_coord i (P i)

end Coordinates

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- The pair `z` of row `d` has a marked member. -/
def InB (M : Finset ℤ) (d : slots H N) (z : row X Y d) : Prop := (z : ℤ × ℤ) ∈ beta X Y M d

lemma card_devs (M : Finset ℤ) (ω : Outcome X Y H N) : #(devs M ω) = #{d | InB M d (ω d)} := by
  exact congrArg card (Finset.ext fun d ↦ by
    constructor <;> intro h <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩)

lemma card_InB (M : Finset ℤ) (d : slots H N) :
    #{z : row X Y d | InB M d z} = #(beta X Y M d) := by
  refine card_nbij (fun z ↦ (z : ℤ × ℤ)) (fun z hz ↦ (mem_filter.1 hz).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ ?_
  exact ⟨⟨z, (mem_filter.1 hz).1⟩, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩

lemma sum_beta_all (X Y M : Finset ℤ) (D : Finset ℤ) :
    ∑ d ∈ D, #(beta X Y M d) ≤ #(X ∩ M) * #Y + #X * #(Y ∩ M) := by
  rw [← card_product, ← card_product, ← card_biUnion]
  · refine (card_le_card fun z hz ↦ ?_).trans (card_union_le _ _)
    obtain ⟨d, -, hz⟩ := mem_biUnion.1 hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨hx, hy⟩ := mem_product.1 (mem_filter.1 h1).1
    rcases h2 with h2 | h2
    · exact mem_union_left _ (mem_product.2 ⟨mem_inter.2 ⟨hx, h2⟩, hy⟩)
    · exact mem_union_right _ (mem_product.2 ⟨hx, mem_inter.2 ⟨hy, h2⟩⟩)
  · intro d _ d' _ hne
    refine disjoint_left.2 fun z hz hz' ↦ hne ?_
    rw [← (mem_filter.1 (mem_filter.1 hz).1).2, ← (mem_filter.1 (mem_filter.1 hz').1).2]

/-- The expected number of deviating rows. -/
lemma sum_dev_le (h : Good X Y H U N g q c C) (hc : 0 < c) (hC : 1 ≤ C)
    (hq : 1 ≤ q) (hq2 : 400 * C ^ 2 ≤ c ^ 2 * q)
    (M : Finset ℤ) (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ C / c * (q : ℝ) ^ 17) :
    ∑ d ∈ slots H N, (#(beta X Y M d) : ℝ) / #(row X Y d) ≤ (q : ℝ) ^ 20 := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : 0 < (q : ℤ) ^ 20 := by positivity
  have h1 : ∀ d ∈ slots H N, (#(beta X Y M d) : ℝ) / #(row X Y d) ≤
      (if ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d)) then 1 else 0) +
        (#(beta X Y M d) : ℝ) / (c * (q : ℝ) ^ 16) := by
    intro d _
    have h0 : (0 : ℝ) ≤ (#(beta X Y M d) : ℝ) / (c * (q : ℝ) ^ 16) := by positivity
    by_cases h2 : ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d))
    · rw [ite_eq_left h2]
      have : (#(beta X Y M d) : ℝ) / #(row X Y d) ≤ 1 :=
        div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card (filter_subset _ _))) (Nat.cast_nonneg _)
      linarith
    · rw [ite_eq_right h2, zero_add]
      rw [not_not] at h2
      gcongr
      exact h.row_ge d h2.1 h2.2
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_boole, ← sum_div]
  have h2 : (#((slots H N).filter fun d ↦ ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d))) : ℝ) ≤
      (q : ℝ) ^ 20 / 2 := by
    have hsub : (slots H N).filter (fun d ↦ ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d))) ⊆
        Icc 1 (N / 1000) ∪ Icc (2 * N - N / 1000) (2 * N - 1) := by
      intro d hd
      obtain ⟨h3, h4⟩ := mem_filter.1 hd
      have h5 := mem_Icc.1 (mem_sdiff.1 h3).1
      rw [mem_union, mem_Icc, mem_Icc]
      by_cases h6 : N ≤ 1000 * d
      · have h7 : ¬N ≤ 1000 * (2 * N - d) := fun h7 ↦ h4 ⟨h6, h7⟩
        right; omega
      · left; omega
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    rw [Int.card_Icc, Int.card_Icc] at h3
    have h4 : 2 * (#((slots H N).filter
        fun d ↦ ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d))) : ℤ) ≤ (q : ℤ) ^ 20 := by
      have := h.hN; omega
    have h5 : 2 * (#((slots H N).filter
        fun d ↦ ¬(N ≤ 1000 * d ∧ N ≤ 1000 * (2 * N - d))) : ℝ) ≤ (q : ℝ) ^ 20 := by
      exact_mod_cast h4
    linarith
  have h3 : (∑ d ∈ slots H N, (#(beta X Y M d) : ℝ)) ≤
      C / c * (q : ℝ) ^ 17 * (200 * C * (q : ℝ) ^ 18) := by
    have h4 : (∑ d ∈ slots H N, (#(beta X Y M d) : ℝ)) ≤ #(X ∩ M) * #Y + #X * #(Y ∩ M) := by
      exact_mod_cast sum_beta_all X Y M (slots H N)
    calc _ ≤ _ := h4
      _ ≤ #(X ∩ M) * (200 * C * (q : ℝ) ^ 18) + 200 * C * (q : ℝ) ^ 18 * #(Y ∩ M) := by
          gcongr
          · exact h.cardY hq
          · exact h.cardX hq
      _ = (#(X ∩ M) + #(Y ∩ M)) * (200 * C * (q : ℝ) ^ 18) := by ring
      _ ≤ _ := by gcongr
  have h5 : (∑ d ∈ slots H N, (#(beta X Y M d) : ℝ)) / (c * (q : ℝ) ^ 16) ≤ (q : ℝ) ^ 20 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    have h6 : C / c * (q : ℝ) ^ 17 * (200 * C * (q : ℝ) ^ 18) =
        400 * C ^ 2 * ((q : ℝ) ^ 35 / (2 * c)) := by field_simp; ring
    rw [h6]
    calc _ ≤ c ^ 2 * q * ((q : ℝ) ^ 35 / (2 * c)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **Lemma 5.1** for one marked set: few rows deviate. -/
lemma devs_few (h : Good X Y H U N g q c C) (hc : 0 < c) (hC : 1 ≤ C)
    (hq : 1 ≤ q) (hq2 : 400 * C ^ 2 ≤ c ^ 2 * q) (hH : 0 < Fintype.card (slots H N))
    (M : Finset ℤ) (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ C / c * (q : ℝ) ^ 17) :
    (#{ω : Outcome X Y H N | N < 100 * (#(devs M ω) : ℤ)} : ℝ) ≤
      Real.exp (-((q : ℝ) ^ 20 / 800)) * Fintype.card (Outcome X Y H N) := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hne : ∀ d : slots H N, Nonempty (row X Y d) := fun d ↦
    (h.row_pos d (mem_sdiff.1 d.2).1 (mem_sdiff.1 d.2).2).coe_sort
  have hNr : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [h.hN]; push_cast; ring
  have hQ0 : 0 < (q : ℤ) ^ 20 := by positivity
  have hμ : ∑ d : slots H N, (#{z : row X Y d | InB M d z} : ℝ) /
      Fintype.card (row X Y d) ≤ (q : ℝ) ^ 20 := by
    refine le_trans (le_of_eq ?_) (sum_dev_le h hc hC hq hq2 M hs)
    rw [← sum_coe_sort (slots H N) fun d ↦ (#(beta X Y M d) : ℝ) / #(row X Y d)]
    exact sum_congr rfl fun d _ ↦ by rw [card_InB, Fintype.card_coe]
  have key := card_many_le (fun (d : slots H N) (z : row X Y d) ↦ InB M d z)
    (t := (q : ℝ) ^ 20) (by positivity) hH hμ
  have hD : (Fintype.card (slots H N) : ℝ) ≤ 400 * (q : ℝ) ^ 20 := by
    rw [Fintype.card_coe]
    have h1 : #(slots H N) ≤ #(Icc 1 (2 * N - 1)) := card_le_card sdiff_subset
    rw [Int.card_Icc] at h1
    have h2 : (#(slots H N) : ℤ) ≤ 400 * (q : ℤ) ^ 20 := by have := h.hN; omega
    exact_mod_cast h2
  have hD0 : (0 : ℝ) < Fintype.card (slots H N) := by exact_mod_cast hH
  refine (Nat.cast_le.2 (card_le_card fun ω hω ↦ ?_)).trans (key.trans ?_)
  · have h1 := (mem_filter.1 hω).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h2 : (N : ℝ) < 100 * (#(devs M ω) : ℝ) := by exact_mod_cast h1
    rw [hNr] at h2
    rw [← card_devs]; linarith
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc (q : ℝ) ^ 20 * (2 * Fintype.card (slots H N)) ≤
          (q : ℝ) ^ 20 * (2 * (400 * (q : ℝ) ^ 20)) := by gcongr
      _ = _ := by ring

/-- One list deviates completely with very small probability. -/
lemma allDev_few (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C) (M : Finset ℤ)
    (hs : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18) {A' : Finset ℤ} {σ b₀ : ℤ}
    (hL : ListOK X Y U N q A' σ b₀) :
    (#{ω : Outcome X Y H N | AllDev M ω A' σ b₀} : ℝ) ≤
      Real.exp (-(98 * c * (q : ℝ) ^ 18)) * Fintype.card (Outcome X Y H N) := by
  obtain ⟨A, hA, hAA', hn, hex, hex', hu⟩ : ∃ A, (A = X ∨ A = Y) ∧ A' ⊆ A ∧
      200 * c * (q : ℝ) ^ 18 ≤ #A' ∧ ¬(σ = 1 ∧ A = Y ∧ b₀ = 0) ∧ ¬(σ = 1 ∧ A = X ∧ b₀ ∈ U) ∧
      (#A' : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 := by
    have hXY := h.ne hc hq.1
    have := hL.exX
    have := hL.exY
    rcases hL.mid with rfl | rfl
    · exact ⟨X, .inl rfl, filter_subset _ _, h.midX_ge hq.1, fun h ↦ hXY h.2.1,
        fun h ↦ hL.exX ⟨h.1, rfl, h.2.2⟩,
        (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardX hq.1)⟩
    · exact ⟨Y, .inr rfl, filter_subset _ _, h.midY_ge hq.1, fun h ↦ hL.exY ⟨h.1, rfl, h.2.2⟩,
        fun h ↦ hXY h.2.1.symm,
        (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardY hq.1)⟩
  have hp := h.partners_ge hc hc1 hC hq M hs hA hAA' hL.sgn b₀ hex hex' hL.rows hu
  set S := A'.filter fun a ↦ a ∉ M ∧ σ * a + b₀ ∉ H ∧
      2 * #(beta X Y M (σ * a + b₀)) < #(row X Y (σ * a + b₀)) with hS
  have hN0 : 0 < N := by rw [h.hN]; have := hq.1; positivity
  have hslot : ∀ a ∈ S, σ * a + b₀ ∈ slots H N := fun a ha ↦ by
    obtain ⟨h1, -, h2, -⟩ := mem_filter.1 ha
    have := hL.rows a h1
    exact mem_sdiff.2 ⟨mem_Icc.2 (by omega), h2⟩
  let T : Finset (slots H N) := S.attach.image fun a : {x // x ∈ S} ↦ (⟨σ * a + b₀, hslot a a.2⟩ : slots H N)
  have hT : #T = #S := by
    rw [card_image_of_injective, card_attach]
    intro a a' he
    have := congrArg Subtype.val he
    simp only at this
    refine Subtype.ext ?_
    rcases hL.sgn with h1 | h1 <;> rw [h1] at this <;> omega
  have key := card_forall_le T (fun (d : slots H N) (z : row X Y d) ↦ InB M d z)
    (θ := 1 / 2) (by
      intro d hd
      obtain ⟨a, -, rfl⟩ := mem_image.1 hd
      rw [card_InB, Fintype.card_coe]
      have h1 := (mem_filter.1 a.2).2.2.2
      have h2 : 2 * (#(beta X Y M (σ * a + b₀)) : ℝ) ≤ #(row X Y (σ * a + b₀)) := by
        exact_mod_cast h1.le
      simp only
      linarith)
  have hsub : ∀ ω : Outcome X Y H N, AllDev M ω A' σ b₀ →
      ∀ d ∈ T, InB M d (ω d) := by
    intro ω h1 d hd
    obtain ⟨a, -, rfl⟩ := mem_image.1 hd
    obtain ⟨h2, h3, -⟩ := mem_filter.1 a.2
    exact h1 a h2 h3 _
  have h5 := card_le_card (monotone_filter_right (univ : Finset (Outcome X Y H N))
    fun ω _ hω ↦ hsub ω hω)
  refine (Nat.cast_le.2 h5).trans (key.trans ?_)
  · gcongr
    rw [hT]
    have e1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
    calc (1 / 2 : ℝ) ^ #S ≤ Real.exp (-(1 / 2)) ^ #S := by gcongr
      _ = Real.exp (#S * -(1 / 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

lemma bad_cut (f : ℤ → ℤ) (a b b' : ℤ) : bad X Y (cut X Y f) a b b' = bad X Y f a b b' := by
  unfold bad
  congr 1
  · exact filter_congr fun x hx ↦ by rw [cut_eq (mem_union_left _ hx)]
  · exact filter_congr fun y hy ↦ by rw [cut_eq (mem_union_right _ hy)]

lemma card_bad_le (h : Good X Y H U N g q c C) (f : ℤ → ℤ) (a b b' : ℤ) :
    #(bad X Y f a b b') = #(X ∩ bad X Y f a b b') + #(Y ∩ bad X Y f a b b') := by
  have hdis : Disjoint X Y := disjoint_left.2 fun z hz hz' ↦ by
    have := mem_Icc.1 (h.subX hz); have := mem_Icc.1 (h.subY hz'); omega
  rw [← card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, inter_eq_right.2 (bad_sub _ _ _ _ _ _)]

/-- A successful, nearly affine labelling appears among the candidates. -/
lemma success_mem_cands (h : Good X Y H U N g q c C) (hq : 1 ≤ q) {f : ℤ → ℤ}
    {k : ℤ} {ω : Outcome X Y H N} (hs : Success X Y H N f k ω) {a b b' : ℤ} {s : ℕ}
    (hbad : #(bad X Y f a b b') ≤ s)
    (hM : (#(X ∩ bad X Y f a b b') : ℝ) + #(Y ∩ bad X Y f a b b') < 200 * c * (q : ℝ) ^ 18) :
    (cut X Y f, a, b, b') ∈ cands X Y N s := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  have g0 : (0 : ℝ) ≤ #(X ∩ bad X Y f a b b') := Nat.cast_nonneg _
  have g1 : (0 : ℝ) ≤ #(Y ∩ bad X Y f a b b') := Nat.cast_nonneg _
  obtain ⟨x, hx, ⟨_, lx⟩, mx⟩ := exists_good (M := bad X Y f a b b')
    (h.intX hq 0 (2 * (q : ℤ) ^ 20) (by omega) (by omega) (by omega)) (by linarith)
  obtain ⟨x', hx', ⟨lx', _⟩, mx'⟩ := exists_good (M := bad X Y f a b b')
    (h.intX hq (2 * (q : ℤ) ^ 20) (2 * (q : ℤ) ^ 20) (by omega) (by omega) (by omega))
    (by linarith)
  obtain ⟨y, hy, -, my⟩ := exists_good (M := bad X Y f a b b')
    (h.intY hq N (2 * (q : ℤ) ^ 20) (by omega) (by omega) (by omega)) (by linarith)
  rw [← bad_cut] at mx mx' my hbad
  exact mem_cands h.subX h.subY hs.cut_mem hbad hx hx' (by omega) hy mx mx' my

/-- **Proposition 5.2.** With high probability every successful nearly affine labelling is the
identity on `X` and a shift by `-u`, `u ∈ U`, on `Y`, apart from its exceptions. -/
theorem shape_random {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g : ℤ), Good X Y H U N g q c C →
      (#{ω : Outcome X Y H N | ∃ f k a b b', Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f a b b') : ℝ) + #(Y ∩ bad X Y f a b b') ≤ C / c * (q : ℝ) ^ 17 ∧
        ¬(a = 1 ∧ b = 0 ∧ -b' ∈ U)} : ℝ) ≤ 1 / 10 * Fintype.card (Outcome X Y H N) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨q₁, hq₁⟩ := log_small (20 * C / c) (show 0 < c / 1600 by positivity)
  obtain ⟨q₂, hq₂⟩ := exists_nat_ge (32000 / c + 4000 * C ^ 2 / c ^ 3 + 1000 * C + 1)
  refine ⟨max q₁ q₂, fun q hq X Y H U N g h ↦ ?_⟩
  have hlog := hq₁ q ((le_max_left _ _).trans hq)
  have hqr : 32000 / c + 4000 * C ^ 2 / c ^ 3 + 1000 * C + 1 ≤ q :=
    hq₂.trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have p1 : 0 < 32000 / c := by positivity
  have p2 : 0 < 4000 * C ^ 2 / c ^ 3 := by positivity
  have q1 : (1 : ℝ) ≤ q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast q1
  have b1 : 32000 ≤ c * q := by
    have : 32000 / c ≤ q := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  have b2 : 4000 * C ^ 2 ≤ c ^ 3 * q := by
    have : 4000 * C ^ 2 / c ^ 3 ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have c3 : c ^ 3 ≤ c ^ 2 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
  have CC : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have b3 : 4000 * C ^ 2 ≤ c ^ 2 * q := b2.trans (by gcongr)
  have hbig : Big q c C := ⟨hq1, by linarith⟩
  have hN0 : 0 < N := by rw [h.hN]; positivity
  have hN1 : 1 ≤ N := hN0
  have hNr : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [h.hN]; push_cast; ring
  have pw : ∀ k : ℕ, k ≠ 0 → (q : ℝ) ≤ (q : ℝ) ^ k := fun k hk ↦ le_self_pow₀ q1 hk
  have hU : ∀ u ∈ U, 2 * |u| < N := by
    intro u hu
    have h1 := h.subU u hu
    have h2 : 2 * |(u : ℝ)| < N := by
      rw [hNr]; have := pw 20 (by norm_num); linarith
    exact_mod_cast h2
  have hHs : 100 * (#H + 1 : ℤ) ≤ N := by
    have h1 : 100 * ((#H : ℝ) + 1) ≤ N := by
      have h2 := h.cardH
      have h3 : (1 : ℝ) ≤ C * (q : ℝ) ^ 18 :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ q1)
      calc _ ≤ 200 * (C * (q : ℝ) ^ 18) := by linarith
        _ ≤ 200 * (q * (q : ℝ) ^ 18) := by gcongr; linarith
        _ = 200 * (q : ℝ) ^ 19 := by ring
        _ ≤ 200 * (q : ℝ) ^ 20 := by gcongr; norm_num
        _ = _ := hNr.symm
    exact_mod_cast h1
  have hslots : 0 < Fintype.card (slots H N) := by
    rw [Fintype.card_coe, slots, card_sdiff_of_subset h.subH, Int.card_Icc]
    omega
  -- the bound on the number of exceptions is small against `q ^ 18`
  have small : C / c * (q : ℝ) ^ 17 ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18 := by
    have h1 : C / c ≤ c ^ 2 / (4 * C) * q := by
      rw [div_le_iff₀ hc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc C * (4 * C) = 4 * C ^ 2 := by ring
        _ ≤ 4000 * C ^ 2 := by gcongr; norm_num
        _ ≤ _ := b2
        _ = _ := by ring
    calc _ ≤ c ^ 2 / (4 * C) * q * (q : ℝ) ^ 17 := by gcongr
      _ = _ := by ring
  have small' : c ^ 2 / (4 * C) * (q : ℝ) ^ 18 < 200 * c * (q : ℝ) ^ 18 := by
    have : c ^ 2 / (4 * C) < 200 * c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hc hC0, mul_pos hc hc]
    gcongr
  set s := ⌊C / c * (q : ℝ) ^ 17⌋₊ with hs
  -- the lists
  let I : Finset (Finset ℤ × ℤ × ℤ) :=
    {midX X q, midY Y q} ×ˢ {1, -1} ×ˢ Icc (-(4 * N)) (4 * N)
  have hI : (#I : ℝ) + 1 ≤ (5 * (N : ℝ)) ^ 2 := by
    have h1 : #I ≤ 2 * (2 * #(Icc (-(4 * N)) (4 * N))) := by
      rw [card_product, card_product]
      exact Nat.mul_le_mul card_le_two (Nat.mul_le_mul card_le_two le_rfl)
    rw [Int.card_Icc] at h1
    have h2 : (#I : ℤ) + 1 ≤ 32 * N + 5 := by omega
    have h3 : (#I : ℝ) + 1 ≤ 32 * N + 5 := by exact_mod_cast h2
    refine h3.trans ?_
    have : (200 : ℝ) ≤ N := by rw [hNr]; linarith [pw 20 (by norm_num)]
    nlinarith
  let 𝒞 := (cands X Y N s).filter fun p ↦
    (#(X ∩ bad X Y p.1 p.2.1 p.2.2.1 p.2.2.2) : ℝ) + #(Y ∩ bad X Y p.1 p.2.1 p.2.2.1 p.2.2.2) ≤
      C / c * (q : ℝ) ^ 17
  let E₁ : (ℤ → ℤ) × ℤ × ℤ × ℤ → Finset (Outcome X Y H N) := fun p ↦
    {ω | N < 100 * (#(devs (bad X Y p.1 p.2.1 p.2.2.1 p.2.2.2) ω) : ℤ)}
  let E₂ : (ℤ → ℤ) × ℤ × ℤ × ℤ → Finset (Outcome X Y H N) := fun p ↦
    (I.filter fun i ↦ ListOK X Y U N q i.1 i.2.1 i.2.2).biUnion fun i ↦
      {ω | AllDev (bad X Y p.1 p.2.1 p.2.2.1 p.2.2.2) ω i.1 i.2.1 i.2.2}
  have hcov : ({ω : Outcome X Y H N | ∃ f k a b b', Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f a b b') : ℝ) + #(Y ∩ bad X Y f a b b') ≤ C / c * (q : ℝ) ^ 17 ∧
        ¬(a = 1 ∧ b = 0 ∧ -b' ∈ U)} : Finset _) ⊆ 𝒞.biUnion fun p ↦ E₁ p ∪ E₂ p := by
    intro ω hω
    obtain ⟨f, k, a, b, b', hsuc, hM, hne⟩ := (mem_filter.1 hω).2
    have hmem := success_mem_cands h hq1 hsuc (a := a) (b := b) (b' := b') (s := s) (by
      rw [hs]
      refine Nat.le_floor ?_
      rw [card_bad_le h]; push_cast; exact hM) (by linarith)
    refine mem_biUnion.2 ⟨_, mem_filter.2 ⟨hmem, by simp only [bad_cut]; exact hM⟩, ?_⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨n1, n2⟩ := hcon
    refine hne (shape_det h hq1 hHs hU (aff_bad X Y f a b b') hsuc (by linarith) ?_ ?_)
    · by_contra h1
      refine n1 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      simp only [bad_cut]
      exact not_le.1 h1
    · intro A' σ b₀ hL hall
      refine n2 (mem_biUnion.2 ⟨(A', σ, b₀), mem_filter.2 ⟨?_, hL⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      · refine mem_product.2 ⟨?_, mem_product.2 ⟨?_, mem_Icc.2 (abs_le.1 hL.size)⟩⟩
        · simpa using hL.mid
        · simpa using hL.sgn
      · simp only [bad_cut]; exact hall
  set Ω : ℝ := (Fintype.card (Outcome X Y H N) : ℝ) with hΩ
  set e := Real.exp (-(c / 800 * (q : ℝ) ^ 18)) with he
  have hE₁ : ∀ p ∈ 𝒞, (#(E₁ p) : ℝ) ≤ e * Ω := by
    intro p hp
    refine (devs_few h hc hC hq1 (by linarith) hslots _ (mem_filter.1 hp).2).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
    calc c / 800 * (q : ℝ) ^ 18 ≤ 1 / 800 * (q : ℝ) ^ 20 := by gcongr; norm_num
      _ = _ := by ring
  have hE₂ : ∀ p ∈ 𝒞, (#(E₂ p) : ℝ) ≤ #I * (e * Ω) := by
    intro p hp
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (e * Ω) fun i hi ↦ ?_).trans ?_
    · refine (allDev_few h hc hc1 hC hbig _ ((mem_filter.1 hp).2.trans small)
        (mem_filter.1 hi).2).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
      gcongr; linarith
    · rw [nsmul_eq_mul]
      gcongr
      exact filter_subset _ _
  have h5N : 0 < 5 * (N : ℝ) := by rw [hNr]; positivity
  calc _ ≤ ∑ p ∈ 𝒞, (#(E₁ p ∪ E₂ p) : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ _p ∈ 𝒞, (5 * (N : ℝ)) ^ 2 * (e * Ω) := by
        refine sum_le_sum fun p hp ↦ ?_
        have h1 : (#(E₁ p ∪ E₂ p) : ℝ) ≤ #(E₁ p) + #(E₂ p) := by exact_mod_cast card_union_le _ _
        have h2 : (0 : ℝ) ≤ e * Ω := by positivity
        have := mul_le_mul_of_nonneg_right hI h2
        linarith [hE₁ p hp, hE₂ p hp]
    _ ≤ (5 * (N : ℝ)) ^ (10 + 4 * s) * ((5 * (N : ℝ)) ^ 2 * (e * Ω)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (card_cands_le X Y hN1 s)
    _ = (5 * (N : ℝ)) ^ (12 + 4 * s) * e * Ω := by
        rw [show 12 + 4 * s = 10 + 4 * s + 2 by ring, pow_add _ (10 + 4 * s) 2]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [pow_eq_exp h5N, he, ← Real.exp_add]
        have e1 : Real.exp (-10) ≤ 1 / 10 := by
          rw [Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have := Real.add_one_le_exp (10 : ℝ); linarith
        refine le_trans (Real.exp_le_exp.2 ?_) e1
        have h1 : (s : ℝ) ≤ C / c * (q : ℝ) ^ 17 := Nat.floor_le (by positivity)
        have hCc : 1 ≤ C / c := by rw [le_div_iff₀ hc]; linarith
        have h2 : ((12 + 4 * s : ℕ) : ℝ) ≤ 20 * C / c * (q : ℝ) ^ 17 := by
          push_cast
          have h3 : 1 ≤ C / c * (q : ℝ) ^ 17 :=
            one_le_mul_of_one_le_of_one_le hCc (one_le_pow₀ q1)
          have h4 : 20 * C / c * (q : ℝ) ^ 17 = 20 * (C / c * (q : ℝ) ^ 17) := by ring
          linarith
        have h20 : (1 : ℝ) ≤ (q : ℝ) ^ 20 := one_le_pow₀ q1
        have h6 : Real.log (5 * (N : ℝ)) ≤ Real.log (1000 * (q : ℝ) ^ 20) := by
          rw [hNr]; exact le_of_eq (by ring_nf)
        have h7 : 0 ≤ Real.log (5 * (N : ℝ)) := Real.log_nonneg (by rw [hNr]; linarith)
        have h8 : ((12 + 4 * s : ℕ) : ℝ) * Real.log (5 * (N : ℝ)) ≤ c / 1600 * (q : ℝ) ^ 18 := by
          calc _ ≤ 20 * C / c * (q : ℝ) ^ 17 * Real.log (1000 * (q : ℝ) ^ 20) := by gcongr
            _ = 20 * C / c * Real.log (1000 * (q : ℝ) ^ 20) * (q : ℝ) ^ 17 := by ring
            _ ≤ c / 1600 * q * (q : ℝ) ^ 17 := by gcongr
            _ = _ := by ring
        have h9 : 32000 ≤ c * (q : ℝ) ^ 18 := b1.trans (by gcongr; exact pw 18 (by norm_num))
        linarith

end SlaterSeq
