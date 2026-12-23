/-
Lemma 3.3: with high probability the random edges connect `X ∪ Y`.
-/
import LeanProofs.SlaterSeq.ShapeRandom

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- No random edge has exactly one end in `S`. -/
def Closed (S : Finset ℤ) (ω : Outcome X Y H N) : Prop :=
  ∀ d, (ω d : ℤ × ℤ).1 ∈ S ↔ (ω d : ℤ × ℤ).2 ∈ S

/-- The random edges connect `X ∪ Y`: there is no proper non-empty closed set. -/
def Conn (ω : Outcome X Y H N) : Prop :=
  ∀ S ⊆ X ∪ Y, S.Nonempty → Closed S ω → S = X ∪ Y

/-- The pairs with exactly one member in `S` and a random slot. -/
noncomputable def cross (X Y H : Finset ℤ) (N : ℤ) (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (X ×ˢ Y).filter fun z ↦ z.2 - z.1 ∈ slots H N ∧ ¬(z.1 ∈ S ↔ z.2 ∈ S)

/-- All random edges avoid a set of pairs with small probability. -/
lemma avoid_few (h : Good X Y H U N g q c C) (hC : 0 < C) (hq : 1 ≤ q) (hXY : X ≠ Y)
    (S : Finset ℤ) :
    (#{ω : Outcome X Y H N | Closed S ω} : ℝ) ≤
      Real.exp (-(#(cross X Y H N S) / (C * (q : ℝ) ^ 16))) *
        Fintype.card (Outcome X Y H N) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let Bd : ∀ d : slots H N, Finset (row X Y d) := fun d ↦
    {z | ¬((z : ℤ × ℤ).1 ∈ S ↔ (z : ℤ × ℤ).2 ∈ S)}
  have hsub : ({ω : Outcome X Y H N | Closed S ω} : Finset _) ⊆
      Fintype.piFinset fun d ↦ (Bd d)ᶜ := by
    intro ω hω
    have h1 := (mem_filter.1 hω).2
    refine Fintype.mem_piFinset.2 fun d ↦ ?_
    rw [mem_compl]
    exact fun hd ↦ (mem_filter.1 hd).2 (h1 d)
  have hpos : ∀ d : slots H N, (0 : ℝ) < Fintype.card (row X Y d) := fun d ↦ by
    rw [Fintype.card_coe]
    exact_mod_cast card_pos.2 (h.row_pos d (mem_sdiff.1 d.2).1 (mem_sdiff.1 d.2).2)
  have h1 : (#(Fintype.piFinset fun d ↦ (Bd d)ᶜ) : ℝ) ≤
      ∏ d, Real.exp (-((#(Bd d) : ℝ) / (C * (q : ℝ) ^ 16))) * Fintype.card (row X Y d) := by
    rw [Fintype.card_piFinset]
    push_cast
    refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun d _ ↦ ?_
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
    have h2 := Real.add_one_le_exp (-((#(Bd d) : ℝ) / (C * (q : ℝ) ^ 16)))
    have h3 : (#(Bd d) : ℝ) / (C * (q : ℝ) ^ 16) * Fintype.card (row X Y d) ≤ #(Bd d) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), Fintype.card_coe]
      gcongr
      exact h.row_le d hXY
    have h4 := mul_le_mul_of_nonneg_right h2 (hpos d).le
    linarith
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (h1.trans (le_of_eq ?_))
  rw [prod_mul_distrib, ← Real.exp_sum, Fintype.card_pi, sum_neg_distrib, ← sum_div]
  push_cast
  congr 4
  have h5 : #(cross X Y H N S) = ∑ d : slots H N, #(Bd d) := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ℤ × ℤ ↦ z.2 - z.1) (t := slots H N)
      (fun z hz ↦ (mem_filter.1 hz).2.1), ← sum_coe_sort (slots H N)]
    refine sum_congr rfl fun d _ ↦ Eq.symm ?_
    refine card_nbij (fun z : row X Y d ↦ (z : ℤ × ℤ)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨h6, h7⟩ := mem_filter.1 z.2
      exact mem_filter.2 ⟨mem_filter.2 ⟨h6, by rw [h7]; exact d.2, (mem_filter.1 hz).2⟩, h7⟩
    · exact fun _ _ _ _ h ↦ Subtype.ext h
    · intro z hz
      obtain ⟨h6, h7⟩ := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨h8, -, h9⟩ := mem_filter.1 h6
      exact ⟨⟨z, mem_filter.2 ⟨h8, h7⟩⟩, mem_filter.2 ⟨mem_univ _, h9⟩, rfl⟩
  exact_mod_cast h5.symm

/-- Elementary: two proportions, one of them at most a half. -/
lemma cross_real {x y s t : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hs : s ≤ x)
    (ht : t ≤ y) (hst : s + t ≤ (x + y) / 2) {m : ℝ} (hmx : m ≤ x) (hmy : m ≤ y) :
    (s + t) * m / 4 ≤ s * (y - t) + (x - s) * t := by
  have h1 : 0 ≤ x - s := by linarith
  have h2 : 0 ≤ y - t := by linarith
  rcases le_total (2 * s) x with h | h
  · rcases le_total (2 * t) y with h' | h'
    · nlinarith [mul_le_mul_of_nonneg_left hmy hs0, mul_le_mul_of_nonneg_left hmx ht0]
    · nlinarith [mul_le_mul_of_nonneg_left hmx ht0, mul_le_mul_of_nonneg_right hmy hs0,
        mul_nonneg hs0 h2, mul_nonneg h1 ht0]
  · have h' : 2 * t ≤ y := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmy hs0, mul_le_mul_of_nonneg_left hmx ht0,
      mul_nonneg hs0 h2, mul_nonneg h1 ht0]

/-- **Lemma 3.3.** With high probability the random edges connect `X ∪ Y`. -/
theorem conn_random {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g : ℤ), Good X Y H U N g q c C →
      (#{ω : Outcome X Y H N | ¬Conn ω} : ℝ) ≤ 1 / 10 * Fintype.card (Outcome X Y H N) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨q₁, hq₁⟩ := log_small 3 (show 0 < 40 * c / C by positivity)
  obtain ⟨q₂, hq₂⟩ := exists_nat_ge (1000 * C / c ^ 2 + 1)
  refine ⟨max q₁ q₂, fun q hq X Y H U N g h ↦ ?_⟩
  have hlog := hq₁ q ((le_max_left _ _).trans hq)
  have hqr : 1000 * C / c ^ 2 + 1 ≤ q := hq₂.trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have p1 : 0 < 1000 * C / c ^ 2 := by positivity
  have q1 : (1 : ℝ) ≤ q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast q1
  have hbig : Big q c C := ⟨hq1, by
    have : 1000 * C / c ^ 2 ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith⟩
  obtain ⟨-, f1, -, -⟩ := hbig.facts hc hc1 hC
  have hXY := h.ne hc hq1
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  have hNr : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [hN]; push_cast; ring
  have hdis : Disjoint X Y := disjoint_left.2 fun z hz hz' ↦ by
    have := mem_Icc.1 (h.subX hz); have := mem_Icc.1 (h.subY hz'); omega
  have hXc : 200 * c * (q : ℝ) ^ 18 ≤ #X :=
    (h.midX_ge hq1).trans (Nat.cast_le.2 (card_le_card (filter_subset _ _)))
  have hYc : 200 * c * (q : ℝ) ^ 18 ≤ #Y :=
    (h.midY_ge hq1).trans (Nat.cast_le.2 (card_le_card (filter_subset _ _)))
  have hq18 : 0 < (q : ℝ) ^ 18 := by positivity
  -- crossing pairs
  have hcross : ∀ S ⊆ X ∪ Y, 2 * #S ≤ #(X ∪ Y) →
      40 * c * (q : ℝ) ^ 18 * #S ≤ #(cross X Y H N S) := by
    intro S hS hhalf
    have hSc : (#S : ℝ) = #(X ∩ S) + #(Y ∩ S) := by
      rw [← Nat.cast_add, ← card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, inter_eq_right.2 hS]
    have hall : (#(X ∩ S) : ℝ) * (#Y - #(Y ∩ S)) + (#X - #(X ∩ S)) * #(Y ∩ S) ≤
        #(cross X Y H N S) + #S * (C * (q : ℝ) ^ 16) := by
      have e1 : (#(Y \ S) : ℝ) = #Y - #(Y ∩ S) := by
        rw [← card_sdiff_add_card_inter Y S]; push_cast; ring
      have e2 : (#(X \ S) : ℝ) = #X - #(X ∩ S) := by
        rw [← card_sdiff_add_card_inter X S]; push_cast; ring
      rw [← e1, ← e2]
      have hsub : (X ∩ S) ×ˢ (Y \ S) ∪ (X \ S) ×ˢ (Y ∩ S) ⊆ cross X Y H N S ∪
          (((X ∩ S).biUnion fun x ↦ (Y.filter fun y ↦ 1 * y + -x ∈ H).image fun y ↦ (x, y)) ∪
          ((Y ∩ S).biUnion fun y ↦ (X.filter fun x ↦ -1 * x + y ∈ H).image fun x ↦ (x, y))) := by
        rintro ⟨x, y⟩ hz
        have hxy : x ∈ X ∧ y ∈ Y ∧ ¬(x ∈ S ↔ y ∈ S) := by
          rcases mem_union.1 hz with hz | hz
          · obtain ⟨h1, h2⟩ := mem_product.1 hz
            have h3 := mem_inter.1 h1; have h4 := mem_sdiff.1 h2
            exact ⟨h3.1, h4.1, fun h ↦ h4.2 (h.1 h3.2)⟩
          · obtain ⟨h1, h2⟩ := mem_product.1 hz
            have h3 := mem_sdiff.1 h1; have h4 := mem_inter.1 h2
            exact ⟨h3.1, h4.1, fun h ↦ h3.2 (h.2 h4.2)⟩
        obtain ⟨hx, hy, hne⟩ := hxy
        have hx' := mem_Icc.1 (h.subX hx)
        have hy' := mem_Icc.1 (h.subY hy)
        by_cases hH : y - x ∈ H
        · refine mem_union_right _ ?_
          by_cases hxS : x ∈ S
          · exact mem_union_left _ (mem_biUnion.2 ⟨x, mem_inter.2 ⟨hx, hxS⟩, mem_image.2
              ⟨y, mem_filter.2 ⟨hy, by rwa [show 1 * y + -x = y - x by ring]⟩, rfl⟩⟩)
          · have hyS : y ∈ S := by by_contra h; exact hne ⟨fun h' ↦ absurd h' hxS,
              fun h' ↦ absurd h' h⟩
            exact mem_union_right _ (mem_biUnion.2 ⟨y, mem_inter.2 ⟨hy, hyS⟩, mem_image.2
              ⟨x, mem_filter.2 ⟨hx, by rwa [show -1 * x + y = y - x by ring]⟩, rfl⟩⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩,
            mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> simp only <;> omega), hH⟩, hne⟩)
      have hd2 : Disjoint ((X ∩ S) ×ˢ (Y \ S)) ((X \ S) ×ˢ (Y ∩ S)) := by
        rw [disjoint_left]
        intro z h1 h2
        exact (mem_sdiff.1 (mem_product.1 h2).1).2 (mem_inter.1 (mem_product.1 h1).1).2
      have h3 := card_le_card hsub
      rw [card_union_of_disjoint hd2, card_product, card_product] at h3
      have h4 := h3.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      have h5 : (#((X ∩ S).biUnion fun x ↦ (Y.filter fun y ↦ 1 * y + -x ∈ H).image
          fun y ↦ (x, y)) : ℝ) ≤ #(X ∩ S) * (C * (q : ℝ) ^ 16) := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun x hx ↦ (Nat.cast_le.2 card_image_le).trans ?_
        have hx' := mem_Icc.1 (h.subX (mem_inter.1 hx).1)
        exact h.fewH Y (.inr rfl) 1 (-x) (.inl rfl) (by rintro ⟨-, -, h⟩; omega)
          (by rintro ⟨-, h, -⟩; exact hXY h.symm)
      have h6 : (#((Y ∩ S).biUnion fun y ↦ (X.filter fun x ↦ -1 * x + y ∈ H).image
          fun x ↦ (x, y)) : ℝ) ≤ #(Y ∩ S) * (C * (q : ℝ) ^ 16) := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun y hy ↦ (Nat.cast_le.2 card_image_le).trans ?_
        exact h.fewH X (.inl rfl) (-1) y (.inr rfl) (by rintro ⟨h, -⟩; norm_num at h)
          (by rintro ⟨h, -⟩; norm_num at h)
      have h7 : (#(X ∩ S) : ℝ) * #(Y \ S) + #(X \ S) * #(Y ∩ S) ≤ #(cross X Y H N S) +
          (#((X ∩ S).biUnion fun x ↦ (Y.filter fun y ↦ 1 * y + -x ∈ H).image fun y ↦ (x, y)) +
          #((Y ∩ S).biUnion fun y ↦ (X.filter fun x ↦ -1 * x + y ∈ H).image fun x ↦ (x, y))) := by
        exact_mod_cast h4
      rw [hSc]; linarith
    have hr := cross_real (x := #X) (y := #Y) (s := #(X ∩ S)) (t := #(Y ∩ S))
      (m := 200 * c * (q : ℝ) ^ 18) (by have : 0 < c * (q : ℝ) ^ 18 := by positivity
                                        linarith)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_le.2 (card_le_card inter_subset_left))
      (Nat.cast_le.2 (card_le_card inter_subset_left)) (by
        rw [← hSc]
        rw [card_union_of_disjoint hdis] at hhalf
        have : 2 * (#S : ℝ) ≤ #X + #Y := by exact_mod_cast hhalf
        linarith) hXc hYc
    rw [← hSc] at hr
    have : (#S : ℝ) * (C * (q : ℝ) ^ 16) ≤ #S * (c * (q : ℝ) ^ 18) := by gcongr
    have : (0 : ℝ) ≤ #S * (c * (q : ℝ) ^ 18) := by positivity
    linarith
  -- union over the sets
  set n := #(X ∪ Y) with hn
  let Fam : ℕ → Finset (Finset ℤ) := fun s ↦ (X ∪ Y).powersetCard s
  have hcov : ({ω : Outcome X Y H N | ¬Conn ω} : Finset _) ⊆
      (Icc 1 n).biUnion fun s ↦ ((Fam s).filter fun S ↦ 2 * #S ≤ n).biUnion fun S ↦
        {ω : Outcome X Y H N | Closed S ω} := by
    intro ω hω
    have h1 := (mem_filter.1 hω).2
    simp only [Conn] at h1
    push Not at h1
    obtain ⟨S, hS, hSne, hcl, hSn⟩ := h1
    obtain ⟨S', hS', hne', hcl', hhalf⟩ : ∃ S' ⊆ X ∪ Y, S'.Nonempty ∧ Closed S' ω ∧
        2 * #S' ≤ n := by
      by_cases h2 : 2 * #S ≤ n
      · exact ⟨S, hS, hSne, hcl, h2⟩
      · refine ⟨(X ∪ Y) \ S, sdiff_subset, ?_, fun d ↦ ?_, ?_⟩
        · rw [sdiff_nonempty]; exact fun h ↦ hSn (hS.antisymm h)
        · obtain ⟨h3, h4⟩ := mem_product.1 (mem_filter.1 (ω d).2).1
          rw [mem_sdiff, mem_sdiff, hcl d]
          simp only [mem_union_left Y h3, mem_union_right X h4]
        · rw [card_sdiff_of_subset hS]; omega
    refine mem_biUnion.2 ⟨#S', mem_Icc.2 ⟨card_pos.2 hne', card_le_card hS'⟩, mem_biUnion.2
      ⟨S', mem_filter.2 ⟨mem_powersetCard.2 ⟨hS', rfl⟩, hhalf⟩, mem_filter.2 ⟨mem_univ _, hcl'⟩⟩⟩
  set Ω : ℝ := (Fintype.card (Outcome X Y H N) : ℝ) with hΩ
  have hn1 : (n : ℝ) ≤ 1000 * (q : ℝ) ^ 20 / 2 := by
    have h1 : #(X ∪ Y) ≤ #(Icc 1 (2 * N - 1)) := card_le_card fun z hz ↦ by
      rw [mem_Icc]
      rcases mem_union.1 hz with h2 | h2
      · have := mem_Icc.1 (h.subX h2); omega
      · have := mem_Icc.1 (h.subY h2); omega
    rw [Int.card_Icc] at h1
    have h2 : (#(X ∪ Y) : ℤ) ≤ 400 * (q : ℤ) ^ 20 := by omega
    have h3 : (#(X ∪ Y) : ℝ) ≤ 400 * (q : ℝ) ^ 20 := by exact_mod_cast h2
    rw [hn]; have : 0 < (q : ℝ) ^ 20 := by positivity
    linarith
  set L := Real.log (1000 * (q : ℝ) ^ 20) with hL
  have hLpos : 0 < 1000 * (q : ℝ) ^ 20 := by positivity
  have hLbig : Real.exp L = 1000 * (q : ℝ) ^ 20 := Real.exp_log hLpos
  have hL0 : 0 ≤ L := Real.log_nonneg (by have : (1 : ℝ) ≤ (q : ℝ) ^ 20 := one_le_pow₀ q1
                                          linarith)
  have hterm : ∀ s ∈ Icc 1 n, (#(((Fam s).filter fun S ↦ 2 * #S ≤ n).biUnion fun S ↦
      ({ω : Outcome X Y H N | Closed S ω} : Finset _)) : ℝ) ≤ Real.exp (-(2 * L)) * Ω := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (Real.exp (-(3 * L * s)) * Ω) fun S hS ↦ ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hS
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
      refine (avoid_few h hC0 hq1 hXY S).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hcross S h3 h2)
      rw [h4]
      calc 3 * L * s * (C * (q : ℝ) ^ 16) = 3 * L * (s * (C * (q : ℝ) ^ 16)) := by ring
        _ ≤ 40 * c / C * q * (s * (C * (q : ℝ) ^ 16)) := by gcongr
        _ = 40 * c * (q : ℝ) ^ 17 * s := by field_simp
        _ ≤ _ := by gcongr; norm_num
    · rw [nsmul_eq_mul]
      have h1 : (#((Fam s).filter fun S ↦ 2 * #S ≤ n) : ℝ) ≤ Real.exp (s * L) := by
        refine (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans ?_
        rw [card_powersetCard, Real.exp_nat_mul, hLbig]
        refine (Nat.cast_le.2 (Nat.choose_le_pow _ _)).trans ?_
        push_cast
        gcongr
        rw [← hn]; linarith
      calc _ ≤ Real.exp (s * L) * (Real.exp (-(3 * L * s)) * Ω) := by gcongr
        _ = Real.exp (-(2 * L) * s) * Ω := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
            nlinarith
  calc _ ≤ ∑ s ∈ Icc 1 n, (#(((Fam s).filter fun S ↦ 2 * #S ≤ n).biUnion fun S ↦
        ({ω : Outcome X Y H N | Closed S ω} : Finset _)) : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    _ ≤ (n : ℝ) * (Real.exp (-(2 * L)) * Ω) := by
        refine (sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
        rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ Real.exp L * (Real.exp (-(2 * L)) * Ω) := by gcongr; rw [hLbig]; linarith
    _ = Real.exp (-L) * Ω := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [Real.exp_neg, hLbig, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have : (1 : ℝ) ≤ (q : ℝ) ^ 20 := one_le_pow₀ q1
        linarith

end SlaterSeq
