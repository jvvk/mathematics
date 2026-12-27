import LeanProofs.CubeTiling.BatchState

/-!
# A batch together with its leftovers

The variables that the matching misses are assigned one at a time, with fallback positions.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {ι W : Type} [Fintype ι] [Fintype W]

theorem Spread.mono {N : ℕ} [NeZero N] {Q : Finset (ZMod N)} {α ω ω' : ℝ} {L L' : ℕ}
    (h : Spread Q α ω L) (hω : ω ≤ ω') (hL : L' ≤ L) : Spread Q α ω' L' := fun S h1 h2 =>
  (h S (h1.trans hL) h2).trans (mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg _))

/-- The cells that are not placed when the missed variables are missing. -/
theorem card_missing {c : W → ι → ℤ} {s : W × W → ℤ} {CG : Finset (W × W)} {A Ib A' : Finset ι}
    {K0 K1 : ℕ} (hB : BatchOK c s CG A Ib K0 K1) (hA : A ⊆ A') :
    #(placed c (A ∪ Ib) \ placed c A') ≤
      K0 * #(Ib.filter fun i => i ∉ A' ∧ (grp c A i).Nonempty) := by
  have : placed c (A ∪ Ib) \ placed c A' ⊆
      (Ib.filter fun i => i ∉ A' ∧ (grp c A i).Nonempty).biUnion fun i => grp c A i := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
    have h2' : ¬ In A' (c w) := fun h => h2 (mem_placed.2 h)
    obtain ⟨i, hi, h3⟩ := hB.one w (mem_placed.1 h1) fun h => h2' (h.mono hA)
    refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, fun h => h2' ?_, ⟨w, h3⟩⟩, h3⟩
    exact (grp_in h3).1.mono (Finset.insert_subset h hA)
  refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ K0 fun i hi =>
    hB.size i (mem_filter.1 hi).1).trans (by rw [mul_comm]))

theorem dd_le {c : W → ι → ℤ} (hc : ∀ w i, |c w i| ≤ 6) {s : W × W → ℤ} (hs : ∀ p, |s p| ≤ 1)
    (CG : Finset (W × W)) (q : CG × CG) (i : ι) : |dd c s CG q i| ≤ 24 := by
  have h : ∀ p : W × W, |frm c s p i| ≤ 12 := fun p => by
    unfold frm
    have h1 : |s p * c p.1 i| ≤ 1 * 6 := by
      rw [abs_mul]; exact mul_le_mul (hs p) (hc _ _) (abs_nonneg _) (by norm_num)
    have h2 := abs_sub (c p.2 i) (s p * c p.1 i)
    have h3 := hc p.2 i
    omega
  have h1 := h q.1; have h2 := h q.2
  have h3 := abs_sub (frm c s q.1 i) (frm c s q.2 i)
  simp only [dd, Pi.sub_apply]
  omega

set_option maxHeartbeats 1000000 in
theorem batch_full (K0 K1 : ℕ) (hK : 1 ≤ K0) {α0 θ ξ : ℝ} (hα0 : 0 < α0) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hξ : 0 < ξ) :
    ∃ ω > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N →
      ∀ {ι W : Type} [Fintype ι] [Fintype W] (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W))
        (A Ib : Finset ι) (t : ι → ZMod N) (Q F : Finset (ZMod N)) (α u : ℝ),
        6 * K0 * (u + K0 * ξ) ≤ θ ^ K0 / 4 → (∀ w i, |c w i| ≤ 6) → (∀ p, |s p| ≤ 1) → (#CG : ℝ) ≤ K0 * N → BatchOK c s CG A Ib K0 K1 →
        (∀ A', A ⊆ A' → A' ⊆ A ∪ Ib → ∀ i ∈ Ib, i ∉ A' → #(grp c A' i) ≤ K0 ∧ #(prs c A' i) ≤ K1) →
        St c A t → α0 ≤ α → α ≤ 1 → Spread Q α ω (2 * K0) → Spread F θ ω (2 * K0) → Disjoint Q F →
        (∀ w, In A (c w) → val t (c w) ∉ Q) →
        (#((placed c A).filter fun w => val t (c w) ∈ F) : ℝ) ≤ u * N →
        (#(placed c (A ∪ Ib) \ placed c A) : ℝ) ≤ α * N →
        (#(univ.filter fun q : CG × CG => dd c s CG q = 0) : ℝ) ≤ β * N ^ 2 →
        (#(coll (dd c s CG) A t) : ℝ) ≤ β * N ^ 2 →
        ∃ t' : ι → ZMod N, St c (A ∪ Ib) t' ∧ (∀ i ∈ A, t' i = t i) ∧
          (∀ w, In (A ∪ Ib) (c w) → ¬ In A (c w) → val t' (c w) ∈ Q ∨ val t' (c w) ∈ F) ∧
          (#((placed c (A ∪ Ib)).filter fun w => val t' (c w) ∈ F) : ℝ) ≤ (u + K0 * ξ) * N ∧
          (#(coll (dd c s CG) (A ∪ Ib) t') : ℝ) ≤ #(coll (dd c s CG) A t) + C * N := by
  have hK' : (1 : ℝ) ≤ K0 := by exact_mod_cast hK
  obtain ⟨b, hb⟩ : ∃ b, b = θ ^ K0 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  obtain ⟨ω, hω, β, hβ, C, hC, N0, H⟩ := batch_step K0 K1 hK hα0 hξ
  refine ⟨min ω (b / 4), by positivity, β, hβ, C * (24 * K0 ^ 2 + 1) + 24 * K0 ^ 2 / (b / 4),
    by positivity, max N0 ⌈12 * K1 / (b / 4)⌉₊, ?_⟩
  intro N _ hN ι W _ _ c s CG A Ib t Q F α u hsmall hc hs hCG hB hlate hS hα hα1 hQ hF hQF hfree hused htot heq
    hcoll
  have hNp : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 := (le_max_left _ _).trans hN
  have huN : 0 ≤ u * N := le_trans (Nat.cast_nonneg _) hused
  have hN2 : 12 * K1 ≤ b / 4 * N := by
    have := Nat.ceil_le.1 ((le_max_right _ _).trans hN)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hd := dd_le hc hs CG
  obtain ⟨A', t1, h1, h2, h3, h4, h5, h6, h7⟩ := H N hN1 c s CG A Ib t Q α hc hd hB hS hα hα1
    (hQ.mono (min_le_left _ _) le_rfl) hfree htot heq hcoll
  have hCG2 : (#CG : ℝ) ^ 2 ≤ K0 ^ 2 * N ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hCG 2
  have hused1 : (#((placed c A').filter fun w => val t1 (c w) ∈ F) : ℝ) ≤ u * N := by
    refine le_trans ?_ hused
    have : ((placed c A').filter fun w => val t1 (c w) ∈ F) ⊆
        (placed c A).filter fun w => val t (c w) ∈ F := by
      intro w hw
      obtain ⟨g1, g2⟩ := mem_filter.1 hw
      by_cases g3 : In A (c w)
      · refine mem_filter.2 ⟨mem_placed.2 g3, ?_⟩
        rwa [val_congr fun i hi => h4 i (by_contra fun h => hi (g3 i h))] at g2
      · exact absurd g2 (Finset.disjoint_left.1 hQF (h5 w (mem_placed.1 g1) g3))
    exact_mod_cast Finset.card_le_card this
  let l := (Ib \ A').toList
  have hAl : A' ∪ l.toFinset = A ∪ Ib := by
    simp only [l, Finset.toList_toFinset]
    ext i; simp only [mem_union, mem_sdiff]
    constructor
    · rintro (h | h)
      · exact mem_union.1 (h2 h)
      · exact Or.inr h.1
    · rintro (h | h)
      · exact Or.inl (h1 h)
      · by_cases h' : i ∈ A'
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
  have hmiss : (#(placed c (A ∪ Ib) \ placed c A') : ℝ) ≤ K0 * ξ * N := by
    have g1 : (#(placed c (A ∪ Ib) \ placed c A') : ℝ) ≤
        K0 * #(Ib.filter fun i => i ∉ A' ∧ (grp c A i).Nonempty) := by
      exact_mod_cast card_missing hB h1
    calc _ ≤ _ := g1
      _ ≤ K0 * (ξ * N) := by gcongr
      _ = _ := by ring
  have hgrow : ∀ B : Finset ι, A' ⊆ B → B ⊆ A ∪ Ib →
      (#(placed c B) : ℝ) - #(placed c A') ≤ K0 * ξ * N := by
    intro B hB1 hB2
    refine le_trans ?_ hmiss
    have g1 := Finset.card_sdiff_add_card_eq_card (placed_mono c hB1)
    have g2 : #(placed c B \ placed c A') ≤ #(placed c (A ∪ Ib) \ placed c A') :=
      Finset.card_le_card (sdiff_subset_sdiff (placed_mono c hB2) subset_rfl)
    have g1' : (#(placed c B \ placed c A') : ℝ) + #(placed c A') = #(placed c B) := by
      exact_mod_cast g1
    have g2' : (#(placed c B \ placed c A') : ℝ) ≤ #(placed c (A ∪ Ib) \ placed c A') := by
      exact_mod_cast g2
    linarith
  obtain ⟨t', r1, r2, r3, r4⟩ := greedy_run hc hd h3 (hF.mono (min_le_right _ _) le_rfl)
    (a := b / 4 * N) (by positivity) hused1 l (Finset.nodup_toList _) (fun i hi => by
      simp only [l, Finset.mem_toList, mem_sdiff] at hi; exact hi.2) (by
      intro l1 i l2 hl
      have g0 : l.Nodup := Finset.nodup_toList _
      have gi : i ∈ Ib \ A' := by
        have : i ∈ l := by rw [hl]; simp
        simpa [l] using this
      have gl : l1.toFinset ⊆ Ib := by
        intro j hj
        have : j ∈ l := by rw [hl]; simp [List.mem_toFinset.1 hj]
        simp only [l, Finset.mem_toList, mem_sdiff] at this; exact this.1
      have gn : i ∉ l1.toFinset := by
        rw [hl] at g0
        intro hj
        exact (List.nodup_append.1 g0).2.2 i (List.mem_toFinset.1 hj) i (by simp) rfl
      have g1 : A' ∪ l1.toFinset ⊆ A ∪ Ib := union_subset h2 (gl.trans subset_union_right)
      obtain ⟨g2, g3⟩ := hlate (A' ∪ l1.toFinset) (h1.trans subset_union_left) g1 i
        (mem_sdiff.1 gi).1 (by simp only [mem_union, not_or]; exact ⟨(mem_sdiff.1 gi).2, gn⟩)
      refine ⟨by omega, ?_⟩
      have g4 := hgrow _ subset_union_left g1
      have g4' : (0 : ℝ) ≤ (#(placed c (A' ∪ l1.toFinset)) : ℝ) - #(placed c A') := by
        have : (#(placed c A') : ℝ) ≤ #(placed c (A' ∪ l1.toFinset)) := by
          exact_mod_cast Finset.card_le_card (placed_mono c subset_union_left)
        linarith
      have g2' : (#(grp c (A' ∪ l1.toFinset) i) : ℝ) ≤ K0 := by exact_mod_cast g2
      have g3' : (#(prs c (A' ∪ l1.toFinset) i) : ℝ) ≤ K1 := by exact_mod_cast g3
      have g5 : b ≤ θ ^ #(grp c (A' ∪ l1.toFinset) i) := by
        rw [hb]; exact pow_le_pow_of_le_one hθ.le hθ1 g2
      have g6 : 6 * (#(grp c (A' ∪ l1.toFinset) i) : ℝ) *
          (u * N + (#(placed c (A' ∪ l1.toFinset)) - #(placed c A'))) ≤ b / 4 * N := by
        calc _ ≤ 6 * (K0 : ℝ) * (u * N + K0 * ξ * N) := by gcongr
          _ = 6 * K0 * (u + K0 * ξ) * N := by ring
          _ ≤ _ := by rw [hb]; gcongr
      have g7 : b * N ≤ θ ^ #(grp c (A' ∪ l1.toFinset) i) * N := by gcongr
      linarith)
  rw [hAl] at r1 r3 r4
  refine ⟨t', r1, fun i hi => (r2 i (h1 hi)).trans (h4 i hi), fun w g1 g2 => ?_, ?_, ?_⟩
  · by_cases g3 : In A' (c w)
    · left
      rw [val_congr fun i hi => r2 i (by_contra fun h => hi (g3 i h))]
      exact h5 w g3 g2
    · exact Or.inr (r3 w (mem_placed.2 g1) fun h => g3 (mem_placed.1 h))
  · have g1 : (placed c (A ∪ Ib)).filter (fun w => val t' (c w) ∈ F) ⊆
        ((placed c A').filter fun w => val t1 (c w) ∈ F) ∪ (placed c (A ∪ Ib) \ placed c A') := by
      intro w hw
      obtain ⟨g1, g2⟩ := mem_filter.1 hw
      by_cases g3 : w ∈ placed c A'
      · refine mem_union_left _ (mem_filter.2 ⟨g3, ?_⟩)
        rwa [val_congr fun i hi => r2 i (by_contra fun h => hi (mem_placed.1 g3 i h))] at g2
      · exact mem_union_right _ (mem_sdiff.2 ⟨g1, g3⟩)
    have g2 : (#((placed c (A ∪ Ib)).filter fun w => val t' (c w) ∈ F) : ℝ) ≤
        #((placed c A').filter fun w => val t1 (c w) ∈ F) + #(placed c (A ∪ Ib) \ placed c A') := by
      exact_mod_cast (Finset.card_le_card g1).trans (Finset.card_union_le _ _)
    linarith
  · have g1 : (#(dec (dd c s CG) (A ∪ Ib)) : ℝ) ≤ K0 ^ 2 * N ^ 2 := by
      refine le_trans ?_ hCG2
      have := Finset.card_le_univ (dec (dd c s CG) (A ∪ Ib))
      rw [Fintype.card_prod, Fintype.card_coe] at this
      rw [pow_two]; exact_mod_cast this
    have g2 : (0 : ℝ) ≤ #(dec (dd c s CG) A') := Nat.cast_nonneg _
    have g3 : (#(coll (dd c s CG) (A ∪ Ib) t') : ℝ) ≤
        #(coll (dd c s CG) A' t1) + 24 * K0 ^ 2 / (b / 4) * N := by
      have g4 : b / 4 * N * #(coll (dd c s CG) (A ∪ Ib) t') ≤
          b / 4 * N * (#(coll (dd c s CG) A' t1) + 24 * K0 ^ 2 / (b / 4) * N) := by
        have : b / 4 * N * (#(coll (dd c s CG) A' t1) + 24 * K0 ^ 2 / (b / 4) * N) =
            b / 4 * N * #(coll (dd c s CG) A' t1) + 24 * (K0 ^ 2 * N ^ 2) := by field_simp
        rw [this]; linarith
      exact le_of_mul_le_mul_left g4 (by positivity)
    have g5 : C * (24 * (#CG : ℝ) ^ 2 / N + 1) ≤ C * (24 * K0 ^ 2 + 1) * N := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have : 24 * (#CG : ℝ) ^ 2 / N ≤ 24 * K0 ^ 2 * N := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    linarith

end CubeTiling
