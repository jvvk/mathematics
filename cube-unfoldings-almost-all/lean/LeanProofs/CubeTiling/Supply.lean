import LeanProofs.CubeTiling.Almost

/-!
# Choosing a value that puts several expressions in distinct available slots
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M : ℕ} [NeZero M]

/-- `n z = c` has at most `n` solutions. -/
theorem card_mul_eq (n : ℕ) (hn : 0 < n) (c : ZMod M) :
    #(univ.filter fun z : ZMod M => (n : ZMod M) * z = c) ≤ n := by
  classical
  rcases (univ.filter fun z : ZMod M => (n : ZMod M) * z = c).eq_empty_or_nonempty with h | ⟨z0, h0⟩
  · rw [h]; simp
  · refine le_trans ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod M) hn)
    refine Finset.card_le_card_of_injOn (fun z => z - z0) (fun z hz => ?_)
      fun a _ b _ h => sub_left_injective h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hz h0 ⊢
    rw [nsmul_eq_mul, mul_sub, hz, h0, sub_self]

/-- **Supply.** At most eight expressions `a z + b` with `a ∈ {1,2}` can be put into distinct slots
of `R` outside a small set `F`. -/
theorem supply {R : ZMod M → ℝ} {r ω : ℝ} (hR : Reg R r ω) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℕ × ZMod M) (hφ : Function.Injective φ)
    (ha : ∀ i, (φ i).1 = 1 ∨ (φ i).1 = 2) (hc : Fintype.card ι ≤ 8) (F : Finset (ZMod M))
    (hF : 16 * (#F : ℝ) + 320 < (r ^ 8 - ω) * M) :
    ∃ z : ZMod M, (∀ i, R ((φ i).1 * z + (φ i).2) = 1 ∧ ((φ i).1 * z + (φ i).2 : ZMod M) ∉ F) ∧
      ∀ i j, i ≠ j → ¬ Same ((φ i).1 * z + (φ i).2 : ZMod M) ((φ j).1 * z + (φ j).2) := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let v : ι → ZMod M → ZMod M := fun i z => (φ i).1 * z + (φ i).2
  let good := univ.filter fun z : ZMod M => ∀ i, R (v i z) = 1
  let bad1 : ι → Finset (ZMod M) := fun i => univ.filter fun z => v i z ∈ F
  let bad2 : ι × ι → Finset (ZMod M) := fun q =>
    if q.1 = q.2 then ∅ else univ.filter fun z => Same (v q.1 z) (v q.2 z)
  have hgood : (r ^ 8 - ω) * M ≤ #good := by
    have h1 := hR.prod (univ.image φ) (Finset.card_image_le.trans (by simpa using hc))
      (by simpa using ha)
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ] at h1
    have h2 : ∀ z, ∏ a ∈ univ.image φ, R ((a.1 : ZMod M) * z + a.2) =
        if (∀ i, R (v i z) = 1) then 1 else 0 := by
      intro z
      rw [Finset.prod_image fun a _ b _ h => hφ h]
      split_ifs with h
      · exact Finset.prod_eq_one fun i _ => h i
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (mem_univ i) ((hR.zero_one _).resolve_right hi)
    simp only [h2, avg, ZMod.card, Finset.sum_boole] at h1
    have h3 : r ^ 8 ≤ r ^ Fintype.card ι := pow_le_pow_of_le_one hr0 hr1 hc
    have h4 : r ^ 8 - ω ≤ (#good : ℝ) / M := by have := (abs_le.1 h1).1; simp only [good]; linarith
    rwa [le_div_iff₀ hM] at h4
  have hb1 : ∀ i, #(bad1 i) ≤ 2 * #F := by
    intro i
    have : bad1 i ⊆ F.biUnion fun c => univ.filter fun z : ZMod M =>
        ((φ i).1 : ZMod M) * z = c - (φ i).2 := by
      intro z hz
      simp only [bad1, mem_filter, mem_univ, true_and] at hz
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨_, hz, by simp [v]⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 2 fun c _ => ?_).trans
      (by rw [mul_comm]))
    refine (card_mul_eq _ ?_ _).trans ?_ <;> rcases ha i with h | h <;> rw [h] <;> norm_num
  have hb2 : ∀ q, #(bad2 q) ≤ 5 := by
    rintro ⟨i, j⟩
    simp only [bad2]
    split_ifs with hij
    · simp
    · have : (univ.filter fun z => Same (v i z) (v j z)) ⊆
          (univ.filter fun z => v i z = v j z) ∪
          univ.filter fun z : ZMod M => (((φ i).1 + (φ j).1 : ℕ) : ZMod M) * z =
            -1 - (φ i).2 - (φ j).2 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
        rcases hz with h | h
        · left; exact h
        · right; push_cast; simp only [v] at h; linear_combination h
      have c1 : #(univ.filter fun z => v i z = v j z) ≤ 1 := by
        refine Finset.card_le_one.2 fun z hz w hw => ?_
        simp only [mem_filter, mem_univ, true_and, v] at hz hw
        have hne : φ i ≠ φ j := fun h => hij (hφ h)
        rcases ha i with h | h <;> rcases ha j with g | g <;> rw [h, g] at hz hw <;> push_cast at hz hw
        · exact absurd (Prod.ext (h.trans g.symm) (add_left_cancel hz)) hne
        · linear_combination hw - hz
        · linear_combination hz - hw
        · exact absurd (Prod.ext (h.trans g.symm) (add_left_cancel hz)) hne
      have c2 := card_mul_eq ((φ i).1 + (φ j).1) (by rcases ha i with h | h <;> omega)
        (-1 - (φ i).2 - (φ j).2)
      have c3 : (φ i).1 + (φ j).1 ≤ 4 := by rcases ha i with h | h <;> rcases ha j with g | g <;> omega
      refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
      omega
  let bad := (univ.biUnion bad1) ∪ univ.biUnion bad2
  have hbad : #bad ≤ 16 * #F + 320 := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.card_biUnion_le_card_mul _ _ (2 * #F) fun i _ => hb1 i).trans ?_
      rw [Finset.card_univ]; nlinarith
    · refine (Finset.card_biUnion_le_card_mul _ _ 5 fun i _ => hb2 i).trans ?_
      rw [Finset.card_univ, Fintype.card_prod]; nlinarith
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ good, z ∉ bad := by
    by_contra hcon
    push_neg at hcon
    have h1 : (#good : ℝ) ≤ 16 * #F + 320 := by
      exact_mod_cast (Finset.card_le_card hcon).trans hbad
    linarith
  simp only [good, mem_filter, mem_univ, true_and] at hz
  simp only [bad, bad1, bad2, mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists,
    mem_filter] at hz'
  refine ⟨z, fun i => ⟨hz i, hz'.1 i⟩, fun i j hij => ?_⟩
  have := hz'.2 (i, j)
  simpa [hij] using this

end CubeTiling
