import Mathlib

/-!
# A sparse bipartite graph with a robust matching property (Lemma 6.2)

Only the number of edges is bounded, not the degrees: that is all the application needs, and it
allows independent random functions in place of random injections.
-/

namespace CubeTiling

open Finset

/-- `C(n,s) ≤ (e n / s)^s`. -/
theorem choose_le_exp (n s : ℕ) (hs : 0 < s) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * n / s) ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  have h2 := Real.pow_div_factorial_le_exp (s : ℝ) hs'.le s
  have h3 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  rw [div_le_iff₀ h3] at h2
  refine h1.trans ?_
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ h3 (by positivity)]
  nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) s]

/-- Random functions expand: every set of `s ≤ 4b/5` elements has at least `s` neighbours. -/
theorem expand (a b : ℕ) (hab : a ≤ 2 * b) : ∃ f : Fin 30 → Fin a → Fin b,
    ∀ S : Finset (Fin a), 5 * #S ≤ 4 * b → #S ≤ #(univ.biUnion fun i => S.image (f i)) := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : a = 0 := by omega
    subst this
    exact ⟨fun _ x => x.elim0, fun S _ => by simp [Finset.eq_empty_of_isEmpty S]⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_contra hcon
  push_neg at hcon
  -- functions sending `S` into `T`
  let bad : Finset (Fin a) → Finset (Fin b) → Finset (Fin 30 × Fin a → Fin b) := fun S T =>
    Fintype.piFinset fun q => if q.2 ∈ S then T else univ
  have hbad : ∀ S T, #(bad S T) * b ^ (30 * #S) = #T ^ (30 * #S) * b ^ (30 * a) := by
    intro S T
    have h1 : #(bad S T) = #T ^ (30 * #S) * b ^ (30 * (a - #S)) := by
      rw [Fintype.card_piFinset, Fintype.prod_prod_type]
      have : ∀ x : Fin 30, ∏ y : Fin a, #(if y ∈ S then T else univ) =
          #T ^ #S * b ^ (a - #S) := by
        intro x
        have : ∀ y : Fin a, #(if y ∈ S then T else univ) = if y ∈ S then #T else b := fun y => by
          split_ifs <;> simp
        simp only [this]
        rw [Finset.prod_ite]
        simp only [Finset.prod_const]
        congr 2
        · congr 1; ext; simp
        · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          simp
      refine (Finset.prod_congr rfl fun x _ => this x).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (#S), mul_comm (a - #S)]
    have hS : #S ≤ a := by simpa using Finset.card_le_univ S
    rw [h1, mul_assoc, ← pow_add]
    congr 2; omega
  let s0 := 4 * b / 5
  have hcover : (univ : Finset (Fin 30 × Fin a → Fin b)) ⊆
      (Finset.Icc 1 s0).biUnion fun s => (univ.powersetCard s).biUnion fun S =>
        (univ.powersetCard s).biUnion fun T => bad S T := by
    intro g _
    obtain ⟨S, h1, h2⟩ := hcon fun i x => g (i, x)
    have hsb : #S ≤ b := by omega
    obtain ⟨T, hT1, hT2⟩ := Finset.exists_superset_card_eq h2.le (by simpa using hsb)
    simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
    refine ⟨#S, ⟨by omega, by omega⟩, S, rfl, T, hT2, ?_⟩
    simp only [bad, Fintype.mem_piFinset]
    rintro ⟨i, x⟩
    split_ifs with hx
    · exact hT1 (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hx⟩)
    · exact mem_univ _
  have hreal : ∀ s ∈ Finset.Icc 1 s0, (#((univ.powersetCard s).biUnion fun S =>
      (univ.powersetCard s).biUnion fun T => bad S T) : ℝ) ≤ (1 / 4) ^ s * b ^ (30 * a) := by
    intro s hs
    rw [mem_Icc] at hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs.1
    have hsb : (s : ℝ) / b ≤ 4 / 5 := by
      rw [div_le_div_iff₀ hb' (by norm_num)]
      have : s * 5 ≤ 4 * b := by omega
      exact_mod_cast this
    have h1 : (#((univ.powersetCard s).biUnion fun S =>
        (univ.powersetCard s).biUnion fun T => bad S T) : ℝ) ≤
        a.choose s * (b.choose s * ((s / b) ^ (30 * s) * b ^ (30 * a))) := by
      have hB : ∀ S ∈ (univ : Finset (Fin a)).powersetCard s,
          ∀ T ∈ (univ : Finset (Fin b)).powersetCard s,
          (#(bad S T) : ℝ) = (s / b) ^ (30 * s) * b ^ (30 * a) := by
        intro S hS T hT
        rw [mem_powersetCard] at hS hT
        have := hbad S T
        rw [hS.2, hT.2] at this
        have h2 : (#(bad S T) : ℝ) * b ^ (30 * s) = s ^ (30 * s) * b ^ (30 * a) := by
          exact_mod_cast this
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
        exact h2
      calc _ ≤ ∑ S ∈ (univ : Finset (Fin a)).powersetCard s,
            ∑ T ∈ (univ : Finset (Fin b)).powersetCard s, (#(bad S T) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun S _ => Finset.card_biUnion_le)
        _ = _ := by
            rw [Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => hB S hS T hT]
            simp [Finset.card_powersetCard]
    have ha : (a : ℝ) ≤ 2 * b := by exact_mod_cast hab
    have he : Real.exp 1 ^ 2 ≤ 8 := by
      have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
    have h2 : (a.choose s : ℝ) * (b.choose s * (s / b) ^ (30 * s)) ≤ (1 / 4) ^ s := by
      calc _ ≤ (Real.exp 1 * a / s) ^ s * ((Real.exp 1 * b / s) ^ s * (s / b) ^ (30 * s)) := by
            gcongr
            · exact choose_le_exp a s hs.1
            · exact choose_le_exp b s hs.1
        _ = (Real.exp 1 ^ 2 * (a / b) * (s / b) ^ 28) ^ s := by
            rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp
        _ ≤ _ := by
            refine pow_le_pow_left₀ (by positivity) ?_ s
            calc _ ≤ 8 * 2 * (4 / 5 : ℝ) ^ 28 := by
                  gcongr
                  rw [div_le_iff₀ hb']; exact ha
              _ ≤ _ := by norm_num
    calc _ ≤ _ := h1
      _ = (a.choose s : ℝ) * (b.choose s * (s / b) ^ (30 * s)) * b ^ (30 * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcard : (b : ℝ) ^ (30 * a) ≤ ∑ s ∈ Finset.Icc 1 s0, (1 / 4 : ℝ) ^ s * b ^ (30 * a) := by
    have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 : #(univ : Finset (Fin 30 × Fin a → Fin b)) = b ^ (30 * a) := by simp
    rw [h2] at h1
    refine le_trans ?_ (Finset.sum_le_sum hreal)
    exact_mod_cast h1
  have hgeo : ∑ s ∈ Finset.Icc 1 s0, (1 / 4 : ℝ) ^ s ≤ 1 / 3 := by
    have : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ s = 1 / 3 - 1 / 3 * (1 / 4) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    rw [this]
    have : (0 : ℝ) ≤ (1 / 4) ^ s0 := by positivity
    linarith
  rw [← Finset.sum_mul] at hcard
  have : (0 : ℝ) < b ^ (30 * a) := by positivity
  nlinarith

/-- **Lemma 6.2.** `X` has `u` elements, `Y` has `y`, the left side has `n`. For each `X' ⊆ X` with
`|X'| + y = n` there is a perfect matching inside `E` from the left side to `X' ∪ Y`. -/
theorem robust (u y n : ℕ) (h1 : 2 * u ≤ y) (h2 : y ≤ n) (h3 : n ≤ y + u)
    (h0 : 3 ≤ n) :
    ∃ E : Finset (Fin n × (Fin u ⊕ Fin y)), #E ≤ 30 * (n + u + y) ∧
      ∀ X' : Finset (Fin u), #X' + y = n →
        ∃ f : Fin n → Fin u ⊕ Fin y, Function.Injective f ∧ (∀ l, (l, f l) ∈ E) ∧
          ∀ l x, f l = Sum.inl x → x ∈ X' := by
  classical
  obtain ⟨f1, hf1⟩ := expand n y (by omega)
  obtain ⟨f2, hf2⟩ := expand (u + y) n (by omega)
  let c : Fin u ⊕ Fin y ≃ Fin (u + y) := finSumFinEquiv
  let E1 : Finset (Fin n × (Fin u ⊕ Fin y)) :=
    univ.image fun q : Fin 30 × Fin n => (q.2, Sum.inr (f1 q.1 q.2))
  let E2 : Finset (Fin n × (Fin u ⊕ Fin y)) :=
    univ.image fun q : Fin 30 × (Fin u ⊕ Fin y) => (f2 q.1 (c q.2), q.2)
  refine ⟨E1 ∪ E2, ?_, fun X' hX' => ?_⟩
  · refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    simp; ring_nf; rfl
  · let T : Finset (Fin u ⊕ Fin y) := univ.filter fun s => ∀ x, s = Sum.inl x → x ∈ X'
    have hT : #T = n := by
      have : T = X'.disjSum univ := by
        ext s; rcases s with x | x <;> simp [T]
      rw [this, Finset.card_disjSum]; simpa using hX'
    let t : Fin n → Finset (Fin u ⊕ Fin y) := fun l => T.filter fun s => (l, s) ∈ E1 ∪ E2
    have hall : ∀ S : Finset (Fin n), #S ≤ #(S.biUnion t) := by
      intro S
      by_cases hS : 5 * #S ≤ 4 * y
      · refine (hf1 S hS).trans ?_
        refine Finset.card_le_card_of_injOn (fun v => Sum.inr v) (fun v hv => ?_)
          fun a _ b _ h => Sum.inr_injective h
        simp only [coe_biUnion, Set.mem_iUnion, mem_coe, mem_image] at hv
        obtain ⟨i, _, l, hl, rfl⟩ := hv
        simp only [mem_coe, mem_biUnion, t, mem_filter, mem_union]
        exact ⟨l, hl, by simp [T], Or.inl (mem_image.2 ⟨(i, l), mem_univ _, rfl⟩)⟩
      · by_contra hcon
        push_neg at hcon
        let Q := T \ S.biUnion t
        have hQ : n - #S < #Q := by
          have h4 : #T - #(S.biUnion t) ≤ #Q := Finset.le_card_sdiff _ _
          have h5 : #S ≤ n := by simpa using Finset.card_le_univ S
          omega
        obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq (s := Q) (n := n - #S + 1) (by omega)
        have h6 : 5 * #(Q'.image c) ≤ 4 * n := by
          rw [Finset.card_image_of_injective _ c.injective, hQc]
          omega
        have h7 := hf2 (Q'.image c) h6
        rw [Finset.card_image_of_injective _ c.injective, hQc] at h7
        have h8 : (univ.biUnion fun i => (Q'.image c).image (f2 i)) ⊆ univ \ S := by
          intro l hl
          simp only [mem_biUnion, mem_univ, true_and, mem_image] at hl
          obtain ⟨i, _, ⟨s, hs, rfl⟩, rfl⟩ := hl
          rw [mem_sdiff]
          refine ⟨mem_univ _, fun hlS => ?_⟩
          have h9 := mem_sdiff.1 (hQ' hs)
          refine h9.2 (mem_biUnion.2 ⟨_, hlS, mem_filter.2 ⟨h9.1, mem_union_right _ ?_⟩⟩)
          exact mem_image.2 ⟨(i, s), mem_univ _, rfl⟩
        have h9 := Finset.card_le_card h8
        rw [Finset.card_sdiff_of_subset (subset_univ _)] at h9
        simp only [Finset.card_univ, Fintype.card_fin] at h9
        omega
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    refine ⟨f, hf, fun l => (mem_filter.1 (hft l)).2, fun l x h => ?_⟩
    have := (mem_filter.1 (hft l)).1
    simp only [T, mem_filter, mem_univ, true_and] at this
    exact this x h

end CubeTiling
