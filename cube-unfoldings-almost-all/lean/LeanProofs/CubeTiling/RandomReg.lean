import LeanProofs.CubeTiling.Colouring
import LeanProofs.CubeTiling.Positions
import LeanProofs.CubeTiling.HiddenFinal

/-!
# A random set of slots is regular (Lemma 4.2)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree RandomTree.Colour
open scoped Classical

variable {N : ℕ} [NeZero N] {Col : Type} [Fintype Col]

/-- The set of slots whose position has a colour in `K`. -/
def slotSet (K : Finset Col) (χ : ZMod N → Col) (z : ZMod (2 * N)) : ℝ :=
  if χ (posn z) ∈ K then 1 else 0

theorem pow_exp_small (C c δ : ℝ) (k : ℕ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → C * (N : ℝ) ^ k * exp (-(c * N)) ≤ δ := by
  have a := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hs : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have b := ((a.comp hs).const_mul (C / c ^ k)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at b
  obtain ⟨N0, h⟩ := Filter.eventually_atTop.1 (b.eventually (gt_mem_nhds hδ))
  refine ⟨N0, fun N hN => (le_of_eq ?_).trans (h N hN).le⟩
  simp only [Function.comp, mul_pow]
  field_simp

theorem exp_weaken {b X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    2 * exp (-(b ^ 2 / X)) ≤ 2 * exp (-(b ^ 2 / Y)) := by
  have : b ^ 2 / Y ≤ b ^ 2 / X := div_le_div_of_nonneg_left (sq_nonneg b) hX hXY
  have := exp_le_exp.2 (neg_le_neg this)
  linarith

/-- The products in Definition 4.1. -/
theorem prod_tail (p : Law Col) (K : Finset Col) {l : ℕ} (hl : 0 < l) (hl8 : l ≤ 8)
    (x : Fin l → Fin 2 × ZMod (2 * N)) (hx : Function.Injective x) {b : ℝ} (hb : 0 ≤ b) :
    prob (product fun _ : ZMod N => p) (fun χ => 320 + b ≤
      |(∑ z, ∏ i, slotSet K χ ((((x i).1 : ℕ) + 1 : ℕ) * z + (x i).2)) -
        classProb p K ^ l * (2 * N)|) ≤ 2 * exp (-(b ^ 2 / (2048 * N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : ∀ i, ((x i).1 : ℕ) + 1 = 1 ∨ ((x i).1 : ℕ) + 1 = 2 := fun i => by
    have := (x i).1.isLt; omega
  let e : Fin l → ZMod (2 * N) → ZMod N := fun i z =>
    posn ((((x i).1 : ℕ) + 1 : ℕ) * z + (x i).2)
  have hE : (#(univ.filter fun z => ¬ Function.Injective fun i => e i z) : ℝ) ≤ 320 := by
    have h1 : (univ.filter fun z => ¬ Function.Injective fun i => e i z) ⊆
        (univ : Finset (Fin l × Fin l)).biUnion fun q => univ.filter fun z =>
          q.1 ≠ q.2 ∧ e q.1 z = e q.2 z := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hz
      obtain ⟨i, j, h, hij⟩ := hz
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨(i, j), hij, h⟩
    have h2 : #(univ.filter fun z => ¬ Function.Injective fun i => e i z) ≤ 320 := by
      refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 5 ?_).trans ?_)
      · rintro ⟨i, j⟩ -
        by_cases hij : i = j
        · simp [hij]
        · refine le_trans (Finset.card_le_card ?_) (same_card (b := (x i).2) (b' := (x j).2)
            (ha i) (ha j) ?_)
          · intro z hz
            simp only [mem_filter, mem_univ, true_and] at hz ⊢
            exact posn_same.1 hz.2
          · intro h
            apply hij; apply hx
            have h3 := (Prod.ext_iff.1 h).1
            have h4 := (Prod.ext_iff.1 h).2
            simp only at h3 h4
            exact Prod.ext (Fin.ext (by omega)) h4
      · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; nlinarith
    exact_mod_cast h2
  have h1 := expr_tail p K e (fun _ => (1 : ℝ)) (by simp) (D := 4) (fun i q => posn_card (ha i) q)
    hE hb hl (by norm_num) Fintype.card_pos
  rw [ZMod.card] at h1
  refine le_trans (prob_mono _ fun χ h => ?_) (h1.trans ?_)
  · refine h.trans (le_of_eq ?_)
    congr 2
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [one_mul]
      by_cases hc : ∀ i, χ (e i z) ∈ K
      · rw [if_pos hc]; exact Finset.prod_eq_one fun i _ => if_pos (hc i)
      · rw [if_neg hc]
        push Not at hc
        obtain ⟨i, hi⟩ := hc
        exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
    · simp [ZMod.card]
  · have hl' : (l : ℝ) ≤ 8 := by exact_mod_cast hl8
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have h2 : ((l : ℝ) * (4 : ℕ)) ^ 2 ≤ 1024 := by push_cast; nlinarith
    exact exp_weaken (by positivity) (by nlinarith)

/-- The characters in Definition 4.1; `ψ` is the real or imaginary part of a character. -/
theorem char_tail (p : Law Col) (K : Finset Col) (ψ : ZMod (2 * N) → ℝ) (hψ : ∀ z, |ψ z| ≤ 1)
    (h0 : ∑ z, ψ z = 0) {b : ℝ} (hb : 0 ≤ b) :
    prob (product fun _ : ZMod N => p) (fun χ => b ≤ |∑ z, slotSet K χ z * ψ z|) ≤
      2 * exp (-(b ^ 2 / (2048 * N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := expr_tail p K (l := 1) (fun _ z => posn (N := N) z) ψ hψ (D := 4)
    (fun _ q => by simpa using posn_card (N := N) (a := 1) (b := 0) (Or.inl rfl) q) (E := 0) (by
      have : (univ.filter fun z : ZMod (2 * N) =>
          ¬ Function.Injective fun _ : Fin 1 => posn z) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun z _ h => h (Function.injective_of_subsingleton _)
      rw [this]; simp) hb one_pos (by norm_num) Fintype.card_pos
  rw [ZMod.card] at h1
  refine le_trans (prob_mono _ fun χ h => ?_) (h1.trans ?_)
  · rw [h0, mul_zero, sub_zero, zero_add]
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm]
    congr 1
    unfold slotSet
    exact if_congr (by simp) rfl rfl
  · exact exp_weaken (by positivity) (by push_cast; nlinarith)

/-- **Lemma 4.2.** -/
theorem reg_good {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ {Col : Type} [Fintype Col] (p : Law Col)
      (K : Finset Col),
      prob (product fun _ : ZMod N => p) (fun χ => ¬ Reg (slotSet K χ) (classProb p K) ω) ≤ η := by
  obtain ⟨N1, hN1⟩ := pow_exp_small (2 * (9 * 4 ^ 8)) (ω ^ 2 / 2048) (η / 2) 8 (by positivity)
    (by positivity)
  obtain ⟨N2, hN2⟩ := pow_exp_small (2 * 4) (ω ^ 2 / 2048) (η / 2) 1 (by positivity)
    (by positivity)
  refine ⟨max (max N1 N2) ⌈320 / ω⌉₊, fun N _ hN Col _ p K => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hA, hB⟩, hC⟩ := hN
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hC' : 320 ≤ ω * N := by
    have := Nat.ceil_le.1 hC; rwa [div_le_iff₀ hω, mul_comm] at this
  have hωN : 0 ≤ ω * N := by positivity
  let P := product fun _ : ZMod N => p
  let W := 2 * exp (-((ω * N) ^ 2 / (2048 * N)))
  have hW : W = 2 * exp (-(ω ^ 2 / 2048 * N)) := by
    simp only [W]; congr 3; field_simp
  -- products
  let ι := (l : Fin 9) × (Fin l.1 → Fin 2 × ZMod (2 * N))
  let V : ι → (ZMod N → Col) → Prop := fun q χ => 0 < q.1.1 ∧ Function.Injective q.2 ∧ 320 + ω * N ≤
      |(∑ z, ∏ i, slotSet K χ ((((q.2 i).1 : ℕ) + 1 : ℕ) * z + (q.2 i).2)) -
        classProb p K ^ q.1.1 * (2 * N)|
  have hV : ∀ q, prob P (V q) ≤ W := by
    rintro ⟨l, x⟩
    by_cases h : 0 < l.1 ∧ Function.Injective x
    · exact (prob_mono _ fun χ h' => h'.2.2).trans
        (prod_tail p K h.1 (by have := l.2; omega) x h.2 hωN)
    · rw [prob_false P fun χ h' => h ⟨h'.1, h'.2.1⟩]; positivity
  have hι : (Fintype.card ι : ℝ) ≤ 9 * (4 * N) ^ 8 := by
    have h1 : Fintype.card ι = ∑ l : Fin 9, (2 * (2 * N)) ^ l.1 := by
      simp only [ι, Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        ZMod.card]
    have hNn : 1 ≤ 2 * (2 * N) := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
    have h2 : Fintype.card ι ≤ 9 * (4 * N) ^ 8 := by
      rw [h1]
      refine (Finset.sum_le_card_nsmul _ _ ((4 * N) ^ 8) fun l _ => ?_).trans (by simp)
      rw [show 4 * N = 2 * (2 * N) by ring]
      exact Nat.pow_le_pow_right hNn (by have := l.2; omega)
    exact_mod_cast h2
  -- characters
  let κ := Bool × AddChar (ZMod (2 * N)) ℂ
  let ψ : κ → ZMod (2 * N) → ℝ := fun q z => if q.1 then (q.2 z).re else (q.2 z).im
  let U : κ → (ZMod N → Col) → Prop := fun q χ => q.2 ≠ 1 ∧ ω * N ≤ |∑ z, slotSet K χ z * ψ q z|
  have hU : ∀ q, prob P (U q) ≤ W := by
    rintro ⟨b, f⟩
    by_cases h : f = 1
    · rw [prob_false P fun χ h' => h'.1 h]; positivity
    · refine (prob_mono _ fun χ h' => h'.2).trans (char_tail p K _ (fun z => ?_) ?_ hωN)
      · have h1 : ‖f z‖ = 1 := AddChar.norm_apply f z
        cases b
        · simpa [ψ, h1] using Complex.abs_im_le_norm (f z)
        · simpa [ψ, h1] using Complex.abs_re_le_norm (f z)
      · have h1 : ∑ z, f z = 0 := AddChar.sum_eq_zero_of_ne_one h
        cases b
        · simpa [ψ] using congrArg Complex.im h1
        · simpa [ψ] using congrArg Complex.re h1
  have hκ : (Fintype.card κ : ℝ) = 4 * N := by
    simp only [κ, Fintype.card_prod, Fintype.card_bool, AddChar.card_eq, ZMod.card]
    push_cast; ring
  refine (prob_mono P (V := fun χ => (∃ q, V q χ) ∨ ∃ q, U q χ) ?_).trans ((prob_or P _ _).trans ?_)
  · intro χ hχ
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    refine hχ ⟨fun z => ?_, fun z => ?_, fun S hS haS => ?_, fun f hf => ?_⟩
    · unfold slotSet; split_ifs <;> simp
    · unfold slotSet; rw [posn_reflect]
    · have hM : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by push_cast; positivity
      rcases Nat.eq_zero_or_pos #S with h0 | hpos
      · rw [Finset.card_eq_zero] at h0
        subst h0
        simp only [Finset.prod_empty, Finset.card_empty, pow_zero, avg_const, sub_self, abs_zero]
        exact hω.le
      let en := S.equivFin.symm
      let x : Fin #S → Fin 2 × ZMod (2 * N) := fun i => (if (en i).1.1 = 1 then 0 else 1, (en i).1.2)
      have hx1 : ∀ i, ((x i).1 : ℕ) + 1 = (en i).1.1 := fun i => by
        simp only [x]
        rcases haS _ (en i).2 with h | h <;> simp [h]
      have hx : Function.Injective x := by
        intro i j h
        apply en.injective
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext_iff.1 h).2
        rw [← hx1 i, ← hx1 j, h]
      have h1 := fun h' => c1 ⟨⟨#S, Nat.lt_succ_of_le hS⟩, x⟩ ⟨hpos, hx, h'⟩
      have h2 := not_le.1 h1
      have h3 : ∀ z, ∏ i, slotSet K χ ((((x i).1 : ℕ) + 1 : ℕ) * z + (x i).2) =
          ∏ a ∈ S, slotSet K χ ((a.1 : ZMod (2 * N)) * z + a.2) := by
        intro z
        rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp en]
        exact Finset.prod_congr rfl fun i _ => by rw [hx1]
      simp only [h3] at h2
      unfold avg
      rw [show (∑ z, ∏ a ∈ S, slotSet K χ ((a.1 : ZMod (2 * N)) * z + a.2)) / ((2 * N : ℕ) : ℝ) -
        classProb p K ^ #S = ((∑ z, ∏ a ∈ S, slotSet K χ ((a.1 : ZMod (2 * N)) * z + a.2)) -
          classProb p K ^ #S * (2 * N)) / ((2 * N : ℕ) : ℝ) by push_cast; field_simp,
        abs_div, abs_of_pos hM, div_le_iff₀ hM]
      push_cast
      linarith
    · have h1 : ∀ b, |∑ z, slotSet K χ z * ψ (b, f) z| < ω * N := fun b =>
        not_le.1 fun h => c2 (b, f) ⟨hf, h⟩
      have h2 : (∑ z, (slotSet K χ z : ℂ) * f z).re = ∑ z, slotSet K χ z * ψ (true, f) z := by
        rw [Complex.re_sum]; exact Finset.sum_congr rfl fun z _ => by simp [ψ]
      have h3 : (∑ z, (slotSet K χ z : ℂ) * f z).im = ∑ z, slotSet K χ z * ψ (false, f) z := by
        rw [Complex.im_sum]; exact Finset.sum_congr rfl fun z _ => by simp [ψ]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [h2, h3]
      push_cast
      linarith [h1 true, h1 false]
  · have e1 : prob P (fun χ => ∃ q, V q χ) ≤ η / 2 := by
      refine (union_bound P _ V fun χ h => h).trans ((Finset.sum_le_sum fun q _ => hV q).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hι (by positivity)).trans ((le_of_eq ?_).trans (hN1 N hA))
      rw [hW]; ring
    have e2 : prob P (fun χ => ∃ q, U q χ) ≤ η / 2 := by
      refine (union_bound P _ U fun χ h => h).trans ((Finset.sum_le_sum fun q _ => hU q).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hκ]
      refine (le_of_eq ?_).trans (hN2 N hB)
      rw [hW]; ring
    linarith

end CubeTiling
