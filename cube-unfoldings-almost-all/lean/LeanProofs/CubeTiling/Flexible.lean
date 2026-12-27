import LeanProofs.CubeTiling.Gadget
import LeanProofs.CubeTiling.PermConc

/-!
# The flexible set `X` (Section 9, first step)

A random set of slots of small density meets every triple of translates often.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset RandomTree.Colour

variable {M m : ℕ} [NeZero M]

/-- If the failure probabilities add up to less than one, some outcome avoids every failure. -/
theorem exists_avoiding {Ω ι : Type} [Fintype Ω] (p : Law Ω) (s : Finset ι) (E : ι → Ω → Prop)
    [∀ i a, Decidable (E i a)]
    (h : ∑ i ∈ s, mean p (fun a => if E i a then (1 : ℝ) else 0) < 1) :
    ∃ a, ∀ i ∈ s, ¬ E i a := by
  by_contra hcon
  push_neg at hcon
  have h1 : mean p (fun _ => (1 : ℝ)) ≤
      mean p fun a => ∑ i ∈ s, if E i a then (1 : ℝ) else 0 := by
    refine mono p fun a => ?_
    obtain ⟨i, hi, hE⟩ := hcon a
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by split_ifs <;> norm_num) hi)
    rw [ite_eq_left hE]
  have h2 : mean p (fun a => ∑ i ∈ s, if E i a then (1 : ℝ) else 0) =
      ∑ i ∈ s, mean p (fun a => if E i a then (1 : ℝ) else 0) := by
    simp only [mean, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [constant, h2] at h1
  linarith

/-- The probability that independent uniform colours vanish on a set `S`. -/
theorem mean_zero_on {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) [NeZero k] (S : Finset I) :
    mean (product fun _ : I => unif (Fin k)) (fun χ => if ∀ i ∈ S, χ i = 0 then (1 : ℝ) else 0) =
      (1 / k) ^ #S := by
  have h1 : ∀ χ : I → Fin k, (product fun _ : I => unif (Fin k)).mass χ *
      (if ∀ i ∈ S, χ i = 0 then (1 : ℝ) else 0) =
      ∏ i, ((k : ℝ)⁻¹ * if i ∈ S → χ i = 0 then 1 else 0) := by
    intro χ
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp [product, unif]
    · split_ifs with h
      · exact (Finset.prod_eq_one fun i _ => ite_eq_left (h i)).symm
      · push_neg at h
        obtain ⟨i, hi, hi'⟩ := h
        exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi, hi'])).symm
  unfold mean
  rw [Finset.sum_congr rfl fun χ _ => h1 χ,
    ← Fintype.prod_sum fun (i : I) (a : Fin k) => (k : ℝ)⁻¹ * if i ∈ S → a = 0 then (1 : ℝ) else 0]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have h2 : ∀ i, ∑ a : Fin k, (k : ℝ)⁻¹ * (if i ∈ S → a = 0 then (1 : ℝ) else 0) =
      if i ∈ S then (1 / k : ℝ) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hk]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- A slot is hit by a translate for at most two values. -/
theorem card_rep_eq (b s : ZMod M) : #(univ.filter fun z : ZMod M => rep (z + b) = s) ≤ 2 := by
  have : (univ.filter fun z : ZMod M => rep (z + b) = s) ⊆ {s - b, -1 - s - b} := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hz ⊢
    rcases eq_of_rep hz with h | h
    · left; linear_combination h
    · right; linear_combination h
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem poly_exp_small {κ : ℝ} (hκ : 0 < κ) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ((M : ℝ) ^ 3 + 1) * (2 * Real.exp (-(κ * M))) < 1 := by
  have h1 : Filter.Tendsto (fun x : ℝ => (x ^ 3 + 1) * (2 * Real.exp (-(κ * x)))) Filter.atTop
      (nhds 0) := by
    have a := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have b := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hs : Filter.Tendsto (fun x : ℝ => κ * x) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hκ
    have c := ((a.comp hs).const_mul (2 / κ ^ 3)).add ((b.comp hs).const_mul 2)
    simp only [mul_zero, add_zero] at c
    refine c.congr fun x => ?_
    simp only [Function.comp, pow_zero]
    field_simp
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨M0, h⟩ := Filter.eventually_atTop.1 h2
  exact ⟨M0, h⟩

/-- Values of `z` that put three translates in distinct slots of `X`. -/
def trip (X : Finset (ZMod M)) (b : Fin 3 → ZMod M) : Finset (ZMod M) :=
  univ.filter fun z => (∀ i, rep (z + b i) ∈ X) ∧ Function.Injective fun i => rep (z + b i)

/-- **The flexible set.** -/
theorem exists_flexible {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ κ > (0 : ℝ), ∃ M0 : ℕ, ∀ (M m : ℕ) [NeZero M] (R : ZMod M → ℝ) (ω : ℝ) (H : Finset (ZMod M))
      (A B : Fin m → ZMod M) (E0 μ : ℝ), Env R r ω H A B E0 μ → M0 ≤ M →
      16 * E0 + 320 < (r ^ 8 / 2 - ω) * M →
      ∃ X ⊆ H, (#X : ℝ) ≤ ξ * M ∧ ∀ b : Fin 3 → ZMod M, Function.Injective b →
        κ * M ≤ #(trip X b) := by
  classical
  let k : ℕ := ⌈2 / ξ⌉₊ + 1
  have hk1 : (1 : ℝ) ≤ k := by simp [k]
  have hk0 : (0 : ℝ) < k := by linarith
  have hkξ : 2 / k ≤ ξ := by
    rw [div_le_iff₀ hk0, ← div_le_iff₀' hξ]
    have := Nat.le_ceil (2 / ξ)
    simp only [k]; push_cast; linarith
  let κ : ℝ := r ^ 8 / (64 * k ^ 3)
  have hκ : 0 < κ := by positivity
  have hκk : κ ≤ 1 / k := by
    rw [div_le_div_iff₀ (by positivity) hk0]
    have h1 : r ^ 8 ≤ 1 := pow_le_one₀ hr0.le hr1
    have h2 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ hk1 (by norm_num)
    nlinarith
  obtain ⟨M0, hM0⟩ := poly_exp_small (κ := κ ^ 2 / 72) (by positivity)
  refine ⟨κ, hκ, M0, ?_⟩
  intro M m _ R ω H A B E0 μ V hM hF
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  haveI : NeZero k := ⟨by simp [k]⟩
  -- many good values for `H`
  have hgood : ∀ b : Fin 3 → ZMod M, Function.Injective b → r ^ 8 / 32 * M ≤ #(trip H b) := by
    intro b hb
    by_contra hcon
    push_neg at hcon
    obtain ⟨z, h1, h2, h3⟩ := V.place (fun i => (1, b i)) (fun i j h => hb (Prod.ext_iff.1 h).2)
      (fun _ => Or.inl rfl) (by simp) ∅ (trip H b) (fun _ => inferInstance) (by
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]; linarith)
    simp only [Nat.cast_one, one_mul] at h2 h3
    exact h1 (mem_filter.2 ⟨mem_univ _, fun i => (h2 i).1, h3⟩)
  let P := product fun _ : ZMod M => unif (Fin k)
  let X : (ZMod M → Fin k) → Finset (ZMod M) := fun χ => H.filter fun h => χ h = 0
  let f : Option (Fin 3 → ZMod M) → (ZMod M → Fin k) → ℝ := fun o χ =>
    match o with
    | none => #(X χ)
    | some b => #(trip (X χ) b)
  have hch : ∀ o, Changes (f o) fun _ => 6 := by
    intro o i χ a a'
    have key : ∀ c c' : Fin k, f o (Function.update χ i c) ≤ f o (Function.update χ i c') + 6 := by
      intro c c'
      have hX : ∀ s ∈ X (Function.update χ i c), s = i ∨ s ∈ X (Function.update χ i c') := by
        intro s hs
        by_cases h : s = i
        · exact Or.inl h
        · right
          simp only [X, mem_filter, Function.update_of_ne h] at hs ⊢; exact hs
      rcases o with _ | b
      · have : X (Function.update χ i c) ⊆ insert i (X (Function.update χ i c')) := fun s hs =>
          mem_insert.2 (hX s hs)
        have h1 := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
        have : (#(X (Function.update χ i c)) : ℝ) ≤ #(X (Function.update χ i c')) + 1 := by
          exact_mod_cast h1
        change (#(X (Function.update χ i c)) : ℝ) ≤ #(X (Function.update χ i c')) + 6
        linarith
      · have : trip (X (Function.update χ i c)) b ⊆ trip (X (Function.update χ i c')) b ∪
            univ.biUnion fun j => univ.filter fun z : ZMod M => rep (z + b j) = i := by
          intro z hz
          simp only [trip, mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hz ⊢
          by_cases h : ∃ j, rep (z + b j) = i
          · exact Or.inr h
          · push_neg at h
            exact Or.inl ⟨fun j => (hX _ (hz.1 j)).resolve_left (h j), hz.2⟩
        have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_biUnion_le_card_mul (univ : Finset (Fin 3))
          (fun j => univ.filter fun z : ZMod M => rep (z + b j) = i) 2 fun j _ => card_rep_eq _ _
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        have h3 : #(trip (X (Function.update χ i c)) b) ≤ #(trip (X (Function.update χ i c')) b) + 6 := by
          omega
        change (#(trip (X (Function.update χ i c)) b) : ℝ) ≤
          #(trip (X (Function.update χ i c')) b) + 6
        exact_mod_cast h3
    rw [abs_le]
    constructor <;> linarith [key a a', key a' a]
  have htail : ∀ o, mean P (fun χ => if κ * M ≤ |f o χ - mean P (f o)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(κ ^ 2 / 72 * M)) := by
    intro o
    refine (two_sided _ (hch o) (t := κ / 36) (by positivity) (κ * M)).trans (le_of_eq ?_)
    congr 2
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hmX : mean P (f none) ≤ M / k := by
    have h1 : f none = fun χ => ∑ h ∈ H, if ∀ i ∈ ({h} : Finset (ZMod M)), χ i = 0 then (1 : ℝ) else 0 := by
      funext χ
      change (#(X χ) : ℝ) = _
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun h _ => by simp only [mem_singleton, forall_eq]
    have h2 : mean P (f none) = ∑ h ∈ H, mean P fun χ =>
        if ∀ i ∈ ({h} : Finset (ZMod M)), χ i = 0 then (1 : ℝ) else 0 := by
      rw [h1]; simp only [mean, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [h2, Finset.sum_congr rfl fun h _ => mean_zero_on k {h}]
    simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul]
    have : (#H : ℝ) ≤ M := by
      have := Finset.card_le_univ H; rw [ZMod.card] at this; exact_mod_cast this
    rw [mul_one_div]; gcongr
  have hmT : ∀ b : Fin 3 → ZMod M, Function.Injective b → 2 * κ * M ≤ mean P (f (some b)) := by
    intro b hb
    let S : ZMod M → Finset (ZMod M) := fun z => univ.image fun i => rep (z + b i)
    have h1 : f (some b) = fun χ => ∑ z ∈ trip H b, if ∀ i ∈ S z, χ i = 0 then (1 : ℝ) else 0 := by
      funext χ
      change (#(trip (X χ) b) : ℝ) = _
      rw [Finset.sum_boole]
      congr 2
      ext z
      simp only [trip, X, S, mem_filter, mem_univ, true_and, mem_image, forall_exists_index,
        forall_apply_eq_imp_iff]
      constructor
      · rintro ⟨a, c⟩; exact ⟨⟨fun i => (a i).1, c⟩, fun i => (a i).2⟩
      · rintro ⟨⟨a, c⟩, d⟩; exact ⟨fun i => ⟨a i, d i⟩, c⟩
    have h2 : mean P (f (some b)) = ∑ z ∈ trip H b, mean P fun χ =>
        if ∀ i ∈ S z, χ i = 0 then (1 : ℝ) else 0 := by
      rw [h1]; simp only [mean, Finset.mul_sum]; rw [Finset.sum_comm]
    have h3 : ∀ z ∈ trip H b, mean P (fun χ => if ∀ i ∈ S z, χ i = 0 then (1 : ℝ) else 0) =
        (1 / k) ^ 3 := by
      intro z hz
      rw [mean_zero_on k (S z)]
      congr 1
      rw [Finset.card_image_of_injective _ (mem_filter.1 hz).2.2]; simp
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    calc 2 * κ * M = r ^ 8 / 32 * M * (1 / k) ^ 3 := by simp only [κ]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hgood b hb) (by positivity)
  obtain ⟨χ, hχ⟩ := exists_avoiding P (univ : Finset (Option (Fin 3 → ZMod M)))
    (fun o χ => κ * M ≤ |f o χ - mean P (f o)|) (by
      refine (Finset.sum_le_sum fun o _ => htail o).trans_lt ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_option]
      have : (Fintype.card (Fin 3 → ZMod M) : ℝ) = (M : ℝ) ^ 3 := by simp [ZMod.card]
      push_cast [this]
      exact hM0 M hM)
  refine ⟨X χ, Finset.filter_subset _ _, ?_, fun b hb => ?_⟩
  · have h1 := (abs_lt.1 (not_le.1 (hχ none (mem_univ _)))).2
    have h2 : (#(X χ) : ℝ) = f none χ := rfl
    have h3 : κ * M ≤ 1 / k * M := mul_le_mul_of_nonneg_right hκk hMpos.le
    have h4 : 2 / k * M ≤ ξ * M := mul_le_mul_of_nonneg_right hkξ hMpos.le
    have h5 : (M : ℝ) / k + 1 / k * M = 2 / k * M := by ring
    linarith
  · have h1 := (abs_lt.1 (not_le.1 (hχ (some b) (mem_univ _)))).1
    have h2 : (#(trip (X χ) b) : ℝ) = f (some b) χ := rfl
    linarith [hmT b hb]

end CubeTiling
