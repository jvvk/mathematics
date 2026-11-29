import LeanProofs.PseudoInvolution.Series
import LeanProofs.PseudoInvolution.Schroeder
import Mathlib.RingTheory.PowerSeries.Schroder

/-!
# Stanley, EC1 supplement, Chapter 6, Problem 2(b): Stanley's trees satisfy `F = x + C(xF)`

`A` counts admissible plane trees (every only child is a leaf) by vertices, `D = A - x` those with at least two
vertices, and `U = x A` the pairs (vertex, admissible tree).

* `D_eq`: `D = U + U D + D²`, by the size-preserving bijection `Ψ` of the note's Lemma 5 (`Schroeder.lean`), counted.
* `C_eq`: the large Schröder records (`Rec`: an atom, an atom followed by a record, or a pair of records), counted by
  atoms, satisfy `C = t + t C + C²`; `C_eq_schroder`: `C = t · (large Schröder series)`, so `c_k` is the
  `(k-1)`-st large Schröder number.
* `D_eq_subst`: `D = C(U)`, since both solve `K = U + U K + K²` with no constant term, which has one solution.
* `A_eq_TS`: hence `A = x + C(xA)` is the counting series `F` of `φ`-trees for `φ = C`, and `stanley_pseudo_involution`:
  `A(-A(-x)) = x` and `-A(-A(x)) = x`, by the involution of `Involution.lean` through `Series.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PseudoInvolution.Schroeder

open PowerSeries Finset Classical PTree

/-! ## Finiteness of admissible trees of each size -/

lemma size_pos (T : PTree) : 1 ≤ size T := by
  rcases T with ⟨l⟩; simp only [size]; omega

lemma size_le_sizeL {l : List PTree} {T : PTree} (h : T ∈ l) : size T ≤ sizeL l := by
  induction l with
  | nil => simp at h
  | cons T' l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · simp only [sizeL]; omega
      · have := ih h; simp only [sizeL]; omega

lemma length_le_sizeL (l : List PTree) : l.length ≤ sizeL l := by
  induction l with
  | nil => simp [sizeL]
  | cons T l ih => have := size_pos T; simp only [sizeL, List.length_cons]; omega

lemma admL_mem {l : List PTree} {T : PTree} (hv : admL l) (h : T ∈ l) : adm T := by
  induction l with
  | nil => simp at h
  | cons T' l ih =>
      simp only [admL] at hv
      rcases List.mem_cons.1 h with rfl | h
      · exact hv.1
      · exact ih hv.2 h

def admSet (n : ℕ) : Set PTree := {T | adm T ∧ size T = n}

theorem admSet_finite (n : ℕ) : (admSet n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hS : (⋃ m ∈ Set.Iio n, admSet m).Finite := (Set.finite_Iio n).biUnion fun m hm => ih m hm
  refine ((Set.finite_Iic n).biUnion fun k _ => (finite_lists hS k).image PTree.node).subset ?_
  rintro ⟨l⟩ ⟨hv, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨l.length, Set.mem_Iic.2 (by simp only [size]; have := length_le_sizeL l; omega), l,
    ⟨rfl, fun T hT => ?_⟩, rfl⟩
  exact Set.mem_iUnion₂.2 ⟨size T, Set.mem_Iio.2 (by simp only [size]; have := size_le_sizeL hT; omega),
    admL_mem hv.2 hT, rfl⟩

/-- Admissible trees with `n` vertices. -/
noncomputable def atr (n : ℕ) : Finset PTree := (admSet_finite n).toFinset

/-- Admissible trees with `n ≥ 2` vertices (the class `D`). -/
noncomputable def dtr (n : ℕ) : Finset PTree := (atr n).filter (· ≠ leaf)

lemma mem_atr {n : ℕ} {T : PTree} : T ∈ atr n ↔ adm T ∧ size T = n := by simp [atr, admSet]

lemma mem_dtr {n : ℕ} {T : PTree} : T ∈ dtr n ↔ (adm T ∧ T ≠ leaf) ∧ size T = n := by
  rw [dtr, Finset.mem_filter, mem_atr]; tauto

/-- Units `(r, S)`: an admissible tree `S` with an extra vertex, size `1 + size S`. -/
noncomputable def unitsA (i : ℕ) : Finset PTree := if i = 0 then ∅ else atr (i - 1)

lemma mem_unitsA {i : ℕ} {S : PTree} : S ∈ unitsA i ↔ adm S ∧ 1 + size S = i := by
  unfold unitsA; split_ifs with h
  · simp only [Finset.notMem_empty, false_iff, not_and]; intro _; omega
  · rw [mem_atr]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-! ## The series -/

noncomputable def Aser : ℤ⟦X⟧ := mk fun n => ((atr n).card : ℤ)
noncomputable def Dser : ℤ⟦X⟧ := mk fun n => ((dtr n).card : ℤ)

lemma coeff_unitsA (i : ℕ) : ((unitsA i).card : ℤ) = coeff i (X * Aser) := by
  cases i with
  | zero => simp [unitsA]
  | succ i => rw [coeff_succ_X_mul, Aser, coeff_mk]; simp [unitsA]

lemma A_eq : Aser = X + Dser := by
  ext n
  rw [map_add, coeff_X, Aser, Dser, coeff_mk, coeff_mk]
  have hsplit := Finset.card_filter_add_card_filter_not (s := atr n) (p := fun T => T = leaf)
  have hleaf : (atr n).filter (fun T => T = leaf) = if n = 1 then {leaf} else ∅ := by
    ext T; rw [Finset.mem_filter, mem_atr]
    split_ifs with h
    · rw [Finset.mem_singleton]; refine ⟨fun h' => h'.2, ?_⟩
      rintro rfl; exact ⟨⟨adm_leaf, by simp [leaf, size, sizeL, h]⟩, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, hs⟩ rfl; simp [leaf, size, sizeL] at hs; omega
  rw [← hsplit, hleaf]
  simp only [dtr]
  split_ifs <;> simp [add_comm]

/-! ## `D = U + U D + D²` from `Ψ` -/

/-- The codomain of `Ψ` in size `n`. -/
noncomputable def imgs (n : ℕ) : Finset Img :=
  (unitsA n).image Img.U ∪
    (((antidiagonal n).biUnion fun p => unitsA p.1 ×ˢ dtr p.2).image fun q => Img.UD q.1 q.2) ∪
    (((antidiagonal n).biUnion fun p => dtr p.1 ×ˢ dtr p.2).image fun q => Img.DD q.1 q.2)

lemma mem_imgs {n : ℕ} (x : Img) : x ∈ imgs n ↔ inCod x ∧ imgSize x = n := by
  cases x with
  | U S =>
      simp only [imgs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
        reduceCtorEq, and_false, exists_false, or_false, Img.U.injEq, exists_eq_right, mem_unitsA, inCod, imgSize]
  | UD S D =>
      simp only [imgs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
        reduceCtorEq, and_false, exists_false, false_or, or_false, Img.UD.injEq, inCod, imgSize,
        HasAntidiagonal.mem_antidiagonal, mem_unitsA, mem_dtr]
      constructor
      · rintro ⟨S', D', ⟨i, j, hij, ⟨hS, hi⟩, ⟨hD, hj⟩⟩, rfl, rfl⟩; exact ⟨⟨hS, hD.1, hD.2⟩, by omega⟩
      · rintro ⟨⟨hS, hD, hne⟩, hn⟩
        exact ⟨S, D, ⟨1 + size S, size D, by omega, ⟨hS, rfl⟩, ⟨hD, hne⟩, rfl⟩, rfl, rfl⟩
  | DD D₁ D₂ =>
      simp only [imgs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
        reduceCtorEq, and_false, exists_false, false_or, Img.DD.injEq, inCod, imgSize,
        HasAntidiagonal.mem_antidiagonal, mem_dtr]
      constructor
      · rintro ⟨A, B, ⟨i, j, hij, ⟨hA, hi⟩, ⟨hB, hj⟩⟩, rfl, rfl⟩; exact ⟨⟨hA.1, hA.2, hB.1, hB.2⟩, by omega⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩
        exact ⟨D₁, D₂, ⟨size D₁, size D₂, hn, ⟨⟨h1, h2⟩, rfl⟩, ⟨⟨h3, h4⟩, rfl⟩⟩, rfl, rfl⟩

lemma size_Phi (x : Img) (hx : inCod x) : size (Phi x) = imgSize x := by
  have h := size_Psi (Phi x) (Phi_mem x hx).1 (Phi_mem x hx).2
  rw [Psi_Phi x hx] at h; exact h.symm

/-- `Ψ` is a bijection `D_n → (U ⊔ U × D ⊔ D × D)_n`. -/
lemma card_dtr (n : ℕ) : (dtr n).card = (imgs n).card := by
  refine Finset.card_nbij' Psi Phi ?_ ?_ ?_ ?_
  · intro T hT; rw [Finset.mem_coe, mem_dtr] at hT; rw [Finset.mem_coe, mem_imgs]
    exact ⟨Psi_mem T hT.1.1 hT.1.2, by rw [size_Psi T hT.1.1 hT.1.2, hT.2]⟩
  · intro x hx; rw [Finset.mem_coe, mem_imgs] at hx; rw [Finset.mem_coe, mem_dtr]
    exact ⟨Phi_mem x hx.1, by rw [size_Phi x hx.1, hx.2]⟩
  · intro T hT; rw [Finset.mem_coe, mem_dtr] at hT; exact Phi_Psi T hT.1.1 hT.1.2
  · intro x hx; rw [Finset.mem_coe, mem_imgs] at hx; exact Psi_Phi x hx.1

lemma card_pairs {α β : Type*} (S : ℕ → Finset α) (T : ℕ → Finset β) (sa : α → ℕ) (hS : ∀ i, ∀ a ∈ S i, sa a = i)
    {γ : Type*} (f : α → β → γ) (hf : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') (n : ℕ) :
    ((((antidiagonal n).biUnion fun p => S p.1 ×ˢ T p.2).image fun q => f q.1 q.2).card : ℤ) =
      ∑ p ∈ antidiagonal n, ((S p.1).card : ℤ) * (T p.2).card := by
  rw [Finset.card_image_of_injective _ (fun q q' h => Prod.ext (hf _ _ _ _ h).1 (hf _ _ _ _ h).2),
    Finset.card_eq_sum_ones, Nat.cast_sum]
  have := sum_pairs S T sa hS (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) n
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Nat.cast_one] at this ⊢
  exact this

/-- **`D = U + U D + D²`** with `U = x A`. -/
theorem D_eq : Dser = X * Aser + X * Aser * Dser + Dser * Dser := by
  ext n
  have hU : ∀ i, ∀ S ∈ unitsA i, 1 + size S = i := fun i S h => (mem_unitsA.1 h).2
  have hD : ∀ i, ∀ T ∈ dtr i, size T = i := fun i T h => (mem_dtr.1 h).2
  rw [Dser, coeff_mk, card_dtr, imgs, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · push_cast
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), coeff_unitsA,
      card_pairs unitsA dtr (fun S => 1 + size S) hU Img.UD (fun _ _ _ _ h => by injection h; tauto) n,
      card_pairs dtr dtr size hD Img.DD (fun _ _ _ _ h => by injection h; tauto) n,
      map_add, map_add, coeff_mul, coeff_mul]
    simp only [coeff_unitsA, Dser, coeff_mk, coeff_mul]
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2; cases h
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h2
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-! ## Large Schröder records -/

/-- `C = t + t C + C²`: an atom, an atom followed by a record, or a pair of records. -/
inductive Rec
  | atom : Rec
  | ext : Rec → Rec
  | pair : Rec → Rec → Rec

def atoms : Rec → ℕ
  | .atom => 1
  | .ext r => 1 + atoms r
  | .pair r s => atoms r + atoms s

lemma atoms_pos : ∀ r : Rec, 1 ≤ atoms r
  | .atom => le_rfl
  | .ext r => by simp only [atoms]; omega
  | .pair r s => by have := atoms_pos r; simp only [atoms]; omega

def recSet (k : ℕ) : Set Rec := {r | atoms r = k}

theorem recSet_finite (k : ℕ) : (recSet k).Finite := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hS : (⋃ m ∈ Set.Iio k, recSet m).Finite := (Set.finite_Iio k).biUnion fun m hm => ih m hm
  refine (((Set.finite_singleton Rec.atom).union (hS.image Rec.ext)).union
    (Set.Finite.image2 Rec.pair hS hS)).subset ?_
  rintro r rfl
  have mem : ∀ s, atoms s < atoms r → s ∈ ⋃ m ∈ Set.Iio (atoms r), recSet m :=
    fun s hs => Set.mem_iUnion₂.2 ⟨atoms s, Set.mem_Iio.2 hs, rfl⟩
  cases r with
  | atom => exact Or.inl (Or.inl rfl)
  | ext s => exact Or.inl (Or.inr ⟨s, mem s (by simp only [atoms]; omega), rfl⟩)
  | pair s t =>
      have := atoms_pos s; have := atoms_pos t
      exact Or.inr ⟨s, mem s (by simp only [atoms]; omega), t, mem t (by simp only [atoms]; omega), rfl⟩

noncomputable def recs (k : ℕ) : Finset Rec := (recSet_finite k).toFinset

lemma mem_recs {k : ℕ} {r : Rec} : r ∈ recs k ↔ atoms r = k := by simp [recs, recSet]

/-- `c_k`: the number of records with `k` atoms. -/
noncomputable def cR (k : ℕ) : ℕ := (recs k).card

noncomputable def Cser : ℤ⟦X⟧ := mk fun k => ((recs k).card : ℤ)

noncomputable def unitsR (i : ℕ) : Finset Rec := if i = 0 then ∅ else recs (i - 1)

lemma mem_unitsR {i : ℕ} {r : Rec} : r ∈ unitsR i ↔ 1 + atoms r = i := by
  unfold unitsR; split_ifs with h
  · simp only [Finset.notMem_empty, false_iff]; omega
  · rw [mem_recs]; omega

lemma recs_split (k : ℕ) : recs k = ((if k = 1 then {Rec.atom} else ∅) ∪ (unitsR k).image Rec.ext) ∪
    ((antidiagonal k).biUnion fun p => recs p.1 ×ˢ recs p.2).image fun q => Rec.pair q.1 q.2 := by
  ext r
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
    HasAntidiagonal.mem_antidiagonal, mem_recs, mem_unitsR]
  cases r with
  | atom => split_ifs with h <;> simp [atoms, h, eq_comm]
  | ext s => split_ifs <;> simp [atoms]
  | pair s t =>
      split_ifs <;> simp only [atoms, Finset.mem_singleton, reduceCtorEq, Finset.notMem_empty, false_or,
        exists_false, and_false, Rec.pair.injEq] <;>
      exact ⟨fun h => ⟨s, t, ⟨_, _, h, rfl, rfl⟩, rfl, rfl⟩,
        by rintro ⟨s', t', ⟨i, j, hij, rfl, rfl⟩, rfl, rfl⟩; exact hij⟩

lemma coeff_unitsR (i : ℕ) : ((unitsR i).card : ℤ) = coeff i (X * Cser) := by
  cases i with
  | zero => simp [unitsR]
  | succ i => rw [coeff_succ_X_mul, Cser, coeff_mk]; simp [unitsR]

/-- **`C = t + t C + C²`.** -/
theorem C_eq : Cser = X + X * Cser + Cser * Cser := by
  ext k
  have hR : ∀ i, ∀ r ∈ recs i, atoms r = i := fun i r h => mem_recs.1 h
  rw [Cser, coeff_mk, recs_split, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · push_cast
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), coeff_unitsR,
      card_pairs recs recs atoms hR Rec.pair (fun _ _ _ _ h => by injection h; tauto) k,
      map_add, map_add, coeff_X, coeff_mul]
    simp only [Cser, coeff_mk, coeff_mul]
    split_ifs <;> simp
  · rw [Finset.disjoint_left]; intro x h1 h2
    split_ifs at h1
    · rw [Finset.mem_singleton] at h1; subst h1
      simp only [Finset.mem_image] at h2; obtain ⟨_, _, h⟩ := h2; cases h
    · simp at h1
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image] at h2
    obtain ⟨_, _, rfl⟩ := h2
    rcases Finset.mem_union.1 h1 with h | h
    · split_ifs at h
      · rw [Finset.mem_singleton] at h; cases h
      · simp at h
    · simp only [Finset.mem_image] at h; obtain ⟨_, _, h⟩ := h; cases h

/-! ## Uniqueness for `K = U + U K + K²` -/

lemma eq_of_contract_pos (Φ : ℤ⟦X⟧ → ℤ⟦X⟧)
    (hΦ : ∀ a b m, constantCoeff a = 0 → constantCoeff b = 0 → X ^ m ∣ a - b → X ^ (m + 1) ∣ Φ a - Φ b)
    (B K₁ K₂ : ℤ⟦X⟧) (c₁ : constantCoeff K₁ = 0) (c₂ : constantCoeff K₂ = 0)
    (h₁ : K₁ = B + Φ K₁) (h₂ : K₂ = B + Φ K₂) : K₁ = K₂ := by
  have key : ∀ m, X ^ m ∣ K₁ - K₂ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have e : K₁ - K₂ = Φ K₁ - Φ K₂ := by
          calc K₁ - K₂ = (B + Φ K₁) - (B + Φ K₂) := by rw [← h₁, ← h₂]
            _ = Φ K₁ - Φ K₂ := by ring
        rw [e]; exact hΦ _ _ _ c₁ c₂ ih
  rw [← sub_eq_zero]
  ext n
  simpa using X_pow_dvd_iff.1 (key (n + 1)) n (by omega)

lemma quad_contract (U : ℤ⟦X⟧) (hU : constantCoeff U = 0) :
    ∀ a b m, constantCoeff a = 0 → constantCoeff b = 0 → X ^ m ∣ a - b →
      X ^ (m + 1) ∣ (U * a + a * a) - (U * b + b * b) := by
  intro a b m ha hb h
  have e : (U * a + a * a) - (U * b + b * b) = (U + (a + b)) * (a - b) := by ring
  rw [e, pow_succ']
  exact mul_dvd_mul (X_dvd_iff.2 (by simp [hU, ha, hb])) h

lemma constantCoeff_Cser : constantCoeff Cser = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Cser, coeff_mk]
  have : recs 0 = ∅ := by
    ext r; simp only [mem_recs, Finset.notMem_empty, iff_false]; have := atoms_pos r; omega
  simp [this]

lemma constantCoeff_Aser : constantCoeff Aser = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Aser, coeff_mk]
  have : atr 0 = ∅ := by
    ext T; simp only [mem_atr, Finset.notMem_empty, iff_false, not_and]; intro _ h; have := size_pos T; omega
  simp [this]

lemma constantCoeff_Dser : constantCoeff Dser = 0 := by
  have := congrArg constantCoeff A_eq
  rw [map_add, constantCoeff_Aser, constantCoeff_X, zero_add] at this; exact this.symm

/-- **`D = C(U)`** with `U = x A`: the note's iteration of `Ψ`, at the level of generating functions. -/
theorem D_eq_subst : Dser = Cser.subst (X * Aser) := by
  have hU : constantCoeff (X * Aser) = 0 := by simp
  have hs : HasSubst (X * Aser) := HasSubst.of_constantCoeff_zero' hU
  refine eq_of_contract_pos (fun K => (X * Aser) * K + K * K) (quad_contract _ hU) (X * Aser) _ _
    constantCoeff_Dser ?_ (by rw [← add_assoc]; exact D_eq) ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_range _ _ hU]
    simp [constantCoeff_Cser]
  · calc Cser.subst (X * Aser) = (X + X * Cser + Cser * Cser).subst (X * Aser) := by rw [← C_eq]
      _ = _ := by rw [subst_add hs, subst_add hs, subst_mul hs, subst_mul hs, subst_X hs]; ring

/-- `c_k` is the `(k-1)`-st large Schröder number: `C = t · S(t)`. -/
theorem C_eq_schroder : Cser = X * PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries := by
  set S := PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries
  have hS : S = 1 + X * S + X * S ^ 2 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simpa [map_add, map_mul, map_pow] using this
  refine eq_of_contract_pos (fun K => X * K + K * K) (quad_contract _ (by simp)) X _ _ constantCoeff_Cser
    (by simp) (by rw [← add_assoc]; exact C_eq) ?_
  conv_lhs => rw [hS]
  ring

lemma coeff_Cser_succ (k : ℕ) : coeff (k + 1) Cser = (Nat.largeSchroder k : ℤ) := by
  rw [C_eq_schroder, coeff_succ_X_mul]; simp

/-! ## Stanley's trees are `φ`-trees with `φ = C` -/

lemma phiS_cR : phiS cR = Cser := by
  ext k
  rw [phiS, coeff_mk, Cser, coeff_mk, ck]
  split_ifs with h
  · subst h
    have := constantCoeff_Cser
    rw [← coeff_zero_eq_constantCoeff_apply, Cser, coeff_mk] at this
    simp [this]
  · rfl

/-- **`F = x + C(xF)`** for the generating function of admissible plane trees. -/
theorem A_eq_subst : Aser = X + Cser.subst (X * Aser) := by rw [← D_eq_subst]; exact A_eq

/-- Stanley's trees are counted by the `φ`-tree series of `Series.lean` with `c_k` = records on `k` atoms. -/
theorem A_eq_TS : Aser = TS cR 1 := by
  refine eq_of_contract (fun a => (1 : ℤ) • (phiS cR).subst (X * a)) (contract _ X (by simp) 1) X _ _ ?_
    (TS_eq cR 1)
  rw [one_smul, phiS_cR]; exact A_eq_subst

/-- **Stanley's Problem 6.2(b).** The generating function `F(x) = x + x² + x³ + 3x⁴ + 7x⁵ + ⋯` of plane trees in which
every only child is a leaf satisfies `F(-F(-x)) = x` (and `-F(-F(x)) = x`), by the sign-reversing involution. -/
theorem stanley_pseudo_involution :
    Aser.subst (-(rescale (-1) Aser)) = X ∧ (-(rescale (-1) Aser)).subst Aser = X := by
  rw [A_eq_TS]; exact pseudo_involution cR

/-! ## The iteration of `Ψ` as a bijection (the note's Section 3)

Apply `Ψ`; split again every component in `D`, and stop at components in `U`. The record is a large Schröder
structure whose atoms carry elements `(r, S)` of `U`: `LRec`. `iter` is this process (well-founded on size, since a
`D`-component is strictly smaller than its tree), `unrec` rebuilds the tree with `Φ`; they are mutually inverse and
preserve size (`unrec_iter`, `iter_unrec`, `lvalid_iter`, `unrec_mem`, `lsize_iter`). -/

/-- Large Schröder records whose atoms carry a `U`-element `(r, S)`, stored as `S`. -/
inductive LRec
  | leaf : PTree → LRec
  | ext : PTree → LRec → LRec
  | pair : LRec → LRec → LRec

def lsize : LRec → ℕ
  | .leaf S => 1 + size S
  | .ext S r => 1 + size S + lsize r
  | .pair r s => lsize r + lsize s

def lvalid : LRec → Prop
  | .leaf S => adm S
  | .ext S r => adm S ∧ lvalid r
  | .pair r s => lvalid r ∧ lvalid s

/-- Rebuild the tree from its record. -/
def unrec : LRec → PTree
  | .leaf S => Phi (Img.U S)
  | .ext S r => Phi (Img.UD S (unrec r))
  | .pair r s => Phi (Img.DD (unrec r) (unrec s))

lemma Psi_UD_lt {T S D : PTree} (h : Psi T = Img.UD S D) : size D < size T := by
  rcases T with ⟨_ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l⟩⟩⟩⟩
  · simp [Psi] at h
  · simp [Psi] at h
  · rw [Psi_pair] at h
    split_ifs at h; cases h
    simp only [size, sizeL]; omega
  · rw [Psi_long] at h; split_ifs at h <;> cases h

lemma Psi_DD_lt {T D₁ D₂ : PTree} (h : Psi T = Img.DD D₁ D₂) : size D₁ < size T ∧ size D₂ < size T := by
  rcases T with ⟨_ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l⟩⟩⟩⟩
  · simp [Psi] at h
  · simp [Psi] at h
  · have p2 := size_pos T₂
    rw [Psi_pair] at h
    split_ifs at h with h₁ <;> cases h
    rw [eq_leaf h₁]; simp only [size, sizeL, stick, leaf]; omega
  · have p1 := size_pos T₁; have p2 := size_pos T₂
    rw [Psi_long] at h
    split_ifs at h <;> cases h
    simp only [size, sizeL]; omega

/-- **Iterate `Ψ`.** -/
def iter (T : PTree) : LRec :=
  match h : Psi T with
  | .U S => .leaf S
  | .UD S D => .ext S (iter D)
  | .DD D₁ D₂ => .pair (iter D₁) (iter D₂)
termination_by size T
decreasing_by
  · exact Psi_UD_lt h
  · exact (Psi_DD_lt h).1
  · exact (Psi_DD_lt h).2

lemma unrec_mem : ∀ r : LRec, lvalid r → adm (unrec r) ∧ unrec r ≠ leaf ∧ size (unrec r) = lsize r
  | .leaf S, h => by
      have hc : inCod (Img.U S) := h
      exact ⟨(Phi_mem _ hc).1, (Phi_mem _ hc).2, by rw [unrec, size_Phi _ hc]; rfl⟩
  | .ext S r, h => by
      obtain ⟨h1, h2, h3⟩ := unrec_mem r h.2
      have hc : inCod (Img.UD S (unrec r)) := ⟨h.1, h1, h2⟩
      exact ⟨(Phi_mem _ hc).1, (Phi_mem _ hc).2, by rw [unrec, size_Phi _ hc, imgSize, h3, lsize]⟩
  | .pair r s, h => by
      obtain ⟨h1, h2, h3⟩ := unrec_mem r h.1
      obtain ⟨k1, k2, k3⟩ := unrec_mem s h.2
      have hc : inCod (Img.DD (unrec r) (unrec s)) := ⟨h1, h2, k1, k2⟩
      exact ⟨(Phi_mem _ hc).1, (Phi_mem _ hc).2, by rw [unrec, size_Phi _ hc, imgSize, h3, k3, lsize]⟩

theorem iter_unrec : ∀ r : LRec, lvalid r → iter (unrec r) = r
  | .leaf S, h => by
      have hc : inCod (Img.U S) := h
      rw [unrec, iter]; split <;> rename_i e <;> rw [Psi_Phi _ hc] at e <;> cases e; rfl
  | .ext S r, h => by
      have hm := unrec_mem r h.2
      have hc : inCod (Img.UD S (unrec r)) := ⟨h.1, hm.1, hm.2.1⟩
      rw [unrec, iter]; split <;> rename_i e <;> rw [Psi_Phi _ hc] at e <;> cases e
      rw [iter_unrec r h.2]
  | .pair r s, h => by
      have hm := unrec_mem r h.1
      have hn := unrec_mem s h.2
      have hc : inCod (Img.DD (unrec r) (unrec s)) := ⟨hm.1, hm.2.1, hn.1, hn.2.1⟩
      rw [unrec, iter]; split <;> rename_i e <;> rw [Psi_Phi _ hc] at e <;> cases e
      rw [iter_unrec r h.1, iter_unrec s h.2]

theorem unrec_iter_and_valid (n : ℕ) : ∀ T : PTree, size T = n → adm T → T ≠ leaf →
    lvalid (iter T) ∧ unrec (iter T) = T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT hne
  have hc := Psi_mem T hT hne
  have back := Phi_Psi T hT hne
  rw [iter]
  split <;> rename_i e <;> rw [e] at hc back
  · exact ⟨hc, by rw [unrec, back]⟩
  · obtain ⟨hS, hD, hDne⟩ := hc
    have := ih _ (hn ▸ Psi_UD_lt e) _ rfl hD hDne
    exact ⟨⟨hS, this.1⟩, by rw [unrec, this.2, back]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    have a1 := ih _ (hn ▸ (Psi_DD_lt e).1) _ rfl h1 h2
    have a2 := ih _ (hn ▸ (Psi_DD_lt e).2) _ rfl h3 h4
    exact ⟨⟨a1.1, a2.1⟩, by rw [unrec, a1.2, a2.2, back]⟩

/-- **The iteration is a size-preserving bijection** from `D` (admissible trees with at least two vertices) onto
the large Schröder records with `U`-labelled atoms; `unrec` is its inverse. -/
theorem iter_bij :
    (∀ T, adm T → T ≠ leaf → lvalid (iter T) ∧ unrec (iter T) = T ∧ lsize (iter T) = size T) ∧
    (∀ r, lvalid r → adm (unrec r) ∧ unrec r ≠ leaf ∧ iter (unrec r) = r) := by
  refine ⟨fun T hT hne => ?_, fun r hr => ⟨(unrec_mem r hr).1, (unrec_mem r hr).2.1, iter_unrec r hr⟩⟩
  obtain ⟨hv, hu⟩ := unrec_iter_and_valid _ T rfl hT hne
  refine ⟨hv, hu, ?_⟩
  have := (unrec_mem _ hv).2.2; rw [hu] at this; exact this.symm

end PseudoInvolution.Schroeder
