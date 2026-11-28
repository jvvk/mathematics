/-
Staircase unimodality, V3 (the staircase instance).
Points: Σ i : Fin m, Fin (i+1) (class i has i+1 points, N = m(m+1)/2 points in all, m = n-1).
Type of a subset A: the multiset of block sizes |A ∩ class i|.
-/
import LeanProofs.Staircase.Pouzet

namespace Staircase.StairTypes

open Finset Staircase.Pouzet

section Abstract
variable {α T : Type*} [DecidableEq α] [DecidableEq T]

/-- If `f` maps `Y` injectively onto `Y'` and preserves types of subsets of `Y`, the type counts agree. -/
theorem cnt_eq_of_iso (τ : Finset α → T) (k : ℕ) (Y Y' : Finset α) (f : α → α)
    (hinj : Set.InjOn f Y) (himg : Y.image f = Y') (hτ : ∀ A ⊆ Y, τ (A.image f) = τ A) (t : T) :
    cnt τ k Y t = cnt τ k Y' t := by
  unfold cnt
  refine card_bij (fun A _ => A.image f) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powersetCard] at hA ⊢
    refine ⟨⟨himg ▸ image_subset_image hA.1.1, ?_⟩, by rw [hτ A hA.1.1, hA.2]⟩
    rw [card_image_of_injOn (hinj.mono (by exact_mod_cast hA.1.1)), hA.1.2]
  · intro A hA B hB hAB
    simp only [mem_filter, mem_powersetCard] at hA hB
    ext x
    constructor
    · intro hx
      have : f x ∈ B.image f := hAB ▸ mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this
      rwa [hinj (hA.1.1 hx) (hB.1.1 hy) hyx.symm]
    · intro hx
      have : f x ∈ A.image f := hAB ▸ mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this
      rwa [hinj (hB.1.1 hx) (hA.1.1 hy) hyx.symm]
  · intro B hB
    simp only [mem_filter, mem_powersetCard] at hB
    set A := Y.filter (fun x => f x ∈ B)
    have hAY : A ⊆ Y := filter_subset _ _
    have hAB : A.image f = B := by
      ext y; constructor
      · intro hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp hx).2
      · intro hy
        have : y ∈ Y.image f := himg ▸ hB.1.1 hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp this
        exact mem_image_of_mem f (mem_filter.mpr ⟨hx, hy⟩)
    refine ⟨A, ?_, hAB⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨hAY, ?_⟩, by rw [← hτ A hAY, hAB, hB.2]⟩
    rw [← card_image_of_injOn (hinj.mono (by exact_mod_cast hAY)), hAB, hB.1.2]

end Abstract

variable (m : ℕ)

/-- The ground set: class `i` has `i + 1` points. -/
abbrev Pt := Σ i : Fin m, Fin (i.val + 1)

/-- Block size `|A ∩ class i|`. -/
def blk (A : Finset (Pt m)) (i : Fin m) : ℕ := (A.filter (fun x => x.1 = i)).card

/-- Type of a subset: the multiset of its block sizes. -/
def typ (A : Finset (Pt m)) : Multiset ℕ := (univ : Finset (Fin m)).val.map (blk m A)

lemma sum_succ_two (m : ℕ) : (∑ i ∈ range m, (i + 1)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_mul, ih]; ring

lemma card_Pt : Fintype.card (Pt m) = m * (m + 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) m, ← sum_succ_two m, Nat.mul_div_cancel _ two_pos]

lemma card_fiber_eq_count {ι : Type*} [Fintype ι] (c : ι → ℕ) (v : ℕ) :
    Fintype.card {i // c i = v} = Multiset.count v ((univ : Finset ι).val.map c) := by
  rw [Fintype.card_subtype, Multiset.count_map]
  simp only [eq_comm (a := v)]
  rfl

lemma card_sub_sub {β : Type*} (Y : Finset β) (P : β → Prop) [DecidablePred P] :
    Fintype.card {x : Y // P x.1} = (Y.filter P).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_filter.mp y.2).1⟩, (mem_filter.mp y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Subsets of the same type are isomorphic: a bijection `Y → Y'` mapping blocks to blocks. -/
theorem exists_iso (Y Y' : Finset (Pt m)) (h : typ m Y = typ m Y') :
    ∃ f : Pt m → Pt m, Set.InjOn f Y ∧ Y.image f = Y' ∧ ∀ A ⊆ Y, typ m (A.image f) = typ m A := by
  classical
  have hfib : ∀ v, Fintype.card {i // blk m Y i = v} = Fintype.card {i // blk m Y' i = v} := by
    intro v; rw [card_fiber_eq_count, card_fiber_eq_count]; exact congrArg _ h
  let σ : Fin m ≃ Fin m := Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (hfib v))
  have hσ : ∀ i, blk m Y' (σ i) = blk m Y i := fun i => Equiv.ofFiberEquiv_map _ i
  have hfib2 : ∀ j, Fintype.card {x : Y // σ x.1.1 = j} = Fintype.card {y : Y' // y.1.1 = j} := by
    intro j
    rw [card_sub_sub Y (fun x => σ x.1 = j), card_sub_sub Y' (fun y => y.1 = j)]
    have : Y.filter (fun x => σ x.1 = j) = Y.filter (fun x => x.1 = σ.symm j) := by
      refine filter_congr fun x _ => ?_
      exact σ.eq_symm_apply.symm
    rw [this]
    change blk m Y (σ.symm j) = blk m Y' j
    rw [← hσ, Equiv.apply_symm_apply]
  let E : Y ≃ Y' := Equiv.ofFiberEquiv (f := fun x : Y => σ x.1.1) (g := fun y : Y' => y.1.1)
    (fun j => Fintype.equivOfCardEq (hfib2 j))
  have hE : ∀ x : Y, (E x).1.1 = σ x.1.1 := fun x =>
    Equiv.ofFiberEquiv_map (f := fun x : Y => σ x.1.1) (g := fun y : Y' => y.1.1) _ x
  let f : Pt m → Pt m := fun x => if hx : x ∈ Y then (E ⟨x, hx⟩).1 else x
  have hf : ∀ x (hx : x ∈ Y), f x = (E ⟨x, hx⟩).1 := fun x hx => by simp [f, hx]
  have hinj : Set.InjOn f Y := by
    intro x hx y hy hxy
    rw [hf x hx, hf y hy] at hxy
    exact congrArg Subtype.val (E.injective (Subtype.ext hxy))
  refine ⟨f, hinj, ?_, ?_⟩
  · ext y; constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rw [hf x hx]; exact (E _).2
    · intro hy
      set x := E.symm ⟨y, hy⟩
      refine mem_image.mpr ⟨x.1, x.2, ?_⟩
      rw [hf x.1 x.2]
      simp [x]
  · intro A hA
    have hblk : ∀ j, blk m (A.image f) j = blk m A (σ.symm j) := by
      intro j
      unfold blk
      rw [filter_image, card_image_of_injOn (hinj.mono (by
        intro x hx; exact hA (mem_filter.mp (mem_coe.mp hx)).1))]
      congr 1
      refine filter_congr fun x hx => ?_
      rw [hf x (hA hx), hE]
      exact σ.eq_symm_apply.symm
    unfold typ
    rw [show blk m (A.image f) = blk m A ∘ σ.symm from funext hblk, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]

/-- Hereditary counting for the staircase types. -/
theorem hered (k : ℕ) (Y Y' : Finset (Pt m)) (h : typ m Y = typ m Y') (t : Multiset ℕ) :
    cnt (typ m) k Y t = cnt (typ m) k Y' t := by
  obtain ⟨f, h1, h2, h3⟩ := exists_iso m Y Y' h
  exact cnt_eq_of_iso _ k Y Y' f h1 h2 h3 t

/-- V3 for the staircase, in type form: #types of k-sets ≤ #types of (k+1)-sets when 1 ≤ k, 2k < N. -/
theorem stair_types_mono (k : ℕ) (hk : 1 ≤ k) (hN : 2 * k < m * (m + 1) / 2) :
    ((univ : Finset (Pt m)).powersetCard k |>.image (typ m)).card ≤
      ((univ : Finset (Pt m)).powersetCard (k + 1) |>.image (typ m)).card :=
  types_mono (typ m) k hk (by rw [card_Pt]; exact hN)
    (fun Y _ Y' _ h t => hered m k Y Y' h t)

/-! ### Types = partitions inside the staircase -/

/-- Partitions inside the staircase `(m, m-1, ..., 1)` with `k` cells:
antitone `l : Fin m → ℕ` with `l j ≤ m - j` and `∑ l = k`. -/
def stairPart (k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun j : Fin m => range (m - j + 1))).filter
    (fun l => Antitone l ∧ ∑ j, l j = k)

lemma mem_stairPart (k : ℕ) (l : Fin m → ℕ) :
    l ∈ stairPart m k ↔ (∀ j, l j ≤ m - j) ∧ Antitone l ∧ ∑ j, l j = k := by
  simp only [stairPart, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

lemma filter_fst (A : Finset (Pt m)) (i : Fin m) :
    A.filter (fun x => x.1 = i) ⊆ ({i} : Finset (Fin m)).sigma (fun _ => univ) := by
  intro x hx; simp only [mem_filter] at hx; simp [mem_sigma, hx.2]

lemma blk_le (A : Finset (Pt m)) (i : Fin m) : blk m A i ≤ i.val + 1 := by
  unfold blk
  calc _ ≤ (({i} : Finset (Fin m)).sigma (fun j => (univ : Finset (Fin (j.val + 1))))).card :=
        card_le_card (filter_fst m A i)
    _ = i.val + 1 := by simp [card_sigma]

lemma card_eq_sum_blk (A : Finset (Pt m)) : A.card = ∑ i, blk m A i := by
  unfold blk; exact card_eq_sum_card_fiberwise (fun x _ => mem_univ x.1)

/-- Every capped vector of block sizes is realised. -/
lemma realize (c : Fin m → ℕ) (hc : ∀ i, c i ≤ i.val + 1) :
    blk m ((univ : Finset (Fin m)).sigma (fun i => univ.filter (fun y : Fin (i.val + 1) => y.val < c i)))
      = c := by
  funext i
  unfold blk
  have : ((univ : Finset (Fin m)).sigma (fun i => univ.filter (fun y : Fin (i.val + 1) => y.val < c i))).filter
      (fun x => x.1 = i) =
      ({i} : Finset (Fin m)).sigma (fun i => univ.filter (fun y : Fin (i.val + 1) => y.val < c i)) := by
    ext x; simp only [mem_filter, mem_sigma, mem_univ, true_and, mem_singleton]; tauto
  rw [this, card_sigma, sum_singleton, Fin.card_filter_val_lt, min_eq_right (hc i)]

/-- Antitone vectors are determined by their multiset of values. -/
lemma antitone_inj (l l' : Fin m → ℕ) (hl : Antitone l) (hl' : Antitone l')
    (h : (univ : Finset (Fin m)).val.map l = univ.val.map l') : l = l' := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  have p1 : (List.ofFn l).Pairwise (· ≥ ·) := (List.sortedGE_ofFn_iff.mpr hl).pairwise
  have p2 : (List.ofFn l').Pairwise (· ≥ ·) := (List.sortedGE_ofFn_iff.mpr hl').pairwise
  exact List.ofFn_injective (h.eq_of_pairwise' p1 p2)

/-- Sorting a capped vector gives a partition inside the staircase. -/
lemma sort_exists (c : Fin m → ℕ) (hc : ∀ i, c i ≤ i.val + 1) :
    ∃ l ∈ stairPart m (∑ i, c i), (univ : Finset (Fin m)).val.map l = univ.val.map c := by
  set μ := (univ : Finset (Fin m)).val.map c
  set L := μ.sort (· ≥ ·)
  have hL : L.length = m := by simp [L, μ]
  let l : Fin m → ℕ := fun j => L.get (Fin.cast hL.symm j)
  have hofFn : List.ofFn l = L := List.ext_get (by simp [hL]) (fun n h1 h2 => by simp [l])
  have hmap : (univ : Finset (Fin m)).val.map l = μ := by
    rw [Fin.univ_val_map, hofFn]; exact Multiset.sort_eq μ _
  have hanti : Antitone l := by
    have hs : L.SortedGE := (Multiset.pairwise_sort μ (· ≥ ·)).sortedGE
    intro a b hab; exact hs (by simpa using hab)
  have hsum : ∑ j, l j = ∑ i, c i := by
    rw [← Finset.sum_map_val, ← Finset.sum_map_val, hmap]
  refine ⟨l, (mem_stairPart m _ l).mpr ⟨?_, hanti, hsum⟩, hmap⟩
  intro j
  by_contra hcon
  push Not at hcon
  -- at least j+1 values of l exceed m - j
  have h1 : j.val + 1 ≤ ((univ : Finset (Fin m)).filter (fun i => m - j < l i)).card := by
    calc j.val + 1 = (Iic j).card := (Fin.card_Iic j).symm
      _ ≤ _ := card_le_card (fun i hi => by
          rw [mem_Iic] at hi
          exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hcon (hanti hi)⟩)
  -- the same count for c
  have h2 : ((univ : Finset (Fin m)).filter (fun i => m - j < l i)).card =
      ((univ : Finset (Fin m)).filter (fun i => m - j < c i)).card := by
    have e1 := Multiset.countP_map l (univ : Finset (Fin m)).val (fun v => m - j < v)
    have e2 := Multiset.countP_map c (univ : Finset (Fin m)).val (fun v => m - j < v)
    rw [hmap] at e1
    exact e1.symm.trans e2
  -- but at most j indices i have i + 1 > m - j
  have h3 : ((univ : Finset (Fin m)).filter (fun i => m - j < c i)).card ≤ j.val := by
    have hsub : (univ : Finset (Fin m)).filter (fun i => m - j < c i) ⊆
        (univ : Finset (Fin m)).filter (fun i => ¬ (i.val < m - j)) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have := hc i; omega
    have hc2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (p := fun i => i.val < m - j)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at hc2
    have := card_le_card hsub
    have hj := j.isLt
    omega
  omega

/-- The types of `k`-subsets are exactly the partitions inside the staircase with `k` cells. -/
theorem image_typ (k : ℕ) :
    ((univ : Finset (Pt m)).powersetCard k).image (typ m) =
      (stairPart m k).image (fun l => (univ : Finset (Fin m)).val.map l) := by
  ext μ
  simp only [mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨l, hl, hmap⟩ := sort_exists m (blk m A) (blk_le m A)
    rw [← card_eq_sum_blk, hA] at hl
    exact ⟨l, hl, hmap⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hb, -, hs⟩ := (mem_stairPart m k l).mp hl
    let c : Fin m → ℕ := fun i => l (Fin.rev i)
    have hc : ∀ i, c i ≤ i.val + 1 := by
      intro i; have := hb (Fin.rev i); simp only [Fin.val_rev] at this; simp only [c]; omega
    have hcm : (univ : Finset (Fin m)).val.map c = univ.val.map l := by
      rw [show c = l ∘ Fin.revPerm by funext i; rfl, ← Multiset.map_map,
        Multiset.map_univ_val_equiv]
    refine ⟨(univ : Finset (Fin m)).sigma (fun i => univ.filter (fun y : Fin (i.val + 1) => y.val < c i)),
      ?_, ?_⟩
    · rw [card_eq_sum_blk, realize m c hc, ← hs]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    · unfold typ; rw [realize m c hc, hcm]

/-- `a(k) := #(partitions inside the staircase (m, ..., 1) with k cells)` equals the number of types. -/
theorem card_types (k : ℕ) :
    (((univ : Finset (Pt m)).powersetCard k).image (typ m)).card = (stairPart m k).card := by
  rw [image_typ, card_image_of_injOn]
  intro l hl l' hl' h
  exact antitone_inj m l l' ((mem_stairPart m k l).mp hl).2.1 ((mem_stairPart m k l').mp hl').2.1 h

/-- **V3 (staircase, small k)**: for `1 ≤ k` and `2k < N = m(m+1)/2`, the number of partitions inside
the staircase `(m, ..., 1)` with `k` cells is at most the number with `k + 1` cells. -/
theorem stairPart_mono (k : ℕ) (hk : 1 ≤ k) (hN : 2 * k < m * (m + 1) / 2) :
    (stairPart m k).card ≤ (stairPart m (k + 1)).card := by
  rw [← card_types, ← card_types]; exact stair_types_mono m k hk hN

end Staircase.StairTypes
