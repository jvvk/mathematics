import Mathlib
import LeanProofs.QMiddleLevels.Count

/-!
# An involution of a binary q-Fano plane (Lemma 3 of the q-Fano report)

`V = 𝔽₂⁷`. A *design* is a set `D` of 3-dimensional subspaces (blocks) such that every 2-dimensional subspace
(line) lies in exactly one block. Let `g` be a linear involution of `V`, `g ≠ 1`, permuting the blocks, and let
`W = ker (g - 1)` be its fixed space. Then `dim W = 4` and exactly one block lies in `W`.

Proof (following the report, Section 6).
1. `N = g - 1` has `N² = 0` (characteristic 2), so `range N ≤ ker N = W` and `f = dim W ∈ {4, 5, 6}`.
2. A block `B` with `g B = B` and `B ≰ W` meets `W` in a line, so it has exactly four moved vectors; every moved
   vector `x` lies in exactly one such block (the block of the line `⟨x, g x⟩`). So `128 - 2^f = 4 b`.
3. Every line of `W` is fixed by `g`, so its block is fixed: either a block inside `W` (seven lines of `W`) or a
   fixed block not inside `W` (one line of `W`). So `#lines(W) = 7 c + b`, and `6 · #lines(W) = (2^f-1)(2^f-2)`.
4. For `f = 4, 5, 6` this reads `35 = 7c + 28`, `155 = 7c + 24`, `651 = 7c + 16`; only `f = 4`, `c = 1` is possible.
-/

namespace QFano

open Module Submodule

abbrev V := Fin 7 → ZMod 2

/-- A binary q-Fano plane (Steiner structure `S₂(2,3,7)`): 3-dimensional blocks, each line in exactly one. -/
structure IsDesign (D : Set (Submodule (ZMod 2) V)) : Prop where
  dim_block : ∀ B ∈ D, finrank (ZMod 2) B = 3
  unique_block : ∀ L : Submodule (ZMod 2) V, finrank (ZMod 2) L = 2 → ∃! B, B ∈ D ∧ L ≤ B

/-- The fixed space of a linear map. -/
def fixSpace (g : V →ₗ[ZMod 2] V) : Submodule (ZMod 2) V := LinearMap.ker (g - LinearMap.id)

instance : Finite (Submodule (ZMod 2) V) :=
  Finite.of_injective (fun U : Submodule (ZMod 2) V => (U : Set V)) SetLike.coe_injective

theorem two_smul_V (v : V) : v + v = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply]; generalize v i = a; fin_cases a <;> decide

/-- A subspace of dimension `f` has `2^f` elements. -/
theorem card_sub (U : Submodule (ZMod 2) V) : Nat.card U = 2 ^ finrank (ZMod 2) U := by
  classical
  haveI := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Lines inside a subspace `U` correspond to 2-dimensional subspaces of `U`. -/
def linesIn (U : Submodule (ZMod 2) V) :
    {L : Submodule (ZMod 2) V // finrank (ZMod 2) L = 2 ∧ L ≤ U} ≃
      {L' : Submodule (ZMod 2) U // finrank (ZMod 2) L' = 2} where
  toFun L := ⟨comap U.subtype L.1, by
    have h : map U.subtype (comap U.subtype L.1) = L.1 := by
      rw [map_comap_subtype]; exact inf_eq_right.mpr L.2.2
    exact (LinearEquiv.finrank_eq (equivMapOfInjective _ U.injective_subtype _)).trans
      (by rw [h]; exact L.2.1)⟩
  invFun L' := ⟨map U.subtype L'.1, by
    refine ⟨?_, map_subtype_le U L'.1⟩
    rw [← LinearEquiv.finrank_eq (equivMapOfInjective _ U.injective_subtype _), L'.2]⟩
  left_inv L := by
    ext1; simp only; rw [map_comap_subtype]; exact inf_eq_right.mpr L.2.2
  right_inv L' := by ext1; exact comap_map_eq_of_injective U.injective_subtype _

/-- `6 · #(lines in U) = (2^f - 1)(2^f - 2)` for `f = dim U ≥ 2`. -/
theorem card_linesIn (U : Submodule (ZMod 2) V) (h2 : 2 ≤ finrank (ZMod 2) U) :
    Nat.card {L : Submodule (ZMod 2) V // finrank (ZMod 2) L = 2 ∧ L ≤ U} * 6 =
      (2 ^ finrank (ZMod 2) U - 1) * (2 ^ finrank (ZMod 2) U - 2) := by
  rw [Nat.card_congr (linesIn U)]
  have := QMiddleLevels.card_subspaces_mul (K := ZMod 2) (V := U) (k := 2) h2
  simp only [ZMod.card, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at this
  norm_num at this
  linarith [this]

noncomputable instance : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _

section Inv

variable (g : V ≃ₗ[ZMod 2] V) (hg2 : ∀ v, g (g v) = v)
include hg2

omit hg2 in
theorem mem_fixSpace {v : V} : v ∈ fixSpace (g : V →ₗ[ZMod 2] V) ↔ g v = v := by
  simp [fixSpace, sub_eq_zero]

/-- `g (g v - v) = g v - v`: the image of `g - 1` is fixed (characteristic 2). -/
theorem g_sub_fixed (v : V) : g (g v - v) = g v - v := by
  rw [map_sub, hg2, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, two_smul_V, two_smul_V]

/-- The fixed space has dimension at least 4. -/
theorem four_le_finrank_fix : 4 ≤ finrank (ZMod 2) (fixSpace (g : V →ₗ[ZMod 2] V)) := by
  set N : V →ₗ[ZMod 2] V := (g : V →ₗ[ZMod 2] V) - LinearMap.id
  have hle : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.mem_ker, N, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [g_sub_fixed g hg2, sub_self]
  have h1 := LinearMap.finrank_range_add_finrank_ker N
  have h2 := Submodule.finrank_mono hle
  rw [Module.finrank_fin_fun] at h1
  change 4 ≤ finrank (ZMod 2) (LinearMap.ker N)
  omega

/-- A fixed block not inside `W` meets `W` in a line. -/
theorem finrank_inf_fix (B : Submodule (ZMod 2) V) (hB3 : finrank (ZMod 2) B = 3)
    (hinv : ∀ x ∈ B, g x ∈ B) (hnot : ¬ B ≤ fixSpace (g : V →ₗ[ZMod 2] V)) :
    finrank (ZMod 2) (B ⊓ fixSpace (g : V →ₗ[ZMod 2] V) : Submodule (ZMod 2) V) = 2 := by
  set N : V →ₗ[ZMod 2] V := (g : V →ₗ[ZMod 2] V) - LinearMap.id with hNdef
  have hN : ∀ x ∈ B, N x ∈ B := fun x hx => B.sub_mem (hinv x hx) hx
  set NB : B →ₗ[ZMod 2] B := N.restrict hN
  have hker : LinearMap.ker NB = comap B.subtype (fixSpace (g : V →ₗ[ZMod 2] V)) := by
    ext x
    simp only [LinearMap.mem_ker, mem_comap, subtype_apply, NB, mem_fixSpace g, Subtype.ext_iff,
      LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero, N, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, sub_eq_zero]
  have hle : LinearMap.range NB ≤ LinearMap.ker NB := by
    rintro _ ⟨v, rfl⟩
    rw [hker, mem_comap, subtype_apply, mem_fixSpace g]
    simp only [NB, LinearMap.coe_restrict_apply, N, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    exact g_sub_fixed g hg2 v
  have hne : LinearMap.range NB ≠ ⊥ := by
    obtain ⟨x, hxB, hxW⟩ := Set.not_subset.mp hnot
    intro h
    have : NB ⟨x, hxB⟩ ∈ LinearMap.range NB := ⟨_, rfl⟩
    rw [h, mem_bot] at this
    apply hxW
    rw [SetLike.mem_coe, mem_fixSpace g]
    have := congrArg Subtype.val this
    simpa [NB, N, sub_eq_zero] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker NB
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank (ZMod 2) (LinearMap.range NB) ≠ 0 := fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  rw [hB3] at h1
  have hk : finrank (ZMod 2) (LinearMap.ker NB) = 2 := by omega
  rw [← map_comap_subtype, ← hker]
  exact (LinearEquiv.finrank_eq (equivMapOfInjective _ B.injective_subtype _)).symm.trans hk

end Inv

/-- Two blocks containing the same line are equal. -/
theorem block_eq {D : Set (Submodule (ZMod 2) V)} (hD : IsDesign D) {L B B' : Submodule (ZMod 2) V}
    (hL : finrank (ZMod 2) L = 2) (hB : B ∈ D) (hB' : B' ∈ D) (h : L ≤ B) (h' : L ≤ B') : B = B' :=
  (hD.unique_block L hL).unique ⟨hB, h⟩ ⟨hB', h'⟩

/-- Over `𝔽₂`, two distinct nonzero vectors span a line. -/
theorem finrank_pair {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    finrank (ZMod 2) (span (ZMod 2) (Set.range ![x, y])) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    obtain rfl | rfl := h01 s
    all_goals obtain rfl | rfl := h01 t
    all_goals simp only [zero_smul, one_smul, zero_add, add_zero] at hst
    · exact ⟨rfl, rfl⟩
    · exact absurd hst hy
    · exact absurd hst hx
    · exfalso; apply hxy
      have := congrArg (· + y) hst
      simpa [add_assoc, two_smul_V] using this
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Lemma 3** (dimension part and the unique pointwise fixed block). -/
theorem involution_fixSpace (D : Set (Submodule (ZMod 2) V)) (hD : IsDesign D)
    (g : V ≃ₗ[ZMod 2] V) (hg2 : ∀ v, g (g v) = v) (hg1 : ∃ v, g v ≠ v)
    (hgD : ∀ B ∈ D, B.map (g : V →ₗ[ZMod 2] V) ∈ D) :
    finrank (ZMod 2) (fixSpace g) = 4 ∧ ∃! B, B ∈ D ∧ B ≤ fixSpace g := by
  classical
  set W := fixSpace (g : V →ₗ[ZMod 2] V) with hW
  set f := finrank (ZMod 2) W
  have hf4 : 4 ≤ f := four_le_finrank_fix g hg2
  have hf6 : f ≤ 6 := by
    obtain ⟨v, hv⟩ := hg1
    have hne : W ≠ ⊤ := by
      intro h
      have : v ∈ W := by rw [h]; exact mem_top
      exact hv ((mem_fixSpace g).mp this)
    have := Submodule.finrank_lt hne
    rw [Module.finrank_fin_fun] at this; omega
  -- a block containing a line `L` with `L ≤ g B` is fixed
  have hfixB : ∀ L B : Submodule (ZMod 2) V, finrank (ZMod 2) L = 2 → B ∈ D → L ≤ B →
      L ≤ B.map (g : V →ₗ[ZMod 2] V) → B.map (g : V →ₗ[ZMod 2] V) = B :=
    fun L B hL hB h h' => block_eq hD hL (hgD B hB) hB h' h
  have hinv : ∀ B : Submodule (ZMod 2) V, B.map (g : V →ₗ[ZMod 2] V) = B → ∀ x ∈ B, g x ∈ B := by
    intro B hB x hx; rw [← hB]; exact mem_map_of_mem hx
  -- the two kinds of fixed block
  set Dc := Finset.univ.filter (fun B : Submodule (ZMod 2) V => B ∈ D ∧ B ≤ W)
  set Db := Finset.univ.filter (fun B : Submodule (ZMod 2) V =>
    B ∈ D ∧ B.map (g : V →ₗ[ZMod 2] V) = B ∧ ¬ B ≤ W)
  have hDbW : ∀ B ∈ Db, finrank (ZMod 2) (B ⊓ W : Submodule (ZMod 2) V) = 2 := by
    intro B hB
    simp only [Db, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    exact finrank_inf_fix g hg2 B (hD.dim_block B hB.1) (hinv B hB.2.1) hB.2.2
  -- moved vectors: 128 - 2^f = 4 b
  set S := Finset.univ.filter (fun x : V => g x ≠ x)
  have hS : S.card + 2 ^ f = 128 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : V => g x ≠ x)
    have hfix : (Finset.univ.filter (fun x : V => ¬ g x ≠ x)).card = 2 ^ f := by
      rw [← card_sub W, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [not_not]; exact (mem_fixSpace g).symm))
    rw [hfix, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    simpa [S] using h
  have hcardF : ∀ U : Submodule (ZMod 2) V,
      (Finset.univ.filter (fun x : V => x ∈ U)).card = 2 ^ finrank (ZMod 2) U := fun U => by
    rw [← card_sub U, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hmovedline : ∀ x ∈ S, finrank (ZMod 2) (span (ZMod 2) (Set.range ![x, g x])) = 2 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact finrank_pair hx0 (fun h => hx0 (by rw [← hg2 x, h, map_zero])) (Ne.symm hx)
  have hlineB : ∀ x B, B.map (g : V →ₗ[ZMod 2] V) = B → x ∈ B →
      span (ZMod 2) (Set.range ![x, g x]) ≤ B := by
    intro x B hB hx
    rw [span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact hx
    · exact hinv B hB x hx
  have hSb : S.card = 4 * Db.card := by
    have hcover : S = Db.biUnion (fun B => S.filter (fun x => x ∈ B)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hx => ?_, fun ⟨B, _, hx, _⟩ => hx⟩
      obtain ⟨B, ⟨hBD, hlB⟩, -⟩ := hD.unique_block _ (hmovedline x hx)
      have hxB : x ∈ B := hlB (subset_span ⟨0, rfl⟩)
      have hgxB : g x ∈ B := hlB (subset_span ⟨1, rfl⟩)
      have hmap : B.map (g : V →ₗ[ZMod 2] V) = B := by
        refine hfixB _ B (hmovedline x hx) hBD hlB ?_
        rw [span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact ⟨g x, hgxB, hg2 x⟩
        · exact mem_map_of_mem hxB
      refine ⟨B, ?_, hx, hxB⟩
      simp only [Db, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hBD, hmap, fun hle => ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx ((mem_fixSpace g).mp (hle hxB))
    have hdisj : (Db : Set (Submodule (ZMod 2) V)).PairwiseDisjoint
        (fun B => S.filter (fun x => x ∈ B)) := by
      intro B hB B' hB' hne
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Db] at hB hB'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter] at hx hx'
      exact hne (block_eq hD (hmovedline x hx.1) hB.1 hB'.1 (hlineB x B hB.2.1 hx.2)
        (hlineB x B' hB'.2.1 hx'.2))
    have hfib : ∀ B ∈ Db, (S.filter (fun x => x ∈ B)).card = 4 := by
      intro B hB
      have h8 := hcardF B
      rw [hD.dim_block B (by simp only [Db, Finset.mem_filter] at hB; exact hB.2.1)] at h8
      have h4 := hcardF (B ⊓ W)
      rw [hDbW B hB] at h4
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun x : V => x ∈ B)) (fun x => g x ≠ x)
      have e1 : (Finset.univ.filter (fun x : V => x ∈ B)).filter (fun x => g x ≠ x) =
          S.filter (fun x => x ∈ B) := by
        ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have e2 : (Finset.univ.filter (fun x : V => x ∈ B)).filter (fun x => ¬ g x ≠ x) =
          Finset.univ.filter (fun x : V => x ∈ B ⊓ W) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, mem_inf]
        exact and_congr_right (fun _ => (mem_fixSpace g).symm)
      rw [e1, e2, h8, h4] at hsplit
      omega
    rw [hcover, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- lines of W: #lines = 7 c + b
  set LW := Finset.univ.filter (fun L : Submodule (ZMod 2) V => finrank (ZMod 2) L = 2 ∧ L ≤ W)
  have hLW : LW.card * 6 = (2 ^ f - 1) * (2 ^ f - 2) := by
    rw [← card_linesIn W (by omega), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hlinesF : ∀ U : Submodule (ZMod 2) V, 2 ≤ finrank (ZMod 2) U →
      (Finset.univ.filter (fun L : Submodule (ZMod 2) V => finrank (ZMod 2) L = 2 ∧ L ≤ U)).card * 6 =
        (2 ^ finrank (ZMod 2) U - 1) * (2 ^ finrank (ZMod 2) U - 2) := fun U hU => by
    rw [← card_linesIn U hU, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hLcb : LW.card = 7 * Dc.card + Db.card := by
    have hcover : LW = (Dc ∪ Db).biUnion (fun B => LW.filter (fun L => L ≤ B)) := by
      ext L
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun hL => ?_, fun ⟨B, _, hL, _⟩ => hL⟩
      have hL' := hL
      simp only [LW, Finset.mem_filter, Finset.mem_univ, true_and] at hL'
      obtain ⟨B, ⟨hBD, hLB⟩, -⟩ := hD.unique_block L hL'.1
      have hmap : B.map (g : V →ₗ[ZMod 2] V) = B := by
        refine hfixB L B hL'.1 hBD hLB fun y hy => ?_
        have := (mem_fixSpace g).mp (hL'.2 hy)
        exact ⟨y, hLB hy, this⟩
      refine ⟨B, ?_, hL, hLB⟩
      by_cases hBW : B ≤ W
      · left; simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hBD, hBW⟩
      · right; simp only [Db, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hBD, hmap, hBW⟩
    have hDD : Disjoint Dc Db := by
      rw [Finset.disjoint_left]
      intro B hB hB'
      simp only [Dc, Db, Finset.mem_filter, Finset.mem_univ, true_and] at hB hB'
      exact hB'.2.2 hB.2
    have hdisj : ((Dc ∪ Db : Finset _) : Set (Submodule (ZMod 2) V)).PairwiseDisjoint
        (fun B => LW.filter (fun L => L ≤ B)) := by
      intro B hB B' hB' hne
      have hBD : B ∈ D := by
        rcases Finset.mem_union.mp hB with h | h <;> simp only [Dc, Db, Finset.mem_filter] at h <;> exact h.2.1
      have hBD' : B' ∈ D := by
        rcases Finset.mem_union.mp hB' with h | h <;> simp only [Dc, Db, Finset.mem_filter] at h <;> exact h.2.1
      rw [Function.onFun, Finset.disjoint_left]
      intro L hL hL'
      simp only [LW, Finset.mem_filter, Finset.mem_univ, true_and] at hL hL'
      exact hne (block_eq hD hL.1.1 hBD hBD' hL.2 hL'.2)
    have hc : ∀ B ∈ Dc, (LW.filter (fun L => L ≤ B)).card = 7 := by
      intro B hB
      simp only [Dc, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have h := hlinesF B (by rw [hD.dim_block B hB.1]; norm_num)
      rw [hD.dim_block B hB.1] at h
      have e : LW.filter (fun L => L ≤ B) =
          Finset.univ.filter (fun L : Submodule (ZMod 2) V => finrank (ZMod 2) L = 2 ∧ L ≤ B) := by
        ext L; simp only [LW, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hB.2⟩, h.2⟩⟩
      rw [e]; norm_num at h; omega
    have hb : ∀ B ∈ Db, (LW.filter (fun L => L ≤ B)).card = 1 := by
      intro B hB
      have h := hlinesF (B ⊓ W) (by rw [hDbW B hB])
      rw [hDbW B hB] at h
      have e : LW.filter (fun L => L ≤ B) =
          Finset.univ.filter (fun L : Submodule (ZMod 2) V => finrank (ZMod 2) L = 2 ∧ L ≤ B ⊓ W) := by
        ext L; simp only [LW, Finset.mem_filter, Finset.mem_univ, true_and, le_inf_iff]
        exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
      rw [e]; rw [show (2 : ℕ) ^ 2 = 4 from rfl] at h; omega
    rw [hcover, Finset.card_biUnion hdisj, Finset.sum_union hDD, Finset.sum_congr rfl hc,
      Finset.sum_congr rfl hb, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  -- arithmetic
  have hf : f = 4 ∧ Dc.card = 1 := by
    obtain h | h | h : f = 4 ∨ f = 5 ∨ f = 6 := by omega
    all_goals rw [h] at hS hLW; norm_num at hS hLW; omega
  refine ⟨hf.1, ?_⟩
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hf.2
  refine ⟨B, ?_, ?_⟩
  · have : B ∈ Dc := by rw [hB]; exact Finset.mem_singleton_self B
    simpa [Dc] using this
  · intro B' hB'
    have : B' ∈ Dc := by simpa [Dc] using hB'
    rw [hB] at this; exact Finset.mem_singleton.mp this

end QFano
