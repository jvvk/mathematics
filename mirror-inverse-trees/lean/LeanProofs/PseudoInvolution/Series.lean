import LeanProofs.PseudoInvolution.Finite

/-!
# Stanley, EC1 supplement, Chapter 6, Problem 2(b): from signed counts to `F(-F(-x)) = x`

This is the generating-function step of the note's Theorem A, which the note treats as standard.

* `TS c ε` counts valid `φ`-trees of each size with weight `ε ^ (number of nodes)`; `F = TS c 1`, `G = TS c (-1)`.
* `OS c εi εo` counts valid `F(G)`-objects with weight `εi ^ (inner nodes) * εo ^ (outer nodes)`.
* Splitting at the root (an explicit bijection between nodes and (type, list of units)) gives
  `TS_eq : T = X + ε • φ(X T)` and `OS_eq : O = T + εo • φ(T O)`, where `φ = phiS c` has coefficients `c_k`
  (`c_0` ignored).
* `eq_of_contract`: such an equation has only one solution, because the right side is a contraction in the
  `X`-adic sense.
* Substitution turns `F = X + φ(XF)` into `F(G) = G + φ(G · F(G))`, which is `OS_eq` for the inner sign; so the
  signed count of `F(G)`-objects is `F(G)`, and by the involution (`signed_objs`) it is `X`.

Main results: `G_eq : G = -F(-x)` and `pseudo_involution : F(-F(-x)) = x ∧ (-F(-x))(F(x)) = x`, for every `c`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PseudoInvolution

open PowerSeries Finset Classical

attribute [local irreducible] PowerSeries.subst

/-! ## Products over pairs and lists of units -/

section Lists

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma sum_pairs (S : ℕ → Finset α) (T : ℕ → Finset β) (sa : α → ℕ) (hS : ∀ i, ∀ a ∈ S i, sa a = i)
    (f : α → ℤ) (g : β → ℤ) (n : ℕ) :
    ∑ q ∈ (antidiagonal n).biUnion (fun p => S p.1 ×ˢ T p.2), f q.1 * g q.2 =
      ∑ p ∈ antidiagonal n, (∑ a ∈ S p.1, f a) * (∑ b ∈ T p.2, g b) := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
  · intro p hp p' hp' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    apply hne
    have e1 := hS _ _ h1.1
    have e2 := hS _ _ h2.1
    rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hp hp'
    simp only at e1 e2
    exact Prod.ext (by omega) (by omega)

variable (us : ℕ → Finset α)

/-- Lists of `k` units of total size `n`, a unit of size `m` being drawn from `us m`. -/
def lists : ℕ → ℕ → Finset (List α)
  | 0, n => if n = 0 then {[]} else ∅
  | k + 1, n => ((antidiagonal n).biUnion fun p => us p.1 ×ˢ lists k p.2).image fun q => q.1 :: q.2

/-- The weighted count of lists of `k` units is the `k`-th power of the units' series. -/
lemma sum_lists (sz : α → ℕ) (hus : ∀ m, ∀ u ∈ us m, sz u = m) (w : α → ℤ) :
    ∀ k n, ∑ l ∈ lists us k n, (l.map w).prod = coeff n ((mk fun m => ∑ u ∈ us m, w u) ^ k)
  | 0, n => by by_cases h : n = 0 <;> simp [lists, h, coeff_one]
  | k + 1, n => by
      rw [lists, Finset.sum_image (fun q _ q' _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
      simp only [List.map_cons, List.prod_cons]
      rw [sum_pairs us (lists us k) sz hus w (fun l => (l.map w).prod) n, pow_succ', coeff_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_mk, sum_lists sz hus w k p.2]

lemma mem_lists (sz : α → ℕ) (hus : ∀ m, ∀ u ∈ us m, sz u = m) :
    ∀ k n l, l ∈ lists us k n ↔ l.length = k ∧ (∀ u ∈ l, u ∈ us (sz u)) ∧ (l.map sz).sum = n
  | 0, n, [] => by by_cases h : n = 0 <;> simp [lists, h, eq_comm]
  | 0, n, u :: l => by by_cases h : n = 0 <;> simp [lists, h]
  | k + 1, n, [] => by simp [lists]
  | k + 1, n, u :: l => by
      rw [lists, mem_image]
      constructor
      · rintro ⟨⟨u', l'⟩, hq, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [mem_biUnion] at hq
        obtain ⟨⟨i, j⟩, hij, hq⟩ := hq
        rw [mem_product] at hq
        rw [HasAntidiagonal.mem_antidiagonal] at hij
        have hu := hus _ _ hq.1
        obtain ⟨h1, h2, h3⟩ := (mem_lists sz hus k j l').1 hq.2
        simp only at hu hij
        refine ⟨by simp [h1], fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          · rw [hu]; exact hq.1
          · exact h2 v hv
        · simp only [List.map_cons, List.sum_cons]; omega
      · rintro ⟨hlen, hmem, hsum⟩
        refine ⟨(u, l), mem_biUnion.2 ⟨(sz u, (l.map sz).sum), ?_, mem_product.2 ⟨hmem u (by simp),
          (mem_lists sz hus k _ l).2 ⟨by simpa using hlen, fun v hv => hmem v (by simp [hv]), rfl⟩⟩⟩, rfl⟩
        rw [HasAntidiagonal.mem_antidiagonal]; simpa using hsum

end Lists

/-! ## Substitution, coefficientwise, and uniqueness -/

lemma coeff_pow_eq_zero {P : ℤ⟦X⟧} (hP : constantCoeff P = 0) {n k : ℕ} (h : n < k) :
    coeff n (P ^ k) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hP) k) n h

lemma coeff_subst_range (φ P : ℤ⟦X⟧) (hP : constantCoeff P = 0) (n : ℕ) :
    coeff n (φ.subst P) = ∑ k ∈ range (n + 1), coeff k φ * coeff n (P ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hP), finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp
  · intro k hk
    rw [Function.mem_support] at hk
    rw [coe_range, Set.mem_Iio]
    by_contra h
    exact hk (by rw [coeff_pow_eq_zero hP (by omega), smul_zero])

lemma subst_sub_dvd (φ : ℤ⟦X⟧) {P Q : ℤ⟦X⟧} (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0) {m : ℕ}
    (h : X ^ m ∣ P - Q) : X ^ m ∣ φ.subst P - φ.subst Q := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, coeff_subst_range φ P hP, coeff_subst_range φ Q hQ, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 := X_pow_dvd_iff.1 (h.trans (sub_dvd_pow_sub_pow P Q k)) j hj
  rw [map_sub, sub_eq_zero] at h2
  rw [h2, sub_self]

/-- A fixed-point equation `K = B + Φ K` whose `Φ` gains a power of `X` has at most one solution. -/
lemma eq_of_contract (Φ : ℤ⟦X⟧ → ℤ⟦X⟧) (hΦ : ∀ a b m, X ^ m ∣ a - b → X ^ (m + 1) ∣ Φ a - Φ b)
    (B K₁ K₂ : ℤ⟦X⟧) (h₁ : K₁ = B + Φ K₁) (h₂ : K₂ = B + Φ K₂) : K₁ = K₂ := by
  have key : ∀ m, X ^ m ∣ K₁ - K₂ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have e : K₁ - K₂ = Φ K₁ - Φ K₂ := by
          calc K₁ - K₂ = (B + Φ K₁) - (B + Φ K₂) := by rw [← h₁, ← h₂]
            _ = Φ K₁ - Φ K₂ := by ring
        rw [e]; exact hΦ _ _ _ ih
  rw [← sub_eq_zero]
  ext n
  simpa using X_pow_dvd_iff.1 (key (n + 1)) n (by omega)

/-- `a ↦ ε • φ(G a)` is such a contraction when `G` has no constant term. -/
lemma contract (φ G : ℤ⟦X⟧) (hG : constantCoeff G = 0) (ε : ℤ) :
    ∀ a b m, X ^ m ∣ a - b → X ^ (m + 1) ∣ ε • φ.subst (G * a) - ε • φ.subst (G * b) := by
  intro a b m h
  have hX : X ^ (m + 1) ∣ G * a - G * b := by
    rw [← mul_sub, pow_succ']; exact mul_dvd_mul (X_dvd_iff.2 hG) h
  have := subst_sub_dvd φ (P := G * a) (Q := G * b) (by simp [hG]) (by simp [hG]) hX
  rw [X_pow_dvd_iff] at this ⊢
  intro j hj
  rw [← smul_sub, map_smul, this j hj, smul_zero]

lemma rescale_subst (r : ℤ) (f : ℤ⟦X⟧) {P : ℤ⟦X⟧} (hP : HasSubst P) :
    rescale r (f.subst P) = f.subst (rescale r P) := by
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hP (HasSubst.smul_X' r)]

lemma rescale_neg_one_X : rescale (-1 : ℤ) X = -X := by
  ext n
  simp only [coeff_rescale, coeff_X, map_neg]
  split_ifs with h <;> simp [h]

variable (c : ℕ → ℕ)

/-! ## The series -/

/-- `c_k` with `c_0` ignored (`φ` has no constant term). -/
def ck (k : ℕ) : ℕ := if k = 0 then 0 else c k

/-- `φ(t) = ∑_{k ≥ 1} c_k t^k`. -/
noncomputable def phiS : ℤ⟦X⟧ := mk fun k => (ck c k : ℤ)

/-- Weight of a tree: `ε ^ (number of nodes)`. -/
def tw (ε : ℤ) (g : Tree) : ℤ := ε ^ tnodes g

/-- Weight of an object: `εi ^ (inner nodes) * εo ^ (outer nodes)`. -/
def ow (εi εo : ℤ) (A : Obj) : ℤ := εi ^ oinner A * εo ^ oouter A

/-- Trees counted by size, each with weight `ε ^ nodes`. `F = TS c 1`, `G = TS c (-1)`. -/
noncomputable def TS (ε : ℤ) : ℤ⟦X⟧ := mk fun n => ∑ g ∈ trees c n, tw ε g

/-- `F(G)`-objects counted by size with weight `εi ^ inner * εo ^ outer`. -/
noncomputable def OS (εi εo : ℤ) : ℤ⟦X⟧ := mk fun n => ∑ A ∈ objs c n, ow εi εo A

/-! ## Size classes 0 and 1 -/

lemma trees_zero : trees c 0 = ∅ := by
  ext g; simp only [mem_trees, Finset.notMem_empty, iff_false, not_and]
  intro hv h0; have := tsize_pos c g hv; omega

lemma objs_zero : objs c 0 = ∅ := by
  ext A; simp only [mem_objs, Finset.notMem_empty, iff_false, not_and]
  intro hv h0; have := osize_pos c A hv; omega

lemma objs_one : objs c 1 = {a} := by
  ext A; simp only [mem_objs, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, h1⟩; exact eq_a_of_size_one c A hv h1
  · rintro rfl; simp [a, ovalid, tvalid, osize, tsize]

lemma constantCoeff_TS (ε : ℤ) : constantCoeff (TS c ε) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, TS, coeff_mk, trees_zero, Finset.sum_empty]

/-! ## Lists of children -/

/-- A tree as a unit of a node (with its head atom): size `1 + tsize g`. -/
def tusz (g : Tree) : ℕ := 1 + tsize g

noncomputable def tunits (m : ℕ) : Finset Tree := if m = 0 then ∅ else trees c (m - 1)

lemma tunits_sz : ∀ m, ∀ g ∈ tunits c m, tusz g = m := by
  intro m g hg
  unfold tunits at hg
  split_ifs at hg with h
  · simp at hg
  · rw [mem_trees] at hg; unfold tusz; omega

lemma mem_tunits (g : Tree) : g ∈ tunits c (tusz g) ↔ tvalid c g := by
  unfold tunits tusz; rw [if_neg (by omega), mem_trees]; simp

lemma mk_tunits (ε : ℤ) : (mk fun m => ∑ g ∈ tunits c m, tw ε g) = X * TS c ε := by
  ext m
  cases m with
  | zero => simp [tunits]
  | succ m => rw [coeff_mk, coeff_succ_X_mul, TS, coeff_mk]; simp [tunits]

lemma tsizeL_eq : ∀ gs : List Tree, tsizeL gs = (gs.map tusz).sum
  | [] => rfl
  | g :: gs => by simp only [tsizeL, List.map_cons, List.sum_cons, tusz, tsizeL_eq gs]

lemma tw_prod (ε : ℤ) : ∀ gs : List Tree, ε ^ tnodesL gs = (gs.map (tw ε)).prod
  | [] => by simp [tnodesL]
  | g :: gs => by simp only [tnodesL, List.map_cons, List.prod_cons, tw, pow_add, tw_prod ε gs]

lemma tvalidL_iff : ∀ gs : List Tree, tvalidL c gs ↔ ∀ g ∈ gs, tvalid c g
  | [] => by simp [tvalidL]
  | g :: gs => by simp [tvalidL, tvalidL_iff gs]

/-- Unit of an outer node: an inner tree and an object, size `tsize g + osize A`. -/
def ousz (u : Tree × Obj) : ℕ := tsize u.1 + osize u.2

noncomputable def ounits (m : ℕ) : Finset (Tree × Obj) :=
  (antidiagonal m).biUnion fun p => trees c p.1 ×ˢ objs c p.2

lemma ounits_sz : ∀ m, ∀ u ∈ ounits c m, ousz u = m := by
  intro m u hu
  simp only [ounits, mem_biUnion, mem_product, HasAntidiagonal.mem_antidiagonal, mem_trees, mem_objs] at hu
  obtain ⟨p, hp, ⟨-, h1⟩, -, h2⟩ := hu
  unfold ousz; omega

lemma mem_ounits (u : Tree × Obj) : u ∈ ounits c (ousz u) ↔ tvalid c u.1 ∧ ovalid c u.2 := by
  simp only [ounits, mem_biUnion, mem_product, HasAntidiagonal.mem_antidiagonal, mem_trees, mem_objs, ousz]
  constructor
  · rintro ⟨p, -, ⟨h1, -⟩, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(tsize u.1, osize u.2), rfl, ⟨h1, rfl⟩, h2, rfl⟩

def uw (εi εo : ℤ) (u : Tree × Obj) : ℤ := tw εi u.1 * ow εi εo u.2

lemma mk_ounits (εi εo : ℤ) : (mk fun m => ∑ u ∈ ounits c m, uw εi εo u) = TS c εi * OS c εi εo := by
  ext m
  rw [coeff_mk, coeff_mul, ounits]
  simp only [uw]
  rw [sum_pairs (trees c) (objs c) tsize (fun i g hg => ((mem_trees c).1 hg).2) (tw εi) (ow εi εo) m]
  simp only [TS, OS, coeff_mk]

lemma osizeL_eq : ∀ us : List (Tree × Obj), osizeL us = (us.map ousz).sum
  | [] => rfl
  | (g, A) :: us => by simp only [osizeL, List.map_cons, List.sum_cons, ousz, osizeL_eq us]

lemma uw_prod (εi εo : ℤ) : ∀ us : List (Tree × Obj),
    εi ^ oinnerL us * εo ^ oouterL us = (us.map (uw εi εo)).prod
  | [] => by simp [oinnerL, oouterL]
  | (g, A) :: us => by
      simp only [oinnerL, oouterL, List.map_cons, List.prod_cons, uw, tw, ow, pow_add, ← uw_prod εi εo us]
      ring

lemma ovalidL_iff : ∀ us : List (Tree × Obj), ovalidL c us ↔ ∀ u ∈ us, tvalid c u.1 ∧ ovalid c u.2
  | [] => by simp [ovalidL]
  | (g, A) :: us => by simp [ovalidL, ovalidL_iff us, and_assoc]

/-! ## Splitting at the root -/

/-- Read a tree node as (arity, type, children). -/
def tdec : Tree → Σ _ : ℕ, ℕ × List Tree
  | .atom => ⟨0, 0, []⟩
  | .node t gs => ⟨gs.length, t, gs⟩

/-- **Splitting a tree at its root.** -/
theorem trees_sum (ε : ℤ) (n : ℕ) :
    ∑ g ∈ trees c n, tw ε g = (if n = 1 then 1 else 0) +
      ε * ∑ k ∈ range (n + 1), (ck c k : ℤ) * ∑ gs ∈ lists (tunits c) k n, (gs.map (tw ε)).prod := by
  rw [← Finset.sum_filter_add_sum_filter_not (trees c n) (fun g => g = Tree.atom)]
  congr 1
  · have hfil : (trees c n).filter (fun g => g = Tree.atom) = if n = 1 then {Tree.atom} else ∅ := by
      ext g
      rw [Finset.mem_filter, mem_trees]
      split_ifs with h
      · rw [Finset.mem_singleton]
        refine ⟨fun h' => h'.2, ?_⟩
        rintro rfl; exact ⟨⟨trivial, by simp [tsize, h]⟩, rfl⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro ⟨-, hs⟩ rfl; simp [tsize] at hs; omega
    rw [hfil]
    split_ifs
    · rw [Finset.sum_singleton]; simp [tw, tnodes]
    · rw [Finset.sum_empty]
  · have hus := tunits_sz c
    symm
    calc ε * ∑ k ∈ range (n + 1), (ck c k : ℤ) * ∑ gs ∈ lists (tunits c) k n, (gs.map (tw ε)).prod
        = ∑ x ∈ (range (n + 1)).sigma (fun k => range (ck c k) ×ˢ lists (tunits c) k n),
            ε * (x.2.2.map (tw ε)).prod := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = ∑ g ∈ (trees c n).filter (fun g => ¬ g = Tree.atom), tw ε g := by
          refine Finset.sum_nbij' (fun x => Tree.node x.2.1 x.2.2) tdec ?_ ?_ ?_ ?_ ?_
          · rintro ⟨k, t, gs⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
            obtain ⟨hk, ht, hgs⟩ := hx
            obtain ⟨hlen, hmem, hsum⟩ := (mem_lists (tunits c) tusz hus k n gs).1 hgs
            have hk0 : k ≠ 0 := by rintro rfl; simp [ck] at ht
            rw [ck, if_neg hk0] at ht
            rw [Finset.mem_filter, mem_trees]
            refine ⟨⟨⟨?_, ?_, (tvalidL_iff c gs).2 fun g hg => (mem_tunits c g).1 (hmem g hg)⟩, ?_⟩, by simp⟩
            · rintro rfl; exact hk0 hlen.symm
            · rw [hlen]; exact ht
            · simp only [tsize]; rw [tsizeL_eq]; exact hsum
          · intro g hg
            rw [Finset.mem_filter, mem_trees] at hg
            obtain ⟨⟨hv, hs⟩, hna⟩ := hg
            cases g with
            | atom => exact absurd rfl hna
            | node t gs =>
              simp only [tvalid] at hv
              obtain ⟨hne, ht, hvl⟩ := hv
              have hl0 : gs.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
              simp only [tdec, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
              refine ⟨?_, by rw [ck, if_neg hl0]; exact ht,
                (mem_lists (tunits c) tusz hus _ n gs).2 ⟨rfl, fun g hg => (mem_tunits c g).2
                  ((tvalidL_iff c gs).1 hvl g hg), ?_⟩⟩
              · have := length_le_tsizeL gs; simp only [tsize] at hs; omega
              · simp only [tsize] at hs; rw [← tsizeL_eq]; exact hs
          · rintro ⟨k, t, gs⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
            obtain ⟨hlen, -, -⟩ := (mem_lists (tunits c) tusz hus k n gs).1 hx.2.2
            subst hlen; rfl
          · intro g hg
            rw [Finset.mem_filter] at hg
            cases g with
            | atom => exact absurd rfl hg.2
            | node t gs => rfl
          · rintro ⟨k, t, gs⟩ _
            simp only [tw, tnodes, pow_add, pow_one, tw_prod]

/-- Read an object as a leaf decoration (`none`) or an outer node. -/
def isLeafO : Obj → Bool
  | .leaf _ => true
  | .node _ _ => false

def leafOf : Obj → Tree
  | .leaf g => g
  | .node _ _ => .atom

def odec : Obj → Σ _ : ℕ, ℕ × List (Tree × Obj)
  | .leaf _ => ⟨0, 0, []⟩
  | .node t us => ⟨us.length, t, us⟩

/-- **Splitting an `F(G)`-object at its root.** -/
theorem objs_sum (εi εo : ℤ) (n : ℕ) :
    ∑ A ∈ objs c n, ow εi εo A = ∑ g ∈ trees c n, tw εi g +
      εo * ∑ k ∈ range (n + 1), (ck c k : ℤ) * ∑ us ∈ lists (ounits c) k n, (us.map (uw εi εo)).prod := by
  rw [← Finset.sum_filter_add_sum_filter_not (objs c n) (fun A => isLeafO A = true)]
  have hus := ounits_sz c
  congr 1
  · symm
    refine Finset.sum_nbij' Obj.leaf leafOf ?_ ?_ ?_ ?_ ?_
    · intro g hg; rw [mem_trees] at hg
      rw [Finset.mem_filter, mem_objs]; exact ⟨⟨hg.1, hg.2⟩, rfl⟩
    · intro A hA; rw [Finset.mem_filter, mem_objs] at hA
      obtain ⟨⟨hv, hs⟩, hl⟩ := hA
      cases A with
      | leaf g => rw [mem_trees]; exact ⟨hv, hs⟩
      | node t us => simp [isLeafO] at hl
    · intro g _; rfl
    · intro A hA; rw [Finset.mem_filter] at hA
      cases A with
      | leaf g => rfl
      | node t us => simp [isLeafO] at hA
    · intro g _; simp [tw, ow, oinner, oouter]
  · symm
    calc εo * ∑ k ∈ range (n + 1), (ck c k : ℤ) * ∑ us ∈ lists (ounits c) k n, (us.map (uw εi εo)).prod
        = ∑ x ∈ (range (n + 1)).sigma (fun k => range (ck c k) ×ˢ lists (ounits c) k n),
            εo * (x.2.2.map (uw εi εo)).prod := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = ∑ A ∈ (objs c n).filter (fun A => ¬ isLeafO A = true), ow εi εo A := by
          refine Finset.sum_nbij' (fun x => Obj.node x.2.1 x.2.2) odec ?_ ?_ ?_ ?_ ?_
          · rintro ⟨k, t, us⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
            obtain ⟨hk, ht, hl⟩ := hx
            obtain ⟨hlen, hmem, hsum⟩ := (mem_lists (ounits c) ousz hus k n us).1 hl
            have hk0 : k ≠ 0 := by rintro rfl; simp [ck] at ht
            rw [ck, if_neg hk0] at ht
            rw [Finset.mem_filter, mem_objs]
            refine ⟨⟨⟨?_, ?_, (ovalidL_iff c us).2 fun u hu => (mem_ounits c u).1 (hmem u hu)⟩, ?_⟩,
              by simp [isLeafO]⟩
            · rintro rfl; exact hk0 hlen.symm
            · rw [hlen]; exact ht
            · simp only [osize]; rw [osizeL_eq]; exact hsum
          · intro A hA
            rw [Finset.mem_filter, mem_objs] at hA
            obtain ⟨⟨hv, hs⟩, hnl⟩ := hA
            cases A with
            | leaf g => simp [isLeafO] at hnl
            | node t us =>
              simp only [ovalid] at hv
              obtain ⟨hne, ht, hvl⟩ := hv
              have hl0 : us.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
              simp only [odec, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
              refine ⟨?_, by rw [ck, if_neg hl0]; exact ht,
                (mem_lists (ounits c) ousz hus _ n us).2 ⟨rfl, fun u hu => (mem_ounits c u).2
                  ((ovalidL_iff c us).1 hvl u hu), ?_⟩⟩
              · have := length_le_osizeL c hvl; simp only [osize] at hs; omega
              · simp only [osize] at hs; rw [← osizeL_eq]; exact hs
          · rintro ⟨k, t, us⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
            obtain ⟨hlen, -, -⟩ := (mem_lists (ounits c) ousz hus k n us).1 hx.2.2
            subst hlen; rfl
          · intro A hA
            rw [Finset.mem_filter] at hA
            cases A with
            | leaf g => simp [isLeafO] at hA
            | node t us => rfl
          · rintro ⟨k, t, us⟩ _
            simp only [ow, oinner, oouter, pow_add, pow_one]
            rw [← uw_prod]; ring

/-! ## The functional equations -/

lemma coeff_TS (ε : ℤ) (n : ℕ) : coeff n (TS c ε) = ∑ g ∈ trees c n, tw ε g := by rw [TS, coeff_mk]

lemma coeff_OS (εi εo : ℤ) (n : ℕ) : coeff n (OS c εi εo) = ∑ A ∈ objs c n, ow εi εo A := by rw [OS, coeff_mk]

/-- `T = X + ε • φ(X T)`. With `ε = 1` this is `F = x + φ(xF)`; with `ε = -1`, `G = x - φ(xG)`. -/
theorem TS_eq (ε : ℤ) : TS c ε = X + ε • (phiS c).subst (X * TS c ε) := by
  ext n
  have hP : constantCoeff (X * TS c ε) = 0 := by simp
  rw [map_add, map_smul, smul_eq_mul, coeff_subst_range _ _ hP, coeff_TS, trees_sum, coeff_X]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phiS, coeff_mk, ← mk_tunits, ← sum_lists (tunits c) tusz (tunits_sz c) (tw ε) k n]

/-- `O = T + εo • φ(T O)`, with `T = TS c εi`. -/
theorem OS_eq (εi εo : ℤ) : OS c εi εo = TS c εi + εo • (phiS c).subst (TS c εi * OS c εi εo) := by
  ext n
  have hP : constantCoeff (TS c εi * OS c εi εo) = 0 := by simp [constantCoeff_TS]
  rw [map_add, map_smul, smul_eq_mul, coeff_subst_range _ _ hP, coeff_OS, objs_sum, coeff_TS]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phiS, coeff_mk, ← mk_ounits, ← sum_lists (ounits c) ousz (ounits_sz c) (uw εi εo) k n]

/-- `F` counts the valid `φ`-trees of each size. -/
lemma TS_one : TS c 1 = mk fun n => ((trees c n).card : ℤ) := by
  ext n; simp [TS, tw]

/-! ## The involution evaluates the signed counts -/

lemma OS_inner : OS c (-1) 1 = X := by
  ext n
  rw [coeff_OS, coeff_X]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [objs_zero]
    · simp [objs_one, ow, a, oinner, oouter, tnodes]
  · rw [if_neg (by omega)]
    simpa [ow] using (signed_objs c n h).1

lemma OS_outer : OS c 1 (-1) = X := by
  ext n
  rw [coeff_OS, coeff_X]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [objs_zero]
    · simp [objs_one, ow, a, oinner, oouter, tnodes]
  · rw [if_neg (by omega)]
    simpa [ow] using (signed_objs c n h).2

/-! ## Main theorem -/

/-- **`G = -F(-x)`**: counting `φ`-trees with every node negative gives `-F(-x)`. -/
theorem G_eq : TS c (-1) = -(rescale (-1) (TS c 1)) := by
  set F := TS c 1 with hFdef
  have hF : F = X + (phiS c).subst (X * F) := by rw [hFdef]; simpa using TS_eq c 1
  refine eq_of_contract (fun a => (-1 : ℤ) • (phiS c).subst (X * a)) (contract _ X (by simp) (-1)) X _ _
    (TS_eq c (-1)) ?_
  have hXF : HasSubst (X * F) := HasSubst.of_constantCoeff_zero' (by simp)
  have e1 : rescale (-1 : ℤ) F = -X + (phiS c).subst (X * -(rescale (-1) F)) := by
    conv_lhs => rw [hF]
    rw [map_add, rescale_neg_one_X, rescale_subst _ _ hXF, map_mul, rescale_neg_one_X]
    congr 2; ring
  conv_lhs => rw [e1]
  simp only [neg_add, neg_neg, neg_one_smul, sub_eq_add_neg]

/-- **Stanley's Problem 6.2(b), generalised (Theorem A).** For every `φ = ∑ c_k t^k` with `c_k ∈ ℕ`, the series
`F = ∑ (number of valid φ-trees of size n) xⁿ` satisfies `F(-F(-x)) = x` and `-F(-F(x)) = x`. -/
theorem pseudo_involution :
    (TS c 1).subst (-(rescale (-1) (TS c 1))) = X ∧ (-(rescale (-1) (TS c 1))).subst (TS c 1) = X := by
  rw [← G_eq]
  set F := TS c 1 with hFdef
  set G := TS c (-1) with hGdef
  have hF : F = X + (phiS c).subst (X * F) := by rw [hFdef]; simpa using TS_eq c 1
  have hG : G = X + (-1 : ℤ) • (phiS c).subst (X * G) := TS_eq c (-1)
  have hGs : HasSubst G := HasSubst.of_constantCoeff_zero' (constantCoeff_TS c _)
  have hFs : HasSubst F := HasSubst.of_constantCoeff_zero' (constantCoeff_TS c _)
  have hXF : HasSubst (X * F) := HasSubst.of_constantCoeff_zero' (by simp)
  have hXG : HasSubst (X * G) := HasSubst.of_constantCoeff_zero' (by simp)
  constructor
  · -- F(G) solves O = G + φ(G O), as does the signed count of F(G)-objects, which is X
    rw [← OS_inner c]
    refine eq_of_contract (fun a => (1 : ℤ) • (phiS c).subst (G * a))
      (contract _ G (constantCoeff_TS c _) 1) G _ _ ?_ (OS_eq c (-1) 1)
    calc F.subst G = (X + (phiS c).subst (X * F)).subst G := by rw [← hF]
      _ = G + (1 : ℤ) • (phiS c).subst (G * F.subst G) := by
          rw [subst_add hGs, subst_X hGs, subst_comp_subst_apply hXF hGs, subst_mul hGs, subst_X hGs, one_smul]
  · rw [← OS_outer c]
    refine eq_of_contract (fun a => (-1 : ℤ) • (phiS c).subst (F * a))
      (contract _ F (constantCoeff_TS c _) (-1)) F _ _ ?_ (by simpa [hFdef] using OS_eq c 1 (-1))
    have hG' : G = X - (phiS c).subst (X * G) := by
      conv_lhs => rw [hG]
      rw [neg_one_smul, sub_eq_add_neg]
    calc G.subst F = (X - (phiS c).subst (X * G)).subst F := by rw [← hG']
      _ = F + (-1 : ℤ) • (phiS c).subst (F * G.subst F) := by
          rw [subst_sub hFs, subst_X hFs, subst_comp_subst_apply hXG hFs, subst_mul hFs, subst_X hFs,
            neg_one_smul, sub_eq_add_neg]

end PseudoInvolution
