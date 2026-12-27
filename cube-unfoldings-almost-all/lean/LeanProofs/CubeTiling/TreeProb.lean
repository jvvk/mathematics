import LeanProofs.CubeTiling.Rooted

/-!
# Counting rooted trees that contain given edges (Section 3.1)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V]

/-- The edges of a partial parent map. -/
def edges (p : V → Option V) : Finset V := univ.filter fun v => p v ≠ none

theorem edges_add_roots (p : V → Option V) : #(edges p) + #(roots p) = Fintype.card V := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => p v ≠ none)]
  unfold edges roots
  congr 2
  ext v; simp

theorem mem_rooted {q : V → Option V} : q ∈ rootedTrees V ↔ ∃ o, RT q o := by
  unfold rootedTrees
  rw [mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 h2
    have h3 : ∀ v, q v = none ↔ v = o := fun v => by rw [← mem_roots, ho, Finset.mem_singleton]
    exact ⟨o, h1, (h3 o).2 rfl, fun v => (h3 v).1⟩
  · rintro ⟨o, H⟩
    refine ⟨mem_univ _, H.acyc, Finset.card_eq_one.2 ⟨o, ?_⟩⟩
    ext v; rw [mem_roots, Finset.mem_singleton]
    exact ⟨H.uniq v, fun h => h ▸ H.root⟩

theorem card_ext {p0 : V → Option V} (h : Acyc p0) (hk : #(edges p0) < Fintype.card V) :
    #((rootedTrees V).filter (Ext p0)) = Fintype.card V ^ (Fintype.card V - 1 - #(edges p0)) := by
  have h1 := edges_add_roots p0
  exact card_extensions _ p0 h (by omega)

theorem card_rooted [Nonempty V] : #(rootedTrees V) = Fintype.card V ^ (Fintype.card V - 1) := by
  have h0 : Acyc (fun _ : V => (none : Option V)) := ⟨fun a => ⟨_, fun b hb => by cases hb⟩⟩
  have h1 : edges (fun _ : V => (none : Option V)) = ∅ := by simp [edges]
  have := card_ext h0 (by rw [h1]; simpa using Fintype.card_pos)
  rw [h1, Finset.card_empty, Nat.sub_zero] at this
  rw [← this, Finset.filter_true_of_mem fun q _ v u h => by cases h]

/-- The number of trees with given edges is at most `N ^ (N - 1) / N ^ k`. -/
theorem card_ext_le [Nonempty V] (p0 : V → Option V) :
    (#((rootedTrees V).filter (Ext p0)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * ((Fintype.card V : ℝ)⁻¹) ^ #(edges p0) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  by_cases h : ((rootedTrees V).filter (Ext p0)).Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨o, H⟩ := mem_rooted.1 h1
    have ha : Acyc p0 := H.acyc.anti h2
    have h3 : o ∈ roots p0 := roots_anti h2 (by rw [mem_roots]; exact H.root)
    have h4 := edges_add_roots p0
    have h5 : 0 < #(roots p0) := Finset.card_pos.2 ⟨o, h3⟩
    rw [card_ext ha (by omega)]
    push_cast
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact le_of_eq (by congr 1; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- **First moments.** -/
theorem first_moment [Nonempty V] {J X : Type} (js : Finset J) (p0 : J → V → Option V)
    (obj : (V → Option V) → Finset X) (f : (V → Option V) → X → J)
    (hf : ∀ q ∈ rootedTrees V, ∀ x ∈ obj q, f q x ∈ js ∧ Ext (p0 (f q x)) q)
    (hinj : ∀ q ∈ rootedTrees V, Set.InjOn (f q) (obj q)) :
    ∑ q ∈ rootedTrees V, (#(obj q) : ℝ) ≤ (Fintype.card V : ℝ) ^ (Fintype.card V - 1) *
      ∑ j ∈ js, ((Fintype.card V : ℝ)⁻¹) ^ #(edges (p0 j)) := by
  calc _ ≤ ∑ q ∈ rootedTrees V, (#(js.filter fun j => Ext (p0 j) q) : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact_mod_cast Finset.card_le_card_of_injOn (f q)
          (fun x hx => Finset.mem_coe.2 (mem_filter.2 (hf q hq x hx))) (hinj q hq)
    _ = ∑ j ∈ js, (#((rootedTrees V).filter (Ext (p0 j))) : ℝ) := by
        simp only [Finset.card_filter]
        push_cast
        rw [Finset.sum_comm]
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => card_ext_le _

/-! ### Children -/

/-- `∑ ch(a) ^ 2` has mean at most `2 N`. -/
theorem children_moment [Nonempty V] :
    ∑ q ∈ rootedTrees V, (#(univ.filter fun z : V × V => ∃ a, q z.1 = some a ∧ q z.2 = some a) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * (2 * Fintype.card V) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let js : Finset (V × V × V) := univ
  let p0 : V × V × V → V → Option V := fun j v => if v = j.1 ∨ v = j.2.1 then some j.2.2 else none
  have he : ∀ j, edges (p0 j) = {j.1, j.2.1} := fun j => by
    ext v
    simp only [edges, p0, mem_filter, mem_univ, true_and, mem_insert, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  refine (first_moment js p0 _ (fun q z => (z.1, z.2, (q z.1).getD z.1)) ?_ ?_).trans ?_
  · intro q _ z hz
    obtain ⟨a, h1, h2⟩ := (mem_filter.1 hz).2
    refine ⟨mem_univ _, fun v u h => ?_⟩
    simp only [p0, h1, Option.getD_some] at h
    split_ifs at h with h3
    rcases h3 with rfl | rfl
    · rw [h1]; exact h
    · rw [h2]; exact h
  · intro q _ z _ z' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · gcongr
    simp only [he]
    rw [show (js : Finset (V × V × V)) = univ from rfl, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ x y : V, ((Fintype.card V : ℝ)⁻¹) ^ #({x, y} : Finset V) ≤
        ((Fintype.card V : ℝ)⁻¹) ^ 2 + if x = y then (Fintype.card V : ℝ)⁻¹ else 0 := by
      intro x y
      by_cases h : x = y
      · subst h; rw [if_pos rfl]; simp
      · rw [if_neg h, Finset.card_pair h, add_zero]
    calc _ ≤ ∑ x : V, ∑ y : V, ∑ _z : V, (((Fintype.card V : ℝ)⁻¹) ^ 2 +
          if x = y then (Fintype.card V : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun _ _ => h1 x y
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_ite_eq, mem_univ, if_true]
          field_simp; ring

/-! ### Height -/

/-- The parent map of a sequence. -/
def pathMap {h : ℕ} (v : Fin (h + 1) → V) (x : V) : Option V :=
  if hx : ∃ i : Fin h, v i.succ = x then some (v hx.choose.castSucc) else none

theorem pathMap_edges {h : ℕ} {v : Fin (h + 1) → V} (hv : Function.Injective v) :
    #(edges (pathMap v)) = h := by
  have : edges (pathMap v) = univ.image fun i : Fin h => v i.succ := by
    ext x
    unfold edges
    rw [mem_filter, mem_image]
    unfold pathMap
    by_cases hx : ∃ i : Fin h, v i.succ = x
    · rw [dif_pos hx]
      obtain ⟨i, hi⟩ := hx
      exact ⟨fun _ => ⟨i, mem_univ _, hi⟩, fun _ => ⟨mem_univ _, by simp⟩⟩
    · rw [dif_neg hx]
      exact ⟨fun h => absurd rfl h.2, fun ⟨i, _, hi⟩ => absurd ⟨i, hi⟩ hx⟩
  rw [this, Finset.card_image_of_injective _ fun i j h => Fin.succ_injective _ (hv h), Finset.card_univ,
    Fintype.card_fin]

theorem exists_chain {q : V → Option V} {o : V} (H : RT q o) (h : ℕ) : ∀ w : V,
    h < #(univ.filter fun z => Le q z w) → ∃ v : Fin (h + 1) → V, v (Fin.last h) = w ∧
      Function.Injective v ∧ (∀ i : Fin h, q (v i.succ) = some (v i.castSucc)) ∧ ∀ i, Le q (v i) w := by
  induction h with
  | zero => exact fun w _ => ⟨fun _ => w, rfl, fun i j _ => Subsingleton.elim (α := Fin 1) i j,
      fun i => i.elim0, fun _ => Le.refl _⟩
  | succ h ih =>
    intro w hw
    have hwo : w ≠ o := by
      rintro rfl
      have : (univ.filter fun z => Le q z w) = {w} := by
        ext z; simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
        exact ⟨le_of_none H.root, fun h => h ▸ Le.refl _⟩
      rw [this] at hw; simp at hw
    obtain ⟨u, hu⟩ := H.exists_parent hwo
    have h1 : (univ.filter fun z => Le q z w) = insert w (univ.filter fun z => Le q z u) := by
      ext z; simp [le_iff hu]
    rw [h1, Finset.card_insert_of_notMem (by simpa using H.not_le_parent hu)] at hw
    obtain ⟨v, v1, v2, v3, v4⟩ := ih u (by omega)
    have hne : ∀ i, v i ≠ w := fun i e => H.not_le_parent hu (e ▸ v4 i)
    refine ⟨Fin.snoc v w, by simp, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => simp at hij; exact absurd hij.symm (hne j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp at hij; exact absurd hij (hne i)
        | cast j => simp at hij; rw [v2 hij]
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, v1, hu]
      | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, v3]
    · intro i
      induction i using Fin.lastCases with
      | last => simp [Le.refl]
      | cast i => rw [Fin.snoc_castSucc]; exact (v4 i).trans (Le.parent hu)

/-- The mean number of vertices of depth more than `h`. -/
theorem height_moment [Nonempty V] (h : ℕ) :
    ∑ q ∈ rootedTrees V, (#(univ.filter fun w => h < #(univ.filter fun z => Le q z w)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) *
        ((Fintype.card V).descFactorial (h + 1) * ((Fintype.card V : ℝ)⁻¹) ^ h) := by
  let js : Finset (Fin (h + 1) → V) := univ.filter Function.Injective
  have hex : ∀ q : V → Option V, ∀ w, ∃ v : Fin (h + 1) → V, q ∈ rootedTrees V →
      h < #(univ.filter fun z => Le q z w) → v (Fin.last h) = w ∧ Function.Injective v ∧
        ∀ i : Fin h, q (v i.succ) = some (v i.castSucc) := by
    intro q w
    by_cases hq : q ∈ rootedTrees V ∧ h < #(univ.filter fun z => Le q z w)
    · obtain ⟨o, H⟩ := mem_rooted.1 hq.1
      obtain ⟨v, a, b, c, -⟩ := exists_chain H h w hq.2
      exact ⟨v, fun _ _ => ⟨a, b, c⟩⟩
    · exact ⟨fun _ => w, fun a b => absurd ⟨a, b⟩ hq⟩
  choose f hf using hex
  refine (first_moment js (fun v => pathMap v) _ f ?_ ?_).trans ?_
  · intro q hq w hw
    obtain ⟨-, h2, h3⟩ := hf q w hq (mem_filter.1 hw).2
    refine ⟨mem_filter.2 ⟨mem_univ _, h2⟩, fun x u hx => ?_⟩
    unfold pathMap at hx
    split_ifs at hx with g
    rw [← hx]
    conv_lhs => rw [← g.choose_spec]
    exact h3 _
  · intro q hq w hw w' hw' e
    rw [← (hf q w hq (mem_filter.1 hw).2).1, ← (hf q w' hq (mem_filter.1 hw').2).1]
    exact congrFun e _
  · rw [Finset.sum_congr rfl fun v hv => by rw [pathMap_edges (mem_filter.1 hv).2], Finset.sum_const,
      nsmul_eq_mul]
    gcongr
    have : #js = Fintype.card (Fin (h + 1) ↪ V) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
    rw [this, Fintype.card_embedding_eq, Fintype.card_fin]

theorem desc_exp (N h : ℕ) (hN : 0 < N) :
    (N.descFactorial (h + 1) : ℝ) * ((N : ℝ)⁻¹) ^ h ≤ N * exp (-(h : ℝ) ^ 2 / (2 * N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.descFactorial_succ]
    push_cast
    have h1 : ((N - (h + 1) : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ exp (-((h : ℝ) + 1) / N) := by
      by_cases g : h + 1 ≤ N
      · refine le_trans ?_ (add_one_le_exp _)
        rw [Nat.cast_sub g]; push_cast; apply le_of_eq; field_simp; ring
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
        exact (exp_pos _).le
    calc _ = (((N - (h + 1) : ℕ) : ℝ) * (N : ℝ)⁻¹) * ((N.descFactorial (h + 1) : ℝ) * ((N : ℝ)⁻¹) ^ h) := by
          ring
      _ ≤ exp (-((h : ℝ) + 1) / N) * (N * exp (-(h : ℝ) ^ 2 / (2 * N))) := by gcongr
      _ = N * (exp (-((h : ℝ) + 1) / N) * exp (-(h : ℝ) ^ 2 / (2 * N))) := by ring
      _ ≤ _ := by
          rw [← exp_add]
          gcongr
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ (N : ℝ) ^ 2 := by positivity
          nlinarith

end CubeTiling
