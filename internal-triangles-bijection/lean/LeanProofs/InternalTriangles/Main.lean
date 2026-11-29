import LeanProofs.InternalTriangles.Words

/-!
# Stanley, *Catalan Numbers*, Problem A5(b): the direct bijection

In binary-tree form (a triangulation of the `(n+2)`-gon is a binary tree with `n` nodes, the internal triangles
being the non-root nodes with two children), the note's map `Φ` sends a binary tree `T` with a marked node `v`
that is a right child with two children to a word with `n - 4` letters `U` and `n + 1` letters `D`:

* the spine from the root to the parent `p` of `v` gives a bridge, one excursion per spine node (`U dyck(S) D` for a
  step left, `D bar(dyck(S)) U` for a step right, `S` the subtree left behind): Lemma 7;
* the five remaining subtrees (`p.left`, and the four grandchildren of `p` through `v`) give five Dyck words,
  joined to the bridge by five letters `D`: Lemma 8.

`card_marked` is the count `C(2n-3, n-4)` that this bijection proves; `card_internal` doubles it by mirror symmetry
(Stanley's `t(n) = 2 C(2n-3, n-4)` in tree form).

Route difference from the note: Lemma 8 is used in its first-passage form, so the Lean word is
`dyck(T1) D dyck(L1) D dyck(L2) D dyck(R1) D dyck(R2) D B` rather than the note's `B D E_1 ⋯ D E_5`; the two maps
differ by the mirror image of the factorisation and prove the same statement. The passage from polygon
triangulations to binary trees (the note's Corollary 6 and Lemma 9 in polygon language) is the classical
correspondence and is not formalised here.
-/

set_option linter.unusedSectionVars false

namespace InternalTriangles

open DyckStep BinaryTree

/-! ## Marked trees -/

/-- A node with two nonempty children. -/
def isFork : BinaryTree Unit → Bool
  | node _ (node _ _ _) (node _ _ _) => true
  | _ => false

/-- Paths from the root (`true` = left) to the nodes that are right children and have two children. -/
def goodPaths : BinaryTree Unit → List (List Bool)
  | nil => []
  | node _ l r => ((if isFork r then [[false]] else []) ++ (goodPaths l).map (true :: ·)) ++
      (goodPaths r).map (false :: ·)

lemma ne_nil_of_mem_goodPaths : ∀ (T : BinaryTree Unit) (p : List Bool), p ∈ goodPaths T → p ≠ []
  | nil, p, h => by simp [goodPaths] at h
  | node _ l r, p, h => by
      simp only [goodPaths, List.mem_append, List.mem_map] at h
      rcases h with (h | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
      · split_ifs at h <;> simp_all
      · simp
      · simp

/-- Rebuild a tree from its spine (direction, subtree left behind) and the subtree at the end. -/
def rebuild : List (Bool × BinaryTree Unit) → BinaryTree Unit → BinaryTree Unit
  | [], s => s
  | (true, S) :: l, s => node () (rebuild l s) S
  | (false, S) :: l, s => node () S (rebuild l s)

/-- The parent `p` of the marked node `v = p.right`, from its five remaining subtrees. -/
def core : List (BinaryTree Unit) → BinaryTree Unit
  | [a, b, c, d, e] => node () a (node () (node () b c) (node () d e))
  | _ => nil

def forkParts (l r : BinaryTree Unit) : List (BinaryTree Unit) :=
  match r with
  | node _ (node _ L1 L2) (node _ R1 R2) => [l, L1, L2, R1, R2]
  | _ => []

/-- Walk the path to the marked node: the spine data and the five subtrees. -/
def decomp : BinaryTree Unit → List Bool → List (Bool × BinaryTree Unit) × List (BinaryTree Unit)
  | node _ l r, [false] => ([], forkParts l r)
  | node _ l r, true :: p => ((true, r) :: (decomp l p).1, (decomp l p).2)
  | node _ l r, false :: b :: p => ((false, l) :: (decomp r (b :: p)).1, (decomp r (b :: p)).2)
  | _, _ => ([], [])

lemma unit_node (a : Unit) (l r : BinaryTree Unit) : node a l r = node () l r := rfl

lemma decomp_spec : ∀ (T : BinaryTree Unit) (p : List Bool), p ∈ goodPaths T →
    rebuild (decomp T p).1 (core (decomp T p).2) = T ∧ (decomp T p).1.map Prod.fst ++ [false] = p ∧
      (decomp T p).2.length = 5
  | nil, p, h => by simp [goodPaths] at h
  | node a l r, p, h => by
      simp only [goodPaths, List.mem_append, List.mem_map] at h
      rcases h with (h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · split_ifs at h with hr
        · simp only [List.mem_singleton] at h; subst h
          match r, hr with
          | node _ (node _ L1 L2) (node _ R1 R2), _ => simp [decomp, forkParts, rebuild, core]
        · simp at h
      · obtain ⟨e1, e2, e3⟩ := decomp_spec l q hq
        simp [decomp, rebuild, e1, e2, e3]
      · obtain ⟨b, q', rfl⟩ : ∃ b q', q = b :: q' := by
          rcases q with _ | ⟨b, q'⟩
          · exact absurd rfl (ne_nil_of_mem_goodPaths r [] hq)
          · exact ⟨b, q', rfl⟩
        obtain ⟨e1, e2, e3⟩ := decomp_spec r _ hq
        simp [decomp, rebuild, e1, e2, e3]

lemma decomp_rebuild (ts : List (BinaryTree Unit)) (hts : ts.length = 5) :
    ∀ l : List (Bool × BinaryTree Unit),
      decomp (rebuild l (core ts)) (l.map Prod.fst ++ [false]) = (l, ts) ∧
        l.map Prod.fst ++ [false] ∈ goodPaths (rebuild l (core ts))
  | [] => by
      match ts, hts with
      | [a, b, c, d, e], _ => simp [rebuild, core, decomp, forkParts, goodPaths, isFork]
  | (dir, S) :: l => by
      obtain ⟨e1, e2⟩ := decomp_rebuild ts hts l
      obtain ⟨b, q, hq⟩ : ∃ b q, l.map Prod.fst ++ [false] = b :: q := by
        rcases h : l.map Prod.fst ++ [false] with _ | ⟨b, q⟩
        · simp at h
        · exact ⟨b, q, rfl⟩
      cases dir with
      | true =>
          refine ⟨?_, ?_⟩
          · simp only [rebuild, List.map_cons, List.cons_append, decomp, e1]
          · simp only [rebuild, List.map_cons, List.cons_append, goodPaths, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨_, e2, rfl⟩)
      | false =>
          refine ⟨?_, ?_⟩
          · simp only [rebuild, List.map_cons, List.cons_append]
            rw [hq] at e1 ⊢; simp only [decomp, e1]
          · simp only [rebuild, List.map_cons, List.cons_append, goodPaths, List.mem_append, List.mem_map]
            exact Or.inr ⟨_, e2, rfl⟩

lemma numNodes_rebuild (s : BinaryTree Unit) : ∀ l : List (Bool × BinaryTree Unit),
    (rebuild l s).numNodes = (l.map fun x => x.2.numNodes + 1).sum + s.numNodes
  | [] => by simp [rebuild]
  | (dir, S) :: l => by
      cases dir <;> simp [rebuild, numNodes, numNodes_rebuild s l] <;> omega

lemma numNodes_core (ts : List (BinaryTree Unit)) (hts : ts.length = 5) :
    (core ts).numNodes = (ts.map numNodes).sum + 4 := by
  match ts, hts with
  | [a, b, c, d, e], _ => simp [core, numNodes]; omega

/-! ## The map and its inverse -/

/-- `Φ`: the spine becomes a bridge, the five subtrees five Dyck words. -/
def Φ (x : BinaryTree Unit × List Bool) : Word := enc (decomp x.1 x.2).2 (bridge (decomp x.1 x.2).1)

/-- `Ψ`: factor the word by Lemma 8, the bridge by Lemma 7, and rebuild the tree. -/
def Ψ (w : Word) : BinaryTree Unit × List Bool :=
  (rebuild (parseBridge (dec 5 w).2) (core (dec 5 w).1), (parseBridge (dec 5 w).2).map Prod.fst ++ [false])

/-! ## Counting -/

/-- The marked trees with `n` nodes. -/
def marked (n : ℕ) : Finset (BinaryTree Unit × List Bool) :=
  (treesOfNumNodesEq n).biUnion fun T => (goodPaths T).toFinset.image fun p => (T, p)

lemma mem_marked (n : ℕ) (x : BinaryTree Unit × List Bool) :
    x ∈ marked n ↔ x.1.numNodes = n ∧ x.2 ∈ goodPaths x.1 := by
  obtain ⟨T, p⟩ := x
  simp only [marked, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, mem_treesOfNumNodesEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨T', h1, p', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨T, h1, p, h2, rfl, rfl⟩

/-- The words with `a` letters `U` and `b` letters `D`. -/
def wordsF : ℕ → ℕ → Finset Word
  | 0, 0 => {[]}
  | a + 1, 0 => (wordsF a 0).image (U :: ·)
  | 0, b + 1 => (wordsF 0 b).image (D :: ·)
  | a + 1, b + 1 => (wordsF a (b + 1)).image (U :: ·) ∪ (wordsF (a + 1) b).image (D :: ·)

lemma mem_wordsF : ∀ (w : Word) (a b : ℕ), w ∈ wordsF a b ↔ w.count U = a ∧ w.count D = b
  | [], a, b => by
      rcases a with _ | a <;> rcases b with _ | b <;> simp [wordsF]
  | s :: w, a, b => by
      have ih := mem_wordsF w
      rcases a with _ | a <;> rcases b with _ | b <;> cases s <;> simp [wordsF, ih, List.count_cons] <;> omega

lemma card_wordsF : ∀ a b : ℕ, (wordsF a b).card = (a + b).choose a
  | 0, 0 => by simp [wordsF]
  | a + 1, 0 => by
      rw [wordsF, Finset.card_image_of_injective _ (List.cons_injective), card_wordsF a 0]; simp
  | 0, b + 1 => by
      rw [wordsF, Finset.card_image_of_injective _ (List.cons_injective), card_wordsF 0 b]; simp
  | a + 1, b + 1 => by
      rw [wordsF, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (List.cons_injective),
        Finset.card_image_of_injective _ (List.cons_injective), card_wordsF a (b + 1), card_wordsF (a + 1) b]
      · rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ,
          show a + 1 + b = a + (b + 1) by omega, add_comm]
      · rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h⟩ := h2
        exact absurd h (by simp)

lemma Φ_mem (n : ℕ) (hn : 4 ≤ n) (x) (hx : x ∈ marked n) : Φ x ∈ wordsF (n - 4) (n + 1) := by
  rw [mem_marked] at hx
  obtain ⟨e1, -, e3⟩ := decomp_spec x.1 x.2 hx.2
  have hN := hx.1
  rw [← e1, numNodes_rebuild, numNodes_core _ e3] at hN
  obtain ⟨cU, cD⟩ := count_enc (decomp x.1 x.2).2 (bridge (decomp x.1 x.2).1)
  obtain ⟨bU, bD⟩ := count_bridge (decomp x.1 x.2).1
  rw [mem_wordsF, Φ, cU, cD, bU, bD, e3]
  omega

lemma Ψ_mem (n : ℕ) (hn : 4 ≤ n) (w) (hw : w ∈ wordsF (n - 4) (n + 1)) : Ψ w ∈ marked n := by
  rw [mem_wordsF] at hw
  obtain ⟨e, hl, hb⟩ := enc_dec 5 w (by omega)
  obtain ⟨-, h2⟩ := decomp_rebuild _ hl (parseBridge (dec 5 w).2)
  rw [mem_marked]
  refine ⟨?_, h2⟩
  simp only [Ψ]
  rw [numNodes_rebuild, numNodes_core _ hl]
  have hB := bridge_parseBridge _ hb
  obtain ⟨bU, -⟩ := count_bridge (parseBridge (dec 5 w).2)
  rw [hB] at bU
  obtain ⟨cU, -⟩ := count_enc (dec 5 w).1 (dec 5 w).2
  rw [e] at cU
  omega

lemma Ψ_Φ (n : ℕ) (x) (hx : x ∈ marked n) : Ψ (Φ x) = x := by
  rw [mem_marked] at hx
  obtain ⟨e1, e2, e3⟩ := decomp_spec x.1 x.2 hx.2
  have : dec 5 (Φ x) = ((decomp x.1 x.2).2, bridge (decomp x.1 x.2).1) := by
    rw [Φ, ← e3]; exact dec_enc _ _
  simp only [Ψ, this, parseBridge_bridge, e1, e2]

lemma Φ_Ψ (n : ℕ) (hn : 4 ≤ n) (w) (hw : w ∈ wordsF (n - 4) (n + 1)) : Φ (Ψ w) = w := by
  rw [mem_wordsF] at hw
  obtain ⟨e, hl, hb⟩ := enc_dec 5 w (by omega)
  obtain ⟨h1, -⟩ := decomp_rebuild _ hl (parseBridge (dec 5 w).2)
  simp only [Φ, Ψ, h1, bridge_parseBridge _ hb, e]

/-- **The bijection count.** Trees with `n` nodes and a marked right child that has two children number
`C(2n-3, n-4)`. -/
theorem card_marked (n : ℕ) (hn : 4 ≤ n) : (marked n).card = (2 * n - 3).choose (n - 4) := by
  rw [Finset.card_nbij' Φ Ψ (Φ_mem n hn) (Ψ_mem n hn) (Ψ_Φ n) (Φ_Ψ n hn), card_wordsF]
  congr 1; omega

end InternalTriangles
