import LeanProofs.InternalTriangles.Main

/-!
# Stanley A5: `t(n) = 2 C(2n-3, n-4)`

In tree form an internal triangle is a non-root node with two children (`forkPaths` lists the paths to them). Such a
node is a right child (type R, counted by `card_marked`) or a left child (type L). Turning the polygon over is mirroring
the tree, which swaps the two types (`card_markedL`), so `t(n) = 2 C(2n-3, n-4)` (`card_internal`).
-/

set_option linter.unusedSectionVars false

namespace InternalTriangles

open BinaryTree

/-- Paths to all non-root nodes with two children: the internal triangles. -/
def forkPaths : BinaryTree Unit → List (List Bool)
  | nil => []
  | node _ l r => (((if isFork l then [[true]] else []) ++ (if isFork r then [[false]] else [])) ++
      (forkPaths l).map (true :: ·)) ++ (forkPaths r).map (false :: ·)

/-- Paths to the nodes that are left children and have two children (type L). -/
def goodPathsL : BinaryTree Unit → List (List Bool)
  | nil => []
  | node _ l r => ((if isFork l then [[true]] else []) ++ (goodPathsL l).map (true :: ·)) ++
      (goodPathsL r).map (false :: ·)

def mirror : BinaryTree Unit → BinaryTree Unit
  | nil => nil
  | node a l r => node a (mirror r) (mirror l)

lemma mirror_mirror : ∀ t, mirror (mirror t) = t
  | nil => rfl
  | node a l r => by simp [mirror, mirror_mirror l, mirror_mirror r]

lemma numNodes_mirror : ∀ t, (mirror t).numNodes = t.numNodes
  | nil => rfl
  | node a l r => by simp [mirror, numNodes, numNodes_mirror l, numNodes_mirror r]; omega

lemma isFork_mirror : ∀ t, isFork (mirror t) = isFork t
  | nil => rfl
  | node _ nil _ => by cases ‹BinaryTree Unit› <;> rfl
  | node _ (node _ _ _) nil => rfl
  | node _ (node _ _ _) (node _ _ _) => rfl

@[simp] lemma map_not_not (l : List Bool) : (l.map not).map not = l := by
  simp [List.map_map, Function.comp_def]

@[simp] lemma map_not_comp_not (l : List Bool) : l.map (not ∘ not) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp_all

lemma mem_forkPaths (T : BinaryTree Unit) (p : List Bool) :
    p ∈ forkPaths T ↔ p ∈ goodPaths T ∨ p ∈ goodPathsL T := by
  induction T generalizing p with
  | nil => simp [forkPaths, goodPaths, goodPathsL]
  | node a l r ihl ihr =>
      simp only [forkPaths, goodPaths, goodPathsL, List.mem_append, List.mem_map, ihl, ihr]
      constructor
      · rintro (((h | h) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases hq with hq | hq
          · exact Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨q, hq, rfl⟩))
        · rcases hq with hq | hq
          · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
          · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
      · rintro (((h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ((h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr ⟨q, Or.inl hq, rfl⟩)
        · exact Or.inr ⟨q, Or.inl hq, rfl⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr ⟨q, Or.inr hq, rfl⟩)
        · exact Or.inr ⟨q, Or.inr hq, rfl⟩

lemma getLast_goodPaths : ∀ (T : BinaryTree Unit) (p : List Bool), p ∈ goodPaths T → p.getLast? = some false
  | nil, p, h => by simp [goodPaths] at h
  | node _ l r, p, h => by
      simp only [goodPaths, List.mem_append, List.mem_map] at h
      rcases h with (h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · split_ifs at h <;> simp_all
      · have := getLast_goodPaths l q hq
        rcases q with _ | ⟨b, q⟩ <;> simp_all [List.getLast?_cons_cons]
      · have := getLast_goodPaths r q hq
        rcases q with _ | ⟨b, q⟩ <;> simp_all [List.getLast?_cons_cons]

lemma getLast_goodPathsL : ∀ (T : BinaryTree Unit) (p : List Bool), p ∈ goodPathsL T → p.getLast? = some true
  | nil, p, h => by simp [goodPathsL] at h
  | node _ l r, p, h => by
      simp only [goodPathsL, List.mem_append, List.mem_map] at h
      rcases h with (h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · split_ifs at h <;> simp_all
      · have := getLast_goodPathsL l q hq
        rcases q with _ | ⟨b, q⟩ <;> simp_all [List.getLast?_cons_cons]
      · have := getLast_goodPathsL r q hq
        rcases q with _ | ⟨b, q⟩ <;> simp_all [List.getLast?_cons_cons]

/-- Mirroring swaps left and right children. -/
lemma mem_goodPathsL_iff (T : BinaryTree Unit) (p : List Bool) :
    p ∈ goodPathsL T ↔ p.map not ∈ goodPaths (mirror T) := by
  induction T generalizing p with
  | nil => simp [goodPathsL, goodPaths, mirror]
  | node a l r ihl ihr =>
      simp only [goodPathsL, goodPaths, mirror, isFork_mirror, List.mem_append, List.mem_map]
      constructor
      · rintro ((h | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
        · split_ifs at h with hl
          · simp only [List.mem_singleton] at h; subst h; simp [hl]
          · simp at h
        · exact Or.inr ⟨q.map not, (ihl q).1 hq, by simp⟩
        · exact Or.inl (Or.inr ⟨q.map not, (ihr q).1 hq, by simp⟩)
      · rintro ((h | ⟨q, hq, hpq⟩) | ⟨q, hq, hpq⟩)
        · split_ifs at h with hl
          · simp only [List.mem_singleton] at h
            rcases p with _ | ⟨b, p⟩
            · simp at h
            · simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
              obtain ⟨hb, rfl⟩ := h
              cases b <;> simp_all
          · simp at h
        · rcases p with _ | ⟨b, p⟩
          · simp at hpq
          · simp only [List.map_cons, List.cons.injEq] at hpq
            obtain ⟨hb, rfl⟩ := hpq
            have hb' : b = false := by cases b <;> simp_all
            subst hb'
            refine Or.inr ⟨p, (ihr p).2 hq, rfl⟩
        · rcases p with _ | ⟨b, p⟩
          · simp at hpq
          · simp only [List.map_cons, List.cons.injEq] at hpq
            obtain ⟨hb, rfl⟩ := hpq
            have hb' : b = true := by cases b <;> simp_all
            subst hb'
            refine Or.inl (Or.inr ⟨p, (ihl p).2 hq, rfl⟩)

/-- The type-L marked trees with `n` nodes. -/
def markedL (n : ℕ) : Finset (BinaryTree Unit × List Bool) :=
  (treesOfNumNodesEq n).biUnion fun T => (goodPathsL T).toFinset.image fun p => (T, p)

/-- All pairs (tree with `n` nodes, internal node). -/
def internal (n : ℕ) : Finset (BinaryTree Unit × List Bool) :=
  (treesOfNumNodesEq n).biUnion fun T => (forkPaths T).toFinset.image fun p => (T, p)

lemma mem_markedL (n : ℕ) (x : BinaryTree Unit × List Bool) :
    x ∈ markedL n ↔ x.1.numNodes = n ∧ x.2 ∈ goodPathsL x.1 := by
  obtain ⟨T, p⟩ := x
  simp only [markedL, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, mem_treesOfNumNodesEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨T', h1, p', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨T, h1, p, h2, rfl, rfl⟩

lemma mem_internal (n : ℕ) (x : BinaryTree Unit × List Bool) :
    x ∈ internal n ↔ x.1.numNodes = n ∧ x.2 ∈ forkPaths x.1 := by
  obtain ⟨T, p⟩ := x
  simp only [internal, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, mem_treesOfNumNodesEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨T', h1, p', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨T, h1, p, h2, rfl, rfl⟩

/-- Turning the polygon over: type L and type R are equinumerous. -/
lemma card_markedL (n : ℕ) : (markedL n).card = (marked n).card := by
  refine Finset.card_nbij' (fun x => (mirror x.1, x.2.map not)) (fun x => (mirror x.1, x.2.map not))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_markedL] at hx
    rw [Finset.mem_coe, mem_marked]
    exact ⟨by rw [numNodes_mirror, hx.1], (mem_goodPathsL_iff _ _).1 hx.2⟩
  · intro x hx
    rw [Finset.mem_coe, mem_marked] at hx
    rw [Finset.mem_coe, mem_markedL, mem_goodPathsL_iff, mirror_mirror]
    refine ⟨by rw [numNodes_mirror, hx.1], ?_⟩
    simpa using hx.2
  · intro x _; simp [mirror_mirror]
  · intro x _; simp [mirror_mirror]

/-- **Stanley, *Catalan Numbers*, Problem A5.** Over all binary trees with `n ≥ 4` nodes (equivalently, all
triangulations of a convex `(n+2)`-gon), the non-root nodes with two children (the internal triangles) number
`2 C(2n-3, n-4)`. -/
theorem card_internal (n : ℕ) (hn : 4 ≤ n) : (internal n).card = 2 * (2 * n - 3).choose (n - 4) := by
  have hsplit : internal n = marked n ∪ markedL n := by
    ext x
    rw [Finset.mem_union, mem_internal, mem_marked, mem_markedL, mem_forkPaths]
    tauto
  have hdisj : Disjoint (marked n) (markedL n) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_marked] at h1; rw [mem_markedL] at h2
    have := (getLast_goodPaths _ _ h1.2).symm.trans (getLast_goodPathsL _ _ h2.2)
    simp at this
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_markedL, card_marked n hn]
  ring

end InternalTriangles
