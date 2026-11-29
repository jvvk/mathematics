import Mathlib

/-!
# Stanley, EC1 supplement, Chapter 6, Problem 2(b): the sign-reversing involution

For a series `φ(t) = ∑ c_k t^k` with `c_k` node types of arity `k`, a φ-tree is a bare atom or a node of some type
whose `k` ordered units are each (atom, φ-tree). `F = x + φ(xF)` counts φ-trees by atoms and `G = -F(-x)` counts the
same trees with every node negative.

An `F(G)`-object is an outer φ-tree with a `G`-tree substituted for each atom. `inv` is the note's map `I`:

1. the single atom `a` is fixed;
2. a leaf carrying an inner node `N_τ((•,g_1),…,(•,g_k))` becomes the outer node `O_τ((g_1,a),…,(g_k,a))`;
3. the inverse of rule 2, for an outer node all of whose recursive children are `a`;
4. otherwise act on the first recursive child that is not `a`.

Proved here: `inv` is an involution (`inv_inv`), preserves size (`size_inv`) and validity (`valid_inv`), and
reverses the sign of both the inner-node and the outer-node count off `a` (`inner_sign`, `outer_sign`), so its
only fixed point is `a` (`inv_eq_self_iff`). Hence for each `n ≥ 2` the signed count of valid size-`n` objects is `0`,
under either sign (`signed_count_eq_zero`), and for `n = 1` the only object is `a` (`eq_a_of_size_one`).

Finiteness of each size class is proved in `Finite.lean`, and the passage from these signed counts to `F(G(x)) = x`
and `G(F(x)) = x` in `Series.lean`. This is the involution of Section 4 of the note; Theorem 5 there is a case of
Parker's Inversion Theorem (1993), proved here directly.
-/

namespace PseudoInvolution

/-- Inner trees: a bare atom, or a node of type `t` whose units are `(•, g_i)`; the head atoms are implicit. -/
inductive Tree
  | atom : Tree
  | node : ℕ → List Tree → Tree

/-- `F(G)`-objects: `leaf g` is an outer atom replaced by `g`; `node t us` an outer node of type `t` with units
`(g_i, A_i)`, `g_i` the inner tree on the unit's head atom and `A_i` the recursive outer child. -/
inductive Obj
  | leaf : Tree → Obj
  | node : ℕ → List (Tree × Obj) → Obj

/-- The single atom. -/
def a : Obj := .leaf .atom

/-- Is this object the single atom `a`? -/
def isA : Obj → Bool
  | .leaf .atom => true
  | _ => false

lemma isA_iff (A : Obj) : isA A = true ↔ A = a := by
  rcases A with (_ | _) | _ <;> simp [isA, a]

mutual
/-- The involution `I`. -/
def inv : Obj → Obj
  | .leaf .atom => .leaf .atom
  | .leaf (.node t gs) => .node t (gs.map fun g => (g, a))
  | .node t us =>
      if us.all (fun u => isA u.2) then .leaf (.node t (us.map Prod.fst)) else .node t (invList us)
/-- Rule 4: act on the first unit whose recursive child is not `a`. -/
def invList : List (Tree × Obj) → List (Tree × Obj)
  | [] => []
  | (g, A) :: rest => if isA A then (g, A) :: invList rest else (g, inv A) :: rest
end

/-! ## Statistics: size, inner and outer node counts, validity -/

mutual
/-- Atoms of an inner tree. -/
def tsize : Tree → ℕ
  | .atom => 1
  | .node _ gs => tsizeL gs
def tsizeL : List Tree → ℕ
  | [] => 0
  | g :: gs => 1 + tsize g + tsizeL gs
end

mutual
/-- Nodes of an inner tree. -/
def tnodes : Tree → ℕ
  | .atom => 0
  | .node _ gs => 1 + tnodesL gs
def tnodesL : List Tree → ℕ
  | [] => 0
  | g :: gs => tnodes g + tnodesL gs
end

mutual
/-- Size of an object: the number of atoms of its inner trees. -/
def osize : Obj → ℕ
  | .leaf g => tsize g
  | .node _ us => osizeL us
def osizeL : List (Tree × Obj) → ℕ
  | [] => 0
  | (g, A) :: us => tsize g + osize A + osizeL us
end

mutual
/-- Number of inner nodes (negative in `F(G)`). -/
def oinner : Obj → ℕ
  | .leaf g => tnodes g
  | .node _ us => oinnerL us
def oinnerL : List (Tree × Obj) → ℕ
  | [] => 0
  | (g, A) :: us => tnodes g + oinner A + oinnerL us
end

mutual
/-- Number of outer nodes (negative in `G(F)`). -/
def oouter : Obj → ℕ
  | .leaf _ => 0
  | .node _ us => 1 + oouterL us
def oouterL : List (Tree × Obj) → ℕ
  | [] => 0
  | (_, A) :: us => oouter A + oouterL us
end

variable (c : ℕ → ℕ)

mutual
/-- Validity: every node has at least one unit and a type `t < c k`, `k` its arity. -/
def tvalid : Tree → Prop
  | .atom => True
  | .node t gs => gs ≠ [] ∧ t < c gs.length ∧ tvalidL gs
def tvalidL : List Tree → Prop
  | [] => True
  | g :: gs => tvalid g ∧ tvalidL gs
end

mutual
def ovalid : Obj → Prop
  | .leaf g => tvalid c g
  | .node t us => us ≠ [] ∧ t < c us.length ∧ ovalidL us
def ovalidL : List (Tree × Obj) → Prop
  | [] => True
  | (g, A) :: us => tvalid c g ∧ ovalid A ∧ ovalidL us
end

/-! ## Rules 2 and 3 on unit lists -/

/-- Pad decorations with recursive children `a` (rule 2's output). -/
def pad (gs : List Tree) : List (Tree × Obj) := gs.map fun g => (g, a)

lemma pad_fst (us : List (Tree × Obj)) (h : us.all (fun u => isA u.2) = true) : pad (us.map Prod.fst) = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      obtain ⟨g, A⟩ := u
      rw [List.all_cons, Bool.and_eq_true] at h
      have hA : A = a := (isA_iff A).1 h.1
      subst hA
      show (g, a) :: pad (us.map Prod.fst) = (g, a) :: us
      rw [ih h.2]

lemma all_pad (gs : List Tree) : (pad gs).all (fun u => isA u.2) = true := by
  simp [pad, isA, a]

lemma osizeL_pad : ∀ gs : List Tree, osizeL (pad gs) = tsizeL gs
  | [] => rfl
  | g :: gs => by
      simp only [pad, List.map_cons] at *
      rw [osizeL, tsizeL, ← pad, osizeL_pad gs]; simp [osize, a, tsize]; omega

lemma oinnerL_pad : ∀ gs : List Tree, oinnerL (pad gs) = tnodesL gs
  | [] => rfl
  | g :: gs => by
      simp only [pad, List.map_cons]
      rw [oinnerL, tnodesL, ← pad, oinnerL_pad gs]; simp [oinner, a, tnodes]

lemma oouterL_pad : ∀ gs : List Tree, oouterL (pad gs) = 0
  | [] => rfl
  | g :: gs => by
      simp only [pad, List.map_cons]
      rw [oouterL, ← pad, oouterL_pad gs]; simp [oouter, a]

lemma ovalidL_pad : ∀ gs : List Tree, ovalidL c (pad gs) ↔ tvalidL c gs
  | [] => by simp [pad, ovalidL, tvalidL]
  | g :: gs => by
      simp only [pad, List.map_cons]
      rw [ovalidL, tvalidL, ← pad, ovalidL_pad gs]; simp [ovalid, a, tvalid]

lemma inv_leaf_node (t : ℕ) (gs : List Tree) : inv (.leaf (.node t gs)) = .node t (pad gs) := by
  simp [inv, pad]

lemma inv_node_pad (t : ℕ) (us : List (Tree × Obj)) (h : us.all (fun u => isA u.2) = true) :
    inv (.node t us) = .leaf (.node t (us.map Prod.fst)) := by
  simp [inv, h]

lemma inv_node_ne (t : ℕ) (us : List (Tree × Obj)) (h : us.all (fun u => isA u.2) = false) :
    inv (.node t us) = .node t (invList us) := by
  simp [inv, h]

/-! ## The involution -/

lemma isA_inv (A : Obj) : isA (inv A) = isA A := by
  rcases A with (_ | ⟨t, gs⟩) | ⟨t, us⟩
  · rfl
  · simp [inv, isA]
  · cases h : us.all (fun u => isA u.2)
    · rw [inv_node_ne _ _ h]; rfl
    · rw [inv_node_pad _ _ h]; rfl

lemma all_invList : ∀ l : List (Tree × Obj),
    (invList l).all (fun u => isA u.2) = l.all (fun u => isA u.2)
  | [] => rfl
  | (g, A) :: rest => by
      by_cases h : isA A
      · simp [invList, h, all_invList rest]
      · simp [invList, h, isA_inv]

mutual
theorem inv_inv : ∀ A : Obj, inv (inv A) = A
  | .leaf .atom => rfl
  | .leaf (.node t gs) => by
      rw [inv_leaf_node, inv_node_pad _ _ (all_pad gs)]; simp [pad, Function.comp_def]
  | .node t us => by
      cases h : us.all (fun u => isA u.2)
      · rw [inv_node_ne _ _ h, inv_node_ne _ _ (by rw [all_invList]; exact h), invList_invList us]
      · rw [inv_node_pad _ _ h, inv_leaf_node, pad_fst _ h]
theorem invList_invList : ∀ l : List (Tree × Obj), invList (invList l) = l
  | [] => rfl
  | (g, A) :: rest => by
      by_cases h : isA A
      · simp only [invList, h, ite_true]; rw [invList_invList rest]
      · have h' : isA (inv A) = false := by rw [isA_inv]; simpa using h
        simp only [invList, h, h', ite_false, Bool.false_eq_true]; rw [inv_inv A]
end

/-! ## Size and validity are preserved -/

mutual
theorem size_inv : ∀ A : Obj, osize (inv A) = osize A
  | .leaf .atom => rfl
  | .leaf (.node t gs) => by rw [inv_leaf_node]; simp [osize, tsize, osizeL_pad]
  | .node t us => by
      cases h : us.all (fun u => isA u.2)
      · rw [inv_node_ne _ _ h]; simp only [osize]; exact sizeL_invList us
      · rw [inv_node_pad _ _ h]; conv_rhs => rw [← pad_fst _ h]
        simp [osize, tsize, osizeL_pad]
theorem sizeL_invList : ∀ l : List (Tree × Obj), osizeL (invList l) = osizeL l
  | [] => rfl
  | (g, A) :: rest => by
      by_cases h : isA A
      · simp only [invList, h, ite_true, osizeL]; rw [sizeL_invList rest]
      · simp only [invList, h, ite_false, Bool.false_eq_true, osizeL]; rw [size_inv A]
end

lemma length_invList : ∀ l : List (Tree × Obj), (invList l).length = l.length
  | [] => rfl
  | (g, A) :: rest => by
      by_cases h : isA A
      · simp [invList, h, length_invList rest]
      · simp [invList, h]

mutual
theorem valid_inv : ∀ A : Obj, ovalid c A → ovalid c (inv A)
  | .leaf .atom, h => h
  | .leaf (.node t gs), h => by
      rw [inv_leaf_node]; simp only [ovalid, tvalid] at h ⊢
      refine ⟨by simpa [pad] using h.1, by simpa [pad] using h.2.1, (ovalidL_pad c gs).2 h.2.2⟩
  | .node t us, h => by
      cases hh : us.all (fun u => isA u.2)
      · rw [inv_node_ne _ _ hh]; simp only [ovalid] at h ⊢
        refine ⟨?_, by rw [length_invList]; exact h.2.1, validL_invList us h.2.2⟩
        intro h0; apply h.1
        have := length_invList us; rw [h0] at this
        exact List.length_eq_zero_iff.1 this.symm
      · rw [inv_node_pad _ _ hh]; simp only [ovalid, tvalid] at h ⊢
        rw [← pad_fst _ hh] at h
        refine ⟨by simpa [pad] using h.1, by simpa [pad] using h.2.1, (ovalidL_pad c _).1 h.2.2⟩
theorem validL_invList : ∀ l : List (Tree × Obj), ovalidL c l → ovalidL c (invList l)
  | [] , h => h
  | (g, A) :: rest, h => by
      by_cases hA : isA A
      · simp only [invList, hA, ite_true, ovalidL] at h ⊢
        exact ⟨h.1, h.2.1, validL_invList rest h.2.2⟩
      · simp only [invList, hA, ite_false, Bool.false_eq_true, ovalidL] at h ⊢
        exact ⟨h.1, valid_inv A h.2.1, h.2.2⟩
end

/-! ## Sign reversal -/

mutual
theorem inner_sign : ∀ A : Obj, isA A = false → (-1 : ℤ) ^ oinner (inv A) = -(-1) ^ oinner A
  | .leaf .atom, h => by simp [isA] at h
  | .leaf (.node t gs), _ => by
      rw [inv_leaf_node]; simp [oinner, tnodes, oinnerL_pad, pow_add]
  | .node t us, _ => by
      cases hh : us.all (fun u => isA u.2)
      · rw [inv_node_ne _ _ hh]; simp only [oinner]; exact innerL_sign us hh
      · rw [inv_node_pad _ _ hh]; conv_rhs => rw [← pad_fst _ hh]
        simp [oinner, tnodes, oinnerL_pad, pow_add]
theorem innerL_sign : ∀ l : List (Tree × Obj), l.all (fun u => isA u.2) = false →
    (-1 : ℤ) ^ oinnerL (invList l) = -(-1) ^ oinnerL l
  | [], h => by simp at h
  | (g, A) :: rest, h => by
      by_cases hA : isA A
      · simp only [List.all_cons, hA, Bool.true_and] at h
        simp only [invList, hA, ite_true, oinnerL, pow_add]; rw [innerL_sign rest h]; ring
      · have hA' : isA A = false := by simpa using hA
        simp only [invList, hA, ite_false, Bool.false_eq_true, oinnerL, pow_add]
        rw [inner_sign A hA']; ring
end

mutual
theorem outer_sign : ∀ A : Obj, isA A = false → (-1 : ℤ) ^ oouter (inv A) = -(-1) ^ oouter A
  | .leaf .atom, h => by simp [isA] at h
  | .leaf (.node t gs), _ => by
      rw [inv_leaf_node]; simp [oouter, oouterL_pad]
  | .node t us, _ => by
      cases hh : us.all (fun u => isA u.2)
      · rw [inv_node_ne _ _ hh]; simp only [oouter, pow_add]; rw [outerL_sign us hh]; ring
      · rw [inv_node_pad _ _ hh]; conv_rhs => rw [← pad_fst _ hh]
        simp [oouter, oouterL_pad]
theorem outerL_sign : ∀ l : List (Tree × Obj), l.all (fun u => isA u.2) = false →
    (-1 : ℤ) ^ oouterL (invList l) = -(-1) ^ oouterL l
  | [], h => by simp at h
  | (g, A) :: rest, h => by
      by_cases hA : isA A
      · simp only [List.all_cons, hA, Bool.true_and] at h
        simp only [invList, hA, ite_true, oouterL, pow_add]; rw [outerL_sign rest h]; ring
      · have hA' : isA A = false := by simpa using hA
        simp only [invList, hA, ite_false, Bool.false_eq_true, oouterL, pow_add]
        rw [outer_sign A hA']; ring
end

/-- The only fixed point of `inv` is `a`. -/
theorem inv_eq_self_iff (A : Obj) : inv A = A ↔ A = a := by
  constructor
  · intro h
    by_contra hne
    have hA : isA A = false := by
      cases e : isA A
      · rfl
      · exact absurd ((isA_iff A).1 e) hne
    have := inner_sign A hA
    rw [h] at this
    have h1 : (-1 : ℤ) ^ oinner A ≠ 0 := pow_ne_zero _ (by norm_num)
    omega
  · rintro rfl; rfl

/-! ## Cancellation -/

lemma tsize_pos : ∀ g : Tree, tvalid c g → 1 ≤ tsize g
  | .atom, _ => le_refl _
  | .node _ [], h => by simp [tvalid] at h
  | .node _ (_ :: _), _ => by simp [tsize, tsizeL]; omega

theorem osize_pos : ∀ A : Obj, ovalid c A → 1 ≤ osize A
  | .leaf g, h => tsize_pos c g h
  | .node _ [], h => by simp [ovalid] at h
  | .node _ ((g, A) :: us), h => by
      simp only [ovalid, ovalidL] at h
      have := osize_pos A h.2.2.2.1
      simp only [osize, osizeL]; omega

/-- The single atom is the only valid object of size `1`. -/
theorem eq_a_of_size_one (A : Obj) (hv : ovalid c A) (h1 : osize A = 1) : A = a := by
  rcases A with (_ | ⟨t, gs⟩) | ⟨t, us⟩
  · rfl
  · rcases gs with _ | ⟨g, gs⟩
    · simp [ovalid, tvalid] at hv
    · simp only [ovalid, tvalid, tvalidL] at hv
      have := tsize_pos c g hv.2.2.1
      simp [osize, tsize, tsizeL] at h1; omega
  · rcases us with _ | ⟨⟨g, B⟩, us⟩
    · simp [ovalid] at hv
    · simp only [ovalid, ovalidL] at hv
      have := tsize_pos c g hv.2.2.1
      have := osize_pos c B hv.2.2.2.1
      simp only [osize, osizeL] at h1; omega

lemma isA_false_of_ne (A : Obj) (h : A ≠ a) : isA A = false := by
  cases e : isA A
  · rfl
  · exact absurd ((isA_iff A).1 e) h

/-- Any finite set of objects closed under `inv` and avoiding `a` has signed count `0` (sign = inner nodes). -/
theorem signed_sum_inner (s : Finset Obj) (hs : ∀ A ∈ s, inv A ∈ s) (ha : a ∉ s) :
    ∑ A ∈ s, (-1 : ℤ) ^ oinner A = 0 := by
  refine Finset.sum_involution (fun A _ => inv A) ?_ ?_ (fun A hA => hs A hA) (fun A _ => inv_inv A)
  · intro A hA
    rw [inner_sign A (isA_false_of_ne A (fun h => ha (h ▸ hA)))]; ring
  · intro A hA _ hfix
    exact ha (((inv_eq_self_iff A).1 hfix) ▸ hA)

/-- The same with sign = outer nodes (the composition `G(F)`). -/
theorem signed_sum_outer (s : Finset Obj) (hs : ∀ A ∈ s, inv A ∈ s) (ha : a ∉ s) :
    ∑ A ∈ s, (-1 : ℤ) ^ oouter A = 0 := by
  refine Finset.sum_involution (fun A _ => inv A) ?_ ?_ (fun A hA => hs A hA) (fun A _ => inv_inv A)
  · intro A hA
    rw [outer_sign A (isA_false_of_ne A (fun h => ha (h ▸ hA)))]; ring
  · intro A hA _ hfix
    exact ha (((inv_eq_self_iff A).1 hfix) ▸ hA)

/-- **Theorem A, combinatorial form.** For `n ≥ 2`, the valid `F(G)`-objects of size `n` have signed count `0`
under the `F(G)` sign and under the `G(F)` sign. With `eq_a_of_size_one` this says the signed generating functions
of `F(G)` and of `G(F)` are both `x`. -/
theorem signed_count_eq_zero (n : ℕ) (hn : 2 ≤ n) (s : Finset Obj)
    (hs : ∀ A, A ∈ s ↔ ovalid c A ∧ osize A = n) :
    ∑ A ∈ s, (-1 : ℤ) ^ oinner A = 0 ∧ ∑ A ∈ s, (-1 : ℤ) ^ oouter A = 0 := by
  have hcl : ∀ A ∈ s, inv A ∈ s := fun A hA => by
    rw [hs] at hA ⊢; exact ⟨valid_inv c A hA.1, by rw [size_inv]; exact hA.2⟩
  have ha : a ∉ s := fun h => by
    rw [hs] at h; simp [a, osize, tsize] at h; omega
  exact ⟨signed_sum_inner s hcl ha, signed_sum_outer s hcl ha⟩

end PseudoInvolution
