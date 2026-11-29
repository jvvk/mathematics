import LeanProofs.PseudoInvolution.Involution

/-!
# Stanley, EC1 supplement, Chapter 6, Problem 2(b): each size class is finite

The note's proof of Theorem A begins: "for each `n` there are finitely many objects of size `n`". Here is that step,
by the same argument: every child of a node is strictly smaller than the node, and a node with `k` slots has size at
least `k`, so by strong induction on `n` the valid trees (and the valid `F(G)`-objects) of size `n` lie in a finite
union of images of finite sets.

`trees c n` and `objs c n` are the resulting `Finset`s, with `mem_trees` and `mem_objs`. `signed_objs` restates
`signed_count_eq_zero` for them.
-/

namespace PseudoInvolution

variable (c : ℕ → ℕ)

/-- Lists of length `k` with entries in a finite set form a finite set. -/
lemma finite_lists {α : Type*} {s : Set α} (hs : s.Finite) :
    ∀ k : ℕ, {l : List α | l.length = k ∧ ∀ x ∈ l, x ∈ s}.Finite
  | 0 => (Set.finite_singleton []).subset fun l hl => by
      simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff] at hl; simp [hl.1]
  | k + 1 => (Set.Finite.image2 (fun x l => x :: l) hs (finite_lists hs k)).subset fun l hl => by
      obtain ⟨hlen, hmem⟩ := hl
      cases l with
      | nil => simp at hlen
      | cons x l =>
        exact ⟨x, hmem x (by simp), l, ⟨by simpa using hlen, fun y hy => hmem y (by simp [hy])⟩, rfl⟩

/-! ## Size facts for children -/

lemma tsize_lt_of_mem {gs : List Tree} {g : Tree} (h : g ∈ gs) : tsize g < tsizeL gs := by
  induction gs with
  | nil => simp at h
  | cons g' gs ih =>
      rcases List.mem_cons.1 h with rfl | h
      · simp only [tsizeL]; omega
      · have := ih h; simp only [tsizeL]; omega

lemma length_le_tsizeL (gs : List Tree) : gs.length ≤ tsizeL gs := by
  induction gs with
  | nil => simp [tsizeL]
  | cons g gs ih => simp only [tsizeL, List.length_cons]; omega

lemma tvalidL_mem {gs : List Tree} {g : Tree} (hv : tvalidL c gs) (h : g ∈ gs) : tvalid c g := by
  induction gs with
  | nil => simp at h
  | cons g' gs ih =>
      simp only [tvalidL] at hv
      rcases List.mem_cons.1 h with rfl | h
      · exact hv.1
      · exact ih hv.2 h

lemma unit_le {us : List (Tree × Obj)} {u : Tree × Obj} (h : u ∈ us) : tsize u.1 + osize u.2 ≤ osizeL us := by
  induction us with
  | nil => simp at h
  | cons u' us ih =>
      obtain ⟨g', A'⟩ := u'
      rcases List.mem_cons.1 h with rfl | h
      · simp only [osizeL]; omega
      · have := ih h; simp only [osizeL]; omega

lemma ovalidL_mem {us : List (Tree × Obj)} {u : Tree × Obj} (hv : ovalidL c us) (h : u ∈ us) :
    tvalid c u.1 ∧ ovalid c u.2 := by
  induction us with
  | nil => simp at h
  | cons u' us ih =>
      obtain ⟨g', A'⟩ := u'
      simp only [ovalidL] at hv
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨hv.1, hv.2.1⟩
      · exact ih hv.2.2 h

lemma length_le_osizeL {us : List (Tree × Obj)} (hv : ovalidL c us) : us.length ≤ osizeL us := by
  induction us with
  | nil => simp [osizeL]
  | cons u us ih =>
      obtain ⟨g, A⟩ := u
      simp only [ovalidL] at hv
      have := tsize_pos c g hv.1
      have := ih hv.2.2
      simp only [osizeL, List.length_cons]; omega

/-! ## Finiteness -/

/-- Valid trees of size `n`. -/
def treeSet (n : ℕ) : Set Tree := {g | tvalid c g ∧ tsize g = n}

/-- Valid `F(G)`-objects of size `n`. -/
def objSet (n : ℕ) : Set Obj := {A | ovalid c A ∧ osize A = n}

theorem treeSet_finite (n : ℕ) : (treeSet c n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hS : (⋃ m ∈ Set.Iio n, treeSet c m).Finite := (Set.finite_Iio n).biUnion fun m hm => ih m hm
  refine ((Set.finite_singleton Tree.atom).union ((Set.finite_Iic n).biUnion fun k _ =>
    (Set.finite_Iio (c k)).biUnion fun t _ => (finite_lists hS k).image (Tree.node t))).subset ?_
  rintro g ⟨hv, rfl⟩
  cases g with
  | atom => exact Or.inl rfl
  | node t gs =>
    right
    simp only [tvalid] at hv
    refine Set.mem_iUnion₂.2 ⟨gs.length, Set.mem_Iic.2 (by simp only [tsize]; exact length_le_tsizeL gs), ?_⟩
    refine Set.mem_iUnion₂.2 ⟨t, Set.mem_Iio.2 hv.2.1, gs, ⟨rfl, fun g hg => ?_⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨tsize g, Set.mem_Iio.2 (by simp only [tsize]; exact tsize_lt_of_mem hg),
      tvalidL_mem c hv.2.2 hg, rfl⟩

theorem objSet_finite (n : ℕ) : (objSet c n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hT : (⋃ m ∈ Set.Iio n, treeSet c m).Finite :=
    (Set.finite_Iio n).biUnion fun m _ => treeSet_finite c m
  have hO : (⋃ m ∈ Set.Iio n, objSet c m).Finite := (Set.finite_Iio n).biUnion fun m hm => ih m hm
  refine (((treeSet_finite c n).image Obj.leaf).union ((Set.finite_Iic n).biUnion fun k _ =>
    (Set.finite_Iio (c k)).biUnion fun t _ => (finite_lists (hT.prod hO) k).image (Obj.node t))).subset ?_
  rintro A ⟨hv, rfl⟩
  cases A with
  | leaf g => exact Or.inl ⟨g, ⟨hv, rfl⟩, rfl⟩
  | node t us =>
    right
    simp only [ovalid] at hv
    refine Set.mem_iUnion₂.2 ⟨us.length, Set.mem_Iic.2 (by simp only [osize]; exact length_le_osizeL c hv.2.2), ?_⟩
    refine Set.mem_iUnion₂.2 ⟨t, Set.mem_Iio.2 hv.2.1, us, ⟨rfl, fun u hu => ?_⟩, rfl⟩
    obtain ⟨hg, hA⟩ := ovalidL_mem c hv.2.2 hu
    have hle := unit_le hu
    have h1 := tsize_pos c _ hg
    have h2 := osize_pos c _ hA
    refine ⟨Set.mem_iUnion₂.2 ⟨tsize u.1, Set.mem_Iio.2 (by simp only [osize]; omega), hg, rfl⟩,
      Set.mem_iUnion₂.2 ⟨osize u.2, Set.mem_Iio.2 (by simp only [osize]; omega), hA, rfl⟩⟩

/-- **P1.** The valid trees of size `n`, as a `Finset`. -/
noncomputable def trees (n : ℕ) : Finset Tree := (treeSet_finite c n).toFinset

/-- **P1.** The valid `F(G)`-objects of size `n`, as a `Finset`. -/
noncomputable def objs (n : ℕ) : Finset Obj := (objSet_finite c n).toFinset

lemma mem_trees {n : ℕ} {g : Tree} : g ∈ trees c n ↔ tvalid c g ∧ tsize g = n := by
  simp [trees, treeSet]

lemma mem_objs {n : ℕ} {A : Obj} : A ∈ objs c n ↔ ovalid c A ∧ osize A = n := by
  simp [objs, objSet]

/-- Theorem A, combinatorial form, on the finite size classes: for `n ≥ 2` both signed counts vanish. -/
theorem signed_objs (n : ℕ) (hn : 2 ≤ n) :
    ∑ A ∈ objs c n, (-1 : ℤ) ^ oinner A = 0 ∧ ∑ A ∈ objs c n, (-1 : ℤ) ^ oouter A = 0 :=
  signed_count_eq_zero c n hn (objs c n) fun _ => mem_objs c

end PseudoInvolution
