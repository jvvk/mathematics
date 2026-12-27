import LeanProofs.CubeTiling.Almost

/-!
# Exact covers of slots by groups, greedy choices, and the switch (Section 5.1)
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

theorem rep_rep (z : ZMod M) : rep (rep z) = rep z := by
  rcases rep_or z with h | h
  · rw [h, h]
  · rw [h, rep_reflect, h]

/-- The slots used by a group with option `o`, as a set of representatives. -/
def cells (A B : ZMod M) (o : ZMod M × ZMod M) : Finset (ZMod M) :=
  univ.image fun k => rep (lab A B k o)

theorem cells_eq (A B x p : ZMod M) :
    cells A B (x, p) = {rep x, rep (A - x), rep p, rep (x + B - p)} := by
  ext v
  simp only [cells, mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, mem_singleton]
  simp [lab, eq_comm]

/-- The groups in `G` can be labelled so as to use each slot of `U` once, and no other. -/
def Cov (A B : Fin m → ZMod M) (G : Finset (Fin m)) (U : Finset (ZMod M)) : Prop :=
  ∃ o : Fin m → ZMod M × ZMod M, (∀ i ∈ G, #(cells (A i) (B i) (o i)) = 4) ∧
    (∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (cells (A i) (B i) (o i)) (cells (A j) (B j) (o j))) ∧
    G.biUnion (fun i => cells (A i) (B i) (o i)) = U

variable {A B : Fin m → ZMod M}

theorem Cov.empty : Cov A B ∅ ∅ := ⟨fun _ => 0, by simp, by simp, by simp⟩

theorem Cov.single (i : Fin m) (o : ZMod M × ZMod M) (h : #(cells (A i) (B i) o) = 4) :
    Cov A B {i} (cells (A i) (B i) o) :=
  ⟨fun _ => o, by simpa using h, by
    intro a ha b hb hab; rw [mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab, by simp⟩

theorem Cov.union {G G' : Finset (Fin m)} {U U' : Finset (ZMod M)} (h : Cov A B G U)
    (h' : Cov A B G' U') (hG : Disjoint G G') (hU : Disjoint U U') :
    Cov A B (G ∪ G') (U ∪ U') := by
  classical
  obtain ⟨o, a, b, rfl⟩ := h
  obtain ⟨o', a', b', rfl⟩ := h'
  let q : Fin m → ZMod M × ZMod M := fun i => if i ∈ G then o i else o' i
  have q1 : ∀ i ∈ G, q i = o i := fun i hi => ite_eq_left hi
  have q2 : ∀ i ∈ G', q i = o' i := fun i hi => ite_eq_right (Finset.disjoint_right.1 hG hi)
  have cross : ∀ i ∈ G, ∀ j ∈ G', Disjoint (cells (A i) (B i) (o i)) (cells (A j) (B j) (o' j)) :=
    fun i hi j hj => Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem
      (fun i => cells (A i) (B i) (o i)) hi) (Finset.disjoint_of_subset_right
      (Finset.subset_biUnion_of_mem (fun i => cells (A i) (B i) (o' i)) hj) hU)
  refine ⟨q, fun i hi => ?_, fun i hi j hj hij => ?_, ?_⟩
  · rcases mem_union.1 hi with h | h
    · rw [q1 i h]; exact a i h
    · rw [q2 i h]; exact a' i h
  · rcases mem_union.1 hi with h | h <;> rcases mem_union.1 hj with g | g
    · rw [q1 i h, q1 j g]; exact b i h j g hij
    · rw [q1 i h, q2 j g]; exact cross i h j g
    · rw [q2 i h, q1 j g]; exact (cross j g i h).symm
    · rw [q2 i h, q2 j g]; exact b' i h j g hij
  · rw [Finset.union_biUnion]
    congr 1
    · exact Finset.biUnion_congr rfl fun i hi => by rw [q1 i hi]
    · exact Finset.biUnion_congr rfl fun i hi => by rw [q2 i hi]

theorem Cov.biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (G : ι → Finset (Fin m))
    (U : ι → Finset (ZMod M)) (h : ∀ i ∈ s, Cov A B (G i) (U i))
    (hG : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j))
    (hU : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    Cov A B (s.biUnion G) (s.biUnion U) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cov.empty
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have hne : ∀ j ∈ s, a ≠ j := fun j hj e => ha (e ▸ hj)
    refine (h a (mem_insert_self _ _)).union (ih (fun i hi => h i (mem_insert_of_mem hi))
      (fun i hi j hj => hG i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi j hj => hU i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))) ?_ ?_
    · exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj =>
        hG a (mem_insert_self _ _) j (mem_insert_of_mem hj) (hne j hj)
    · exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj =>
        hU a (mem_insert_self _ _) j (mem_insert_of_mem hj) (hne j hj)

/-- Greedy choice of objects with disjoint footprints. -/
theorem greedy {ι α β : Type*} [DecidableEq ι] [DecidableEq β] [Nonempty α] (s : Finset ι) (K : ℕ)
    (valid : ι → α → Prop) (foot : ι → α → Finset β)
    (hK : ∀ i a, valid i a → #(foot i a) ≤ K)
    (hex : ∀ i ∈ s, ∀ F : Finset β, #F ≤ K * #s → ∃ a, valid i a ∧ Disjoint (foot i a) F) :
    ∃ a : ι → α, (∀ i ∈ s, valid i (a i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (foot i (a i)) (foot j (a j)) := by
  suffices h : ∀ t ⊆ s, ∃ a : ι → α, (∀ i ∈ t, valid i (a i)) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (foot i (a i)) (foot j (a j)) from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
  | insert b t hb ih =>
    intro hts
    obtain ⟨a, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hts)
    have hF : #(t.biUnion fun i => foot i (a i)) ≤ K * #s := by
      refine (Finset.card_biUnion_le_card_mul _ _ K fun i hi => hK _ _ (h1 i hi)).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card ((Finset.subset_insert _ _).trans hts))
    obtain ⟨x, hx, hd⟩ := hex b (hts (mem_insert_self _ _)) _ hF
    have hd' : ∀ j ∈ t, Disjoint (foot b x) (foot j (a j)) := fun j hj =>
      (Finset.disjoint_biUnion_right _ _ _).1 hd j hj
    have hne : ∀ j ∈ t, j ≠ b := fun j hj e => hb (e ▸ hj)
    refine ⟨Function.update a b x, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · simpa using hx
      · rw [Function.update_of_ne (hne i hi)]; exact h1 i hi
    · rcases mem_insert.1 hi with e | hi' <;> rcases mem_insert.1 hj with g | hj'
      · exact absurd (e.trans g.symm) hij
      · rw [e, Function.update_self, Function.update_of_ne (hne j hj')]; exact hd' j hj'
      · rw [g, Function.update_self, Function.update_of_ne (hne i hi')]; exact (hd' i hi').symm
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact h2 i hi' j hj' hij

/-- The private slots of a switch between `2f` and `2g`. -/
def priv (A B f g : ZMod M) : Finset (ZMod M) :=
  {rep (f + g), rep (f + (-1 - g - B)), rep (f + (-2 - g - A - B))}

/-- The first state of the switch uses `2f`. -/
theorem switch_left (A B f g : ZMod M) :
    cells A B (f - g - 1 - B, 2 * f) = insert (rep (2 * f)) (priv A B f g) := by
  rw [cells_eq, priv]
  rw [show A - (f - g - 1 - B) = -1 - (f + (-2 - g - A - B)) by ring,
    show f - g - 1 - B + B - 2 * f = -1 - (f + g) by ring,
    show f - g - 1 - B = f + (-1 - g - B) by ring, rep_reflect, rep_reflect]
  ext v; simp only [mem_insert, mem_singleton]; tauto

/-- The second state uses `2g`, and the same private slots. -/
theorem switch_right (A B f g : ZMod M) :
    cells A B (f - g - 1 - B, -1 - 2 * g) = insert (rep (2 * g)) (priv A B f g) := by
  rw [cells_eq, priv]
  rw [show A - (f - g - 1 - B) = -1 - (f + (-2 - g - A - B)) by ring,
    show f - g - 1 - B + B - (-1 - 2 * g) = f + g by ring,
    show f - g - 1 - B = f + (-1 - g - B) by ring, rep_reflect, rep_reflect]
  ext v; simp only [mem_insert, mem_singleton]; tauto

end CubeTiling
