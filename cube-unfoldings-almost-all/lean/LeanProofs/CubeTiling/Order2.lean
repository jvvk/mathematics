import LeanProofs.CubeTiling.Order1

/-!
# The early list (Section 11.2)

The variables of the edges in the skeleton `S`, in an order that goes from the root outwards and in
which vertices of large rank come first.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

/-- `u` and the flagged cluster below it. -/
def cl (p : V → Option V) (Fl : V → Prop) (u : V) : Finset V :=
  univ.filter fun w => Le p u w ∧ ∀ z, Le p u z → Le p z w → z ≠ u → Fl z

/-- The descendants of a vertex, itself included. -/
def desc (p : V → Option V) (v : V) : Finset V := univ.filter fun w => Le p v w

def weight (p : V → Option V) (Fl : V → Prop) (ax : V → I) (v : V) : ℕ :=
  ∑ u ∈ univ.filter (fun u => ax u = ax v), #(cl p Fl u)

def rank (p : V → Option V) (Fl : V → Prop) (ax : V → I) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => Le p v u).sup (weight p Fl ax)

def dep (p : V → Option V) (v : V) : ℕ := #(univ.filter fun z => Le p z v)

def key (p : V → Option V) (Fl : V → Prop) (ax : V → I) (S : Finset V) (v : V) : ℕ :=
  (S.sup (weight p Fl ax) - rank p Fl ax S v) * (Fintype.card V + 1) + dep p v

section Key
variable {p : V → Option V} {o : V} (H : RT p o) {Fl : V → Prop} {ax : V → I} {S : Finset V}
include H

theorem dep_lt {a v : V} (h : Le p a v) (hne : a ≠ v) : dep p a < dep p v := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨v, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h
  · simp [Le.refl]
  · simp only [mem_filter, mem_univ, true_and]; exact fun h' => hne (H.antisymm h h')

omit H in
theorem rank_anti {a v : V} (h : Le p a v) : rank p Fl ax S v ≤ rank p Fl ax S a :=
  Finset.sup_mono fun u hu => by
    simp only [mem_filter] at hu ⊢; exact ⟨hu.1, h.trans hu.2⟩

omit H in
theorem rank_le (v : V) : rank p Fl ax S v ≤ S.sup (weight p Fl ax) :=
  Finset.sup_mono (Finset.filter_subset _ _)

theorem key_lt {a v : V} (h : Le p a v) (hne : a ≠ v) : key p Fl ax S a < key p Fl ax S v := by
  have h1 := dep_lt H h hne
  have h2 : S.sup (weight p Fl ax) - rank p Fl ax S a ≤ S.sup (weight p Fl ax) - rank p Fl ax S v :=
    Nat.sub_le_sub_left (rank_anti h) _
  have := Nat.mul_le_mul_right (Fintype.card V + 1) h2
  unfold key; omega

omit H in
theorem rank_of_key {a v : V} (h : key p Fl ax S a ≤ key p Fl ax S v) :
    rank p Fl ax S v ≤ rank p Fl ax S a := by
  by_contra hcon
  push Not at hcon
  have h1 := rank_le (p := p) (Fl := Fl) (ax := ax) (S := S) v
  have h2 : dep p v ≤ Fintype.card V := Finset.card_le_univ _
  have h3 : S.sup (weight p Fl ax) - rank p Fl ax S v + 1 ≤ S.sup (weight p Fl ax) - rank p Fl ax S a := by
    omega
  have h4 := Nat.mul_le_mul_right (Fintype.card V + 1) h3
  rw [add_mul] at h4
  unfold key at h; omega

end Key

/-- A list ordered by a key. -/
theorem exists_sorted (A : Finset I) (k : I → ℕ) : ∃ E : List I, E.Nodup ∧ E.toFinset = A ∧
    ∀ l1 i l2, E = l1 ++ i :: l2 → i ∈ A ∧ (∀ j ∈ l1, j ∈ A ∧ j ≠ i ∧ k j ≤ k i) ∧
      ∀ j ∈ A, k j < k i → j ∈ l1 := by
  let r : I → I → Prop := fun i j => k i ≤ k j
  haveI : Std.Total r := ⟨fun i j => le_total _ _⟩
  haveI : IsTrans I r := ⟨fun _ _ _ h h' => le_trans h h'⟩
  have hp := List.perm_insertionSort r A.toList
  have hs := List.pairwise_insertionSort r A.toList
  have hnd := (hp.nodup_iff).2 A.nodup_toList
  have hmem : ∀ j, j ∈ List.insertionSort r A.toList ↔ j ∈ A := fun j => by rw [hp.mem_iff]; simp
  refine ⟨_, hnd, by ext j; rw [List.mem_toFinset, hmem], fun l1 i l2 h => ?_⟩
  rw [h] at hs hnd hmem
  have h1 := List.pairwise_append.1 hs
  have h2 := List.nodup_append.1 hnd
  refine ⟨(hmem i).1 (by simp), fun j hj => ⟨(hmem j).1 (by simp [hj]), h2.2.2 j hj i (by simp),
    h1.2.2 j hj i (by simp)⟩, fun j hj hk => ?_⟩
  rcases List.mem_append.1 ((hmem j).2 hj) with h3 | h3
  · exact h3
  · rcases List.mem_cons.1 h3 with rfl | h3
    · exact absurd hk (lt_irrefl _)
    · exact absurd ((List.pairwise_cons.1 h1.2.1).1 j h3) (not_le.2 hk)

/-- What the early list needs from the tree. -/
structure Skel (p : V → Option V) (opp : V → V) (S : Finset V) (o : V) (Fl : V → Prop) (m : ℕ) :
    Prop where
  oS : o ∈ S
  up : ∀ u v, Le p u v → v ∈ S → u ∈ S
  fl1 : ∀ v, opp v ∈ S → Fl v
  fl2 : ∀ v, Le p (opp v) v → Fl v
  cl_le : ∀ v, #(cl p Fl v) ≤ m

namespace Axes
variable {p : V → Option V} {o : V} {opp : V → V} {ax : V → I} {e : W → V} {c : W → I → ℤ}
  (X : Axes p o opp ax e c) {S : Finset V} {Fl : V → Prop} {m : ℕ} (Y : Skel p opp S o Fl m)
include X Y

/-- **The early list.** -/
theorem early_list : ∃ E : List I, E.Nodup ∧ E.toFinset = S.image ax ∧
    #(placed c E.toFinset) ≤ ∑ v ∈ S, #(cl p Fl v) ∧
    ∀ l1 i l2, E = l1 ++ i :: l2 → #(grp c l1.toFinset i) ≤ 6 * m ∧
      #(prs c l1.toFinset i) ≤ 48 * m ^ 2 ∧
      #(placed c l1.toFinset) ≤
        ∑ v ∈ S.filter (fun v => #(grp c l1.toFinset i) ≤ rank p Fl ax S v), #(cl p Fl v) := by
  let k : V → ℕ := key p Fl ax S
  have hmin : ∀ i, ∃ v, i ∈ S.image ax → v ∈ S ∧ ax v = i ∧ ∀ z ∈ S, ax z = i → k v ≤ k z := by
    intro i
    by_cases hi : i ∈ S.image ax
    · obtain ⟨v0, hv0, h0⟩ := mem_image.1 hi
      obtain ⟨v, hv, hmin⟩ := (S.filter fun v => ax v = i).exists_min_image k ⟨v0, by simp [hv0, h0]⟩
      simp only [mem_filter] at hv hmin
      exact ⟨v, fun _ => ⟨hv.1, hv.2, fun z hz hz' => hmin z ⟨hz, hz'⟩⟩⟩
    · exact ⟨o, fun h => absurd h hi⟩
  choose tr htr using hmin
  -- a vertex with a variable of the skeleton is flagged or a trigger
  have hflag : ∀ z, ax z ∈ S.image ax → z ≠ tr (ax z) → Fl z := by
    intro z hz hne
    obtain ⟨h1, h2, h3⟩ := htr _ hz
    by_cases hc : Le p (opp z) z
    · exact Y.fl2 z hc
    have hc' : ¬ Le p (opp (tr (ax z))) (tr (ax z)) := fun hc' => by
      obtain ⟨w, g1, g2, g3⟩ := X.copy _ hc'
      have := h3 w (Y.up _ _ g1 h1) (g3.trans h2)
      exact absurd (key_lt X.tree (Fl := Fl) (ax := ax) (S := S) g1 g2) (not_lt.2 this)
    rcases X.seeds (tr (ax z)) z h2 hc' hc with e | e
    · exact absurd e.symm hne
    · exact Y.fl1 z (e ▸ h1)
  -- placed cells lie in the clusters of the triggers
  have hplaced : ∀ A : Finset I, A ⊆ S.image ax → #(placed c A) ≤ ∑ j ∈ A, #(cl p Fl (tr j)) := by
    intro A hA
    rw [← Finset.card_image_of_injective _ X.inj]
    refine (Finset.card_le_card fun v hv => ?_).trans Finset.card_biUnion_le
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    have hw' := (X.mem _ _).1 (mem_placed.1 hw)
    have hoS : ax o ∈ S.image ax := mem_image_of_mem _ Y.oS
    have hto : tr (ax o) = o := by
      obtain ⟨h1, h2, h3⟩ := htr _ hoS
      by_contra hne
      exact absurd (key_lt X.tree (Fl := Fl) (ax := ax) (S := S) (X.tree.root_le (tr (ax o)))
        (Ne.symm hne)) (not_lt.2 (h3 o Y.oS rfl))
    obtain ⟨t, h1, h2, h3⟩ := X.tree.deepest (fun z => z = tr (ax z)) (e w)
      ⟨o, X.tree.root_le _, hto.symm⟩
    refine mem_biUnion.2 ⟨ax t, hw' t h1, ?_⟩
    rw [← h2]
    exact mem_filter.2 ⟨mem_univ _, h1, fun z g1 g2 g3 => hflag z (hA (hw' z g2)) (h3 z g1 g2 g3)⟩
  have htrinj : ∀ A : Finset I, A ⊆ S.image ax → Set.InjOn tr A := fun A hA i hi j hj h => by
    rw [← (htr i (hA hi)).2.1, h, (htr j (hA hj)).2.1]
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_sorted (S.image ax) fun i => k (tr i)
  refine ⟨E, hE1, hE2, ?_, ?_⟩
  · rw [hE2]
    refine (hplaced _ subset_rfl).trans ?_
    rw [← Finset.sum_image (f := fun v => #(cl p Fl v)) (htrinj _ subset_rfl)]
    exact Finset.sum_le_sum_of_subset fun v hv => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hv; exact (htr j hj).1
  intro l1 i l2 h
  obtain ⟨hi, hl1, hl2⟩ := hE3 l1 i l2 h
  obtain ⟨t1, t2, t3⟩ := htr i hi
  have hA : insert i l1.toFinset ⊆ S.image ax := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hi
    · exact (hl1 j (List.mem_toFinset.1 hj)).1
  have hkey : ∀ j ∈ insert i l1.toFinset, k (tr j) ≤ k (tr i) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact le_rfl
    · exact (hl1 j (List.mem_toFinset.1 hj)).2.2
  have hC : ∀ t w, (ax t = i ∨ ax t ∉ insert i l1.toFinset) → Btw p ax (insert i l1.toFinset) t w →
      w ∈ cl p Fl t := by
    intro t w ht hb
    refine mem_filter.2 ⟨mem_univ _, hb.1, fun z g1 g2 g3 => ?_⟩
    have hz := hb.2 z g1 g2 g3
    refine hflag z (hA hz) fun e => ?_
    have hzS : z ∈ S := e ▸ (htr _ (hA hz)).1
    have htS := Y.up _ _ g1 hzS
    have h1 : k t < k z := key_lt X.tree g1 (Ne.symm g3)
    have h2 : k z ≤ k (tr i) := by have := hkey _ hz; rwa [← e] at this
    rcases ht with ht | ht
    · exact absurd (t3 t htS ht) (not_le.2 (h1.trans_le h2))
    · have h3 := (htr (ax t) (mem_image_of_mem _ htS)).2.2 t htS rfl
      exact ht (Finset.mem_insert_of_mem (List.mem_toFinset.2
        (hl2 _ (mem_image_of_mem _ htS) (h3.trans_lt (h1.trans_le h2)))))
  refine ⟨X.grp_le' (cl p Fl) (fun t w h => hC t w (Or.inl h)) fun t _ => Y.cl_le t,
    X.prs_le (cl p Fl) hC fun t _ => Y.cl_le t, ?_⟩
  have hg : #(grp c l1.toFinset i) ≤ weight p Fl ax (tr i) := by
    have := X.grp_le (cl p Fl) fun t w h => hC t w (Or.inl h)
    rwa [weight, t2]
  have hsub : l1.toFinset ⊆ S.image ax := (Finset.subset_insert _ _).trans hA
  refine (hplaced _ hsub).trans ?_
  rw [← Finset.sum_image (f := fun v => #(cl p Fl v)) (htrinj _ hsub)]
  refine Finset.sum_le_sum_of_subset fun v hv => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
  refine mem_filter.2 ⟨(htr j (hsub hj)).1, ?_⟩
  refine le_trans (hg.trans ?_) (rank_of_key (hkey j (Finset.mem_insert_of_mem hj)))
  exact Finset.le_sup (f := weight p Fl ax) (mem_filter.2 ⟨t1, Le.refl _⟩)

end Axes
end CubeTiling
