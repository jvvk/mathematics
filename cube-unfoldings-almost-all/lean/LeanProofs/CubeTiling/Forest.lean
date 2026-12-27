import Mathlib

/-!
# Counting trees that contain a forest

A rooted forest on `V` is a parent map `p : V → Option V` without cycles; the roots are the `v` with
`p v = none`. `card_extensions`: a rooted forest with `k + 1` roots extends to exactly `N ^ k`
rooted trees. The proof is Pitman's double count: in a tree that extends the forest, each root of
the forest except the root of the tree has a parent, and there are `N * k` ways to give one more
root a parent. This replaces the citation of the classical count in Section 3 of the paper.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No cycles: every vertex is reached by induction from its ancestors. -/
def Acyc (p : V → Option V) : Prop := WellFounded fun a b => p b = some a

/-- The roots of a parent map. -/
def roots (p : V → Option V) : Finset V := univ.filter fun v => p v = none

/-- `q` contains all parent-child pairs of `p`. -/
def Ext (p q : V → Option V) : Prop := ∀ v u, p v = some u → q v = some u

/-- `r` is the root of `v`. -/
inductive HasRoot (p : V → Option V) : V → V → Prop
  | root {v} : p v = none → HasRoot p v v
  | step {v u r} : p v = some u → HasRoot p u r → HasRoot p v r

variable {p q : V → Option V}

@[simp] theorem mem_roots {v : V} : v ∈ roots p ↔ p v = none := by simp [roots]

theorem HasRoot.isRoot {v r : V} (h : HasRoot p v r) : p r = none := by
  induction h with
  | root h => exact h
  | step _ _ ih => exact ih

theorem HasRoot.unique {v r s : V} (h : HasRoot p v r) (h' : HasRoot p v s) : r = s := by
  induction h with
  | root h => cases h' with
    | root _ => rfl
    | step h2 _ => rw [h] at h2; cases h2
  | step h1 _ ih => cases h' with
    | root h2 => rw [h1] at h2; cases h2
    | step h2 h3 => rw [h1] at h2; cases h2; exact ih h3

theorem Acyc.exists_root (hp : Acyc p) (v : V) : ∃ r, HasRoot p v r := by
  induction v using hp.induction with
  | _ v ih =>
    rcases h : p v with _ | u
    · exact ⟨v, .root h⟩
    · obtain ⟨r, hr⟩ := ih u h; exact ⟨r, .step h hr⟩

theorem acyc_of_exists_root (h : ∀ v, ∃ r, HasRoot p v r) : Acyc p := by
  refine ⟨fun v => ?_⟩
  obtain ⟨r, hr⟩ := h v
  induction hr with
  | root h => exact ⟨_, fun u hu => by rw [h] at hu; cases hu⟩
  | step h _ ih => exact ⟨_, fun u hu => by rw [h] at hu; cases hu; exact ih⟩

theorem Acyc.anti (hq : Acyc q) (h : Ext p q) : Acyc p :=
  Subrelation.wf (fun {_ _} hab => h _ _ hab) hq

theorem Ext.refl (p : V → Option V) : Ext p p := fun _ _ h => h

theorem ext_update_iff {v u : V} (hv : p v = none) :
    Ext (Function.update p v (some u)) q ↔ Ext p q ∧ q v = some u := by
  constructor
  · refine fun h => ⟨fun w x hw => h w x ?_, h v u (by simp)⟩
    rw [Function.update_of_ne, hw]
    rintro rfl; rw [hv] at hw; cases hw
  · rintro ⟨h, h'⟩ w x hw
    by_cases e : w = v
    · subst e; simp at hw; rw [h', hw]
    · rw [Function.update_of_ne e] at hw; exact h w x hw

theorem HasRoot.update_of_ne {v w s : V} (o : Option V) (hv : p v = none) (h : HasRoot p w s)
    (hs : s ≠ v) : HasRoot (Function.update p v o) w s := by
  induction h with
  | root h => exact .root (by rw [Function.update_of_ne hs, h])
  | @step w x s h _ ih =>
    refine .step ?_ (ih hs)
    rw [Function.update_of_ne, h]
    rintro rfl; rw [hv] at h; cases h

theorem HasRoot.update_self {v u w r : V} (hv : p v = none) (hr : HasRoot p u r) (hne : r ≠ v)
    (h : HasRoot p w v) : HasRoot (Function.update p v (some u)) w r := by
  induction h with
  | root h => exact .step (Function.update_self ..) (hr.update_of_ne _ hv hne)
  | @step w x s h _ ih =>
    refine .step ?_ (ih hv hne)
    rw [Function.update_of_ne, h]
    rintro rfl; rw [hv] at h; cases h

/-- Giving the root `v` the parent `u` keeps the forest acyclic when `v` is not the root of `u`. -/
theorem Acyc.update (hp : Acyc p) {v u : V} (hv : p v = none) (hr : ¬ HasRoot p u v) :
    Acyc (Function.update p v (some u)) := by
  obtain ⟨r, hu⟩ := hp.exists_root u
  have hne : r ≠ v := by rintro rfl; exact hr hu
  refine acyc_of_exists_root fun w => ?_
  obtain ⟨s, hs⟩ := hp.exists_root w
  by_cases e : s = v
  · subst e; exact ⟨r, HasRoot.update_self hv hu hne hs⟩
  · exact ⟨s, hs.update_of_ne _ hv e⟩

theorem HasRoot.reach {v r : V} (h : HasRoot p v r) :
    Relation.ReflTransGen (fun a b => p b = some a) r v := by
  induction h with
  | root _ => exact .refl
  | step h _ ih => exact ih.tail h

theorem Acyc.not_hasRoot (hq : Acyc q) (h : Ext p q) {v u : V} (hvu : q v = some u) :
    ¬ HasRoot p u v := by
  intro hr
  have h1 : Relation.ReflTransGen (fun a b => q b = some a) v u :=
    Relation.ReflTransGen.mono (fun a b hab => h b a hab) _ _ hr.reach
  have h2 : Relation.TransGen (fun a b => q b = some a) v v := .tail' h1 hvu
  exact (WellFounded.transGen hq).asymmetric _ _ h2 h2

theorem roots_anti (h : Ext p q) : roots q ⊆ roots p := by
  intro v hv
  rw [mem_roots] at hv ⊢
  rcases e : p v with _ | u
  · rfl
  · rw [h v u e] at hv; cases hv

theorem roots_update {v u : V} : roots (Function.update p v (some u)) = (roots p).erase v := by
  ext w
  by_cases e : w = v
  · subst e; simp
  · simp [e]

open Classical in
/-- Rooted trees on `V`: acyclic parent maps with one root. -/
noncomputable def rootedTrees (V : Type*) [Fintype V] [DecidableEq V] : Finset (V → Option V) :=
  univ.filter fun q => Acyc q ∧ #(roots q) = 1

open Classical in
/-- **Pitman's count.** A rooted forest with `k + 1` roots extends to `N ^ k` rooted trees. -/
theorem card_extensions (k : ℕ) : ∀ p : V → Option V, Acyc p → #(roots p) = k + 1 →
    #((rootedTrees V).filter (Ext p)) = Fintype.card V ^ k := by
  induction k with
  | zero =>
    intro p hp hk
    rw [pow_zero, Finset.card_eq_one]
    refine ⟨p, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [rootedTrees, hp, hk, Ext.refl], ?_⟩⟩
    intro q hq
    simp only [rootedTrees, mem_filter, mem_univ, true_and] at hq
    obtain ⟨⟨hq, h1⟩, he⟩ := hq
    have hr : roots q = roots p := Finset.eq_of_subset_of_card_le (roots_anti he) (by omega)
    funext v
    rcases e : p v with _ | u
    · exact mem_roots.1 (hr ▸ mem_roots.2 e)
    · exact he v u e
  | succ k ih =>
    intro p hp hk
    let P : Finset (V × V) := univ.filter fun a => p a.1 = none ∧ ¬ HasRoot p a.2 a.1
    have hP : #P = Fintype.card V * (k + 1) := by
      have : #P = ∑ u : V, #((roots p).filter fun v => ¬ HasRoot p u v) := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext v; simp
      rw [this, Finset.sum_const_nat (m := k + 1), Finset.card_univ]
      intro u _
      obtain ⟨r, hr⟩ := hp.exists_root u
      have : (roots p).filter (fun v => ¬ HasRoot p u v) = (roots p).erase r := by
        ext v
        simp only [mem_filter, mem_erase, and_comm (b := v ∈ roots p)]
        refine and_congr_right fun _ => not_congr ⟨fun h => h.unique hr, ?_⟩
        rintro rfl; exact hr
      rw [this, Finset.card_erase_of_mem (mem_roots.2 hr.isRoot), hk]; rfl
    have h1 : ∑ a ∈ P, #((rootedTrees V).filter (Ext (Function.update p a.1 (some a.2)))) =
        #P * Fintype.card V ^ k := by
      refine Finset.sum_const_nat fun a ha => ?_
      simp only [P, mem_filter, mem_univ, true_and] at ha
      refine ih _ (hp.update ha.1 ha.2) ?_
      rw [roots_update, Finset.card_erase_of_mem (mem_roots.2 ha.1), hk]; rfl
    have h2 : ∑ a ∈ P, #((rootedTrees V).filter (Ext (Function.update p a.1 (some a.2)))) =
        #((rootedTrees V).filter (Ext p)) * (k + 1) := by
      have : ∀ a ∈ P, #((rootedTrees V).filter (Ext (Function.update p a.1 (some a.2)))) =
          ∑ q ∈ (rootedTrees V).filter (Ext p), if q a.1 = some a.2 then 1 else 0 := by
        intro a ha
        simp only [P, mem_filter, mem_univ, true_and] at ha
        rw [← Finset.card_filter, Finset.filter_filter]
        congr 1; ext q
        simp only [mem_filter, ext_update_iff ha.1]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_const_nat fun q hq => ?_
      simp only [rootedTrees, mem_filter, mem_univ, true_and] at hq
      obtain ⟨⟨hq, hq1⟩, he⟩ := hq
      rw [← Finset.card_filter]
      have : #(roots p \ roots q) = k + 1 := by
        rw [Finset.card_sdiff_of_subset (roots_anti he), hk, hq1]; rfl
      rw [← this]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [P, mem_filter, mem_univ, true_and] at ha
        simp [ha.1.1, ha.2]
      · intro a ha b hb hab
        simp only [mem_filter] at ha hb
        refine Prod.ext hab ?_
        have := ha.2; rw [hab, hb.2] at this; exact (Option.some.inj this).symm
      · intro v hv
        simp only [mem_sdiff, mem_roots] at hv
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hv.2
        exact ⟨(v, u), by simp [P, hv.1, hu, hq.not_hasRoot he hu], rfl⟩
    have h3 : #((rootedTrees V).filter (Ext p)) * (k + 1) =
        Fintype.card V ^ (k + 1) * (k + 1) := by
      rw [← h2, h1, hP]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h3

end CubeTiling
