import Mathlib

/-!
# The factorial tree by sequences, and its labels as sums over down-walks (the note's Lemma 2)

A vertex at height `n` is a sequence `j = (j_1, …, j_n)` with `j_m ∈ {0, …, m-1}` (`Seq n`). Its label follows
Stanley's rule, `a_0 = 1`, `a_m = a_{m-1} + q a_{j_m}`, here with the factor `t^[j_m = 0]` of Corollary 4 on the first
term. A down-walk from `n` is a word in steps (`false`) and jumps (`true`): from `m ≥ 1` a step goes to `m - 1` and a
jump to `j_m`.

Every definition here has the same two parts: one from the top of `j` (`walks`, `label`, `zs`), and one from a lower
height `k` (`walksFrom`, …), which strips the last entry of `j` until the height is `k`.

`label_eq` is Lemma 2: the label is the sum, over the down-walks, of `q ^ #jumps * t ^ #(steps from m with j_m = 0)`.
-/

set_option linter.unusedSectionVars false

namespace FactorialTree

open Finset

/-- A vertex at height `n` of the factorial tree: `j ⟨m, _⟩` is `j_{m+1} ∈ {0, …, m}`. -/
abbrev Seq (n : ℕ) := (i : Fin n) → Fin ((i : ℕ) + 1)

namespace Seq

variable {m : ℕ}

/-- The parent: forget `j_{m+1}`. -/
def init (j : Seq (m + 1)) : Seq m := fun i => j i.castSucc

/-- The last entry `j_{m+1}`. -/
def top (j : Seq (m + 1)) : Fin (m + 1) := j (Fin.last m)

/-- The child with `j_{m+1} = x`. -/
def snoc (j : Seq m) (x : Fin (m + 1)) : Seq (m + 1) :=
  Fin.snoc (α := fun i : Fin (m + 1) => Fin ((i : ℕ) + 1)) j x

@[simp] lemma init_snoc (j : Seq m) (x : Fin (m + 1)) : (snoc j x).init = j := by
  funext i; simp [init, snoc]

@[simp] lemma top_snoc (j : Seq m) (x : Fin (m + 1)) : (snoc j x).top = x := by
  simp [top, snoc]

@[simp] lemma snoc_init_top (j : Seq (m + 1)) : snoc j.init j.top = j :=
  Fin.snoc_init_self (α := fun i : Fin (m + 1) => Fin ((i : ℕ) + 1)) j

lemma ext_iff' {j j' : Seq (m + 1)} : j = j' ↔ j.init = j'.init ∧ j.top = j'.top := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [← snoc_init_top j, ← snoc_init_top j', h1, h2]

end Seq

/-! ## Down-walks -/

mutual
/-- The down-walks from the top of `j`. -/
def walks : (m : ℕ) → Seq m → Finset (List Bool)
  | 0, _ => {[]}
  | m + 1, j => (walks m j.init).map ⟨List.cons false, List.cons_injective⟩ ∪
      (walksFrom m j.init j.top).map ⟨List.cons true, List.cons_injective⟩
  termination_by m _ => (m, 0)

/-- The down-walks from height `k` (for `k ≤ m`), read in the ancestor of `j` at height `k`. -/
def walksFrom : (m : ℕ) → Seq m → ℕ → Finset (List Bool)
  | 0, j, _ => walks 0 j
  | m + 1, j, k => if m + 1 ≤ k then walks (m + 1) j else walksFrom m j.init k
  termination_by m _ _ => (m, 1)
end

mutual
/-- The number of steps of a walk taken from a vertex `m` with `j_m = 0`. -/
def zs : (m : ℕ) → Seq m → List Bool → ℕ
  | m + 1, j, false :: w => (if j.top = 0 then 1 else 0) + zs m j.init w
  | m + 1, j, true :: w => zsFrom m j.init j.top w
  | _, _, _ => 0
  termination_by m _ _ => (m, 0)

/-- `zs` for a walk from height `k`. -/
def zsFrom : (m : ℕ) → Seq m → ℕ → List Bool → ℕ
  | 0, j, _, w => zs 0 j w
  | m + 1, j, k, w => if m + 1 ≤ k then zs (m + 1) j w else zsFrom m j.init k w
  termination_by m _ _ _ => (m, 1)
end

/-! ## Labels -/

variable {R : Type*} [CommSemiring R] (q t : R)

mutual
/-- Stanley's label of the vertex `j`, with the factor `t` of Corollary 4: `a_m = t^[j_m = 0] a_{m-1} + q a_{j_m}`. -/
def label : (m : ℕ) → Seq m → R
  | 0, _ => 1
  | m + 1, j => (if j.top = 0 then t else 1) * label m j.init + q * labelFrom m j.init j.top
  termination_by m _ => (m, 0)

/-- The label of the ancestor of `j` at height `k`. -/
def labelFrom : (m : ℕ) → Seq m → ℕ → R
  | 0, j, _ => label 0 j
  | m + 1, j, k => if m + 1 ≤ k then label (m + 1) j else labelFrom m j.init k
  termination_by m _ _ => (m, 1)
end

lemma disjoint_cons_cons (A B : Finset (List Bool)) :
    Disjoint (A.map ⟨List.cons false, List.cons_injective⟩) (B.map ⟨List.cons true, List.cons_injective⟩) := by
  rw [Finset.disjoint_left]
  intro w hA hB
  simp only [mem_map, Function.Embedding.coeFn_mk] at hA hB
  obtain ⟨a, -, rfl⟩ := hA
  obtain ⟨b, -, hb⟩ := hB
  simp at hb

/-- **The note's Lemma 2**, with the cycle variable: the label is a sum over the down-walks. -/
theorem label_eq : ∀ m : ℕ,
    (∀ j : Seq m, label q t m j = ∑ w ∈ walks m j, q ^ w.count true * t ^ zs m j w) ∧
    (∀ (j : Seq m) (k : ℕ), labelFrom q t m j k = ∑ w ∈ walksFrom m j k, q ^ w.count true * t ^ zsFrom m j k w)
  | 0 => by
      refine ⟨fun j => ?_, fun j k => ?_⟩
      · simp [label, walks, zs]
      · simp [labelFrom, label, walksFrom, walks, zsFrom, zs]
  | m + 1 => by
      obtain ⟨ih1, ih2⟩ := label_eq m
      have h1 : ∀ j : Seq (m + 1), label q t (m + 1) j =
          ∑ w ∈ walks (m + 1) j, q ^ w.count true * t ^ zs (m + 1) j w := by
        intro j
        rw [label, walks, Finset.sum_union (disjoint_cons_cons _ _), Finset.sum_map, Finset.sum_map, ih1, ih2,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Function.Embedding.coeFn_mk, List.count_cons_of_ne (by simp : false ≠ true), zs]
          split_ifs <;> simp [pow_add]
          ring
        · refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Function.Embedding.coeFn_mk, List.count_cons_self, zs, pow_succ]
          ring
      refine ⟨h1, fun j k => ?_⟩
      rw [labelFrom, walksFrom]
      split_ifs with hk
      · rw [h1]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [zsFrom, hk]
      · rw [ih2]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [zsFrom, hk]

end FactorialTree
