import Mathlib

/-!
# Stanley, EC1 supplement, Chapter 6, Problem 2(b): Stanley's trees are a Schröder φ-tree class

A plane tree is *admissible* if every vertex with exactly one child has a leaf as that child. With `D` the
admissible trees with at least two vertices and `U` the pairs (vertex, admissible tree), the note's Lemma 6 is a
size-preserving bijection `Ψ : D → U ⊔ U × D ⊔ D × D` (`Psi`, inverse `Phi`). It is the species form of
`D = U + U D + D²`, so `D = C(U)` for the large Schröder class `C = t + tC + C²`, and `F = x + C(xF)`.

Proved here: `Psi_mem`, `Phi_mem` (both maps land in the right sets), `Phi_Psi`, `Psi_Phi` (mutually inverse) and
`size_Psi` (size preserved). The iteration into large Schröder records (`iter_bij`) and the series identities
`D = C(U)` and `F = x + C(xF)` are in `Stanley.lean`; the final recursive correspondence between admissible trees and
`φ`-trees is formalised there as an equality of counting series (`A_eq_TS`), not as a map.
-/

namespace PseudoInvolution.Schroeder

/-- Plane trees: a root with an ordered list of subtrees. -/
inductive PTree
  | node : List PTree → PTree

open PTree

def leaf : PTree := node []
def stick : PTree := node [leaf]

def isLeaf : PTree → Bool
  | node [] => true
  | _ => false

lemma isLeaf_iff (T : PTree) : isLeaf T = true ↔ T = leaf := by
  rcases T with ⟨_ | _⟩ <;> simp [isLeaf, leaf]

mutual
/-- Number of vertices. -/
def size : PTree → ℕ
  | node l => 1 + sizeL l
def sizeL : List PTree → ℕ
  | [] => 0
  | T :: l => size T + sizeL l
end

mutual
/-- Admissible: a vertex with exactly one child has a leaf child. -/
def adm : PTree → Prop
  | node l => (∀ c, l = [c] → c = leaf) ∧ admL l
def admL : List PTree → Prop
  | [] => True
  | T :: l => adm T ∧ admL l
end

/-- The codomain `U ⊔ U × D ⊔ D × D`; `U S` is the pair (vertex, `S`). -/
inductive Img
  | U (S : PTree)
  | UD (S D : PTree)
  | DD (D₁ D₂ : PTree)

open Img

def imgSize : Img → ℕ
  | U S => 1 + size S
  | UD S D => 1 + size S + size D
  | DD D₁ D₂ => size D₁ + size D₂

def inCod : Img → Prop
  | U S => adm S
  | UD S D => adm S ∧ adm D ∧ D ≠ leaf
  | DD D₁ D₂ => adm D₁ ∧ D₁ ≠ leaf ∧ adm D₂ ∧ D₂ ≠ leaf

/-- The note's `Ψ` (the value on `leaf` is irrelevant). -/
def Psi : PTree → Img
  | node [] => U leaf
  | node [_] => U leaf
  | node [T₁, T₂] =>
      if isLeaf T₁ then (if isLeaf T₂ then U stick else DD stick T₂) else UD T₂ T₁
  | node (T₁ :: T₂ :: T₃ :: l) =>
      if isLeaf T₁ then U (node (T₂ :: T₃ :: l)) else DD (node (T₂ :: T₃ :: l)) T₁

/-- The inverse of `Ψ`. -/
def Phi : Img → PTree
  | U (node []) => stick
  | U (node [_]) => node [leaf, leaf]
  | U (node (S₁ :: S₂ :: l)) => node (leaf :: S₁ :: S₂ :: l)
  | UD S D => node [D, S]
  | DD (node []) D₂ => node [leaf, D₂]
  | DD (node [_]) D₂ => node [leaf, D₂]
  | DD (node (S₁ :: S₂ :: l)) D₁ => node (D₁ :: S₁ :: S₂ :: l)

lemma adm_leaf : adm leaf := by simp [leaf, adm, admL]
lemma adm_stick : adm stick := by simp [stick, leaf, adm, admL]

lemma adm_node_cons₂ {T₁ T₂ : PTree} {l : List PTree} :
    adm (node (T₁ :: T₂ :: l)) ↔ adm T₁ ∧ admL (T₂ :: l) := by
  simp [adm, admL]

lemma admL_cons {T : PTree} {l : List PTree} : admL (T :: l) ↔ adm T ∧ admL l := by
  simp [admL]

lemma ne_leaf_of_isLeaf {T : PTree} (h : isLeaf T = false) : T ≠ leaf := by
  intro e; rw [e] at h; simp [isLeaf, leaf] at h

lemma isLeaf_false_of_ne {T : PTree} (h : T ≠ leaf) : isLeaf T = false := by
  cases e : isLeaf T
  · rfl
  · exact absurd ((isLeaf_iff T).1 e) h

lemma node_ne_leaf {T : PTree} {l : List PTree} : node (T :: l) ≠ leaf := by
  simp [leaf]

lemma eq_leaf {T : PTree} (h : isLeaf T = true) : T = leaf := (isLeaf_iff T).1 h

lemma adm_pair {T₁ T₂ : PTree} : adm (node [T₁, T₂]) ↔ adm T₁ ∧ adm T₂ := by
  simp [adm, admL]

lemma adm_cons_leaf {S₁ S₂ : PTree} {l : List PTree} :
    adm (node (leaf :: S₁ :: S₂ :: l)) ↔ adm (node (S₁ :: S₂ :: l)) := by
  simp [adm, admL, adm_leaf]

lemma adm_cons_D {D S₁ S₂ : PTree} {l : List PTree} :
    adm (node (D :: S₁ :: S₂ :: l)) ↔ adm D ∧ adm (node (S₁ :: S₂ :: l)) := by
  simp [adm, admL]

lemma Psi_pair (T₁ T₂ : PTree) : Psi (node [T₁, T₂]) =
    if isLeaf T₁ then (if isLeaf T₂ then U stick else DD stick T₂) else UD T₂ T₁ := by
  rw [Psi]

lemma Psi_long (T₁ T₂ T₃ : PTree) (l : List PTree) : Psi (node (T₁ :: T₂ :: T₃ :: l)) =
    if isLeaf T₁ then U (node (T₂ :: T₃ :: l)) else DD (node (T₂ :: T₃ :: l)) T₁ := by
  rw [Psi]

/-- `Ψ` maps `D` into `U ⊔ U × D ⊔ D × D`. -/
theorem Psi_mem (T : PTree) (hT : adm T) (hne : T ≠ leaf) : inCod (Psi T) := by
  rcases T with ⟨_ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l⟩⟩⟩⟩
  · exact absurd rfl hne
  · exact adm_leaf
  · rw [adm_pair] at hT
    rw [Psi_pair]
    cases h₁ : isLeaf T₁ <;> cases h₂ : isLeaf T₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, inCod]
    · exact ⟨hT.2, hT.1, ne_leaf_of_isLeaf h₁⟩
    · exact ⟨hT.2, hT.1, ne_leaf_of_isLeaf h₁⟩
    · exact ⟨adm_stick, by simp [stick, leaf], hT.2, ne_leaf_of_isLeaf h₂⟩
    · exact adm_stick
  · rw [Psi_long]
    cases h₁ : isLeaf T₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, inCod]
    · exact ⟨(adm_cons_D.1 hT).2, node_ne_leaf, (adm_cons_D.1 hT).1, ne_leaf_of_isLeaf h₁⟩
    · rw [eq_leaf h₁] at hT; exact adm_cons_leaf.1 hT

/-- `Φ` maps `U ⊔ U × D ⊔ D × D` into `D`. -/
theorem Phi_mem (x : Img) (hx : inCod x) : adm (Phi x) ∧ Phi x ≠ leaf := by
  cases x with
  | U S =>
      rcases S with ⟨_ | ⟨S₁, _ | ⟨S₂, l⟩⟩⟩
      · exact ⟨adm_stick, by simp [Phi, stick, leaf]⟩
      · exact ⟨adm_pair.2 ⟨adm_leaf, adm_leaf⟩, node_ne_leaf⟩
      · exact ⟨adm_cons_leaf.2 hx, node_ne_leaf⟩
  | UD S D => exact ⟨adm_pair.2 ⟨hx.2.1, hx.1⟩, node_ne_leaf⟩
  | DD D₁ D₂ =>
      rcases D₁ with ⟨_ | ⟨S₁, _ | ⟨S₂, l⟩⟩⟩
      · exact absurd rfl hx.2.1
      · exact ⟨adm_pair.2 ⟨adm_leaf, hx.2.2.1⟩, node_ne_leaf⟩
      · exact ⟨adm_cons_D.2 ⟨hx.2.2.1, hx.1⟩, node_ne_leaf⟩

/-- `Φ ∘ Ψ = id` on `D`. -/
theorem Phi_Psi (T : PTree) (hT : adm T) (hne : T ≠ leaf) : Phi (Psi T) = T := by
  rcases T with ⟨_ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l⟩⟩⟩⟩
  · exact absurd rfl hne
  · have : T₁ = leaf := hT.1 T₁ rfl
    subst this; rfl
  · rw [Psi_pair]
    cases h₁ : isLeaf T₁ <;> cases h₂ : isLeaf T₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
    · rfl
    · rw [eq_leaf h₁]; rfl
    · rw [eq_leaf h₁, eq_leaf h₂]; rfl
  · rw [Psi_long]
    cases h₁ : isLeaf T₁ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
    · rw [eq_leaf h₁]; rfl

/-- `Ψ ∘ Φ = id` on `U ⊔ U × D ⊔ D × D`. -/
theorem Psi_Phi (x : Img) (hx : inCod x) : Psi (Phi x) = x := by
  cases x with
  | U S =>
      rcases S with ⟨_ | ⟨S₁, _ | ⟨S₂, l⟩⟩⟩
      · rfl
      · have : S₁ = leaf := hx.1 S₁ rfl
        subst this; rfl
      · show Psi (node (leaf :: S₁ :: S₂ :: l)) = _
        rw [Psi_long]; rfl
  | UD S D =>
      show Psi (node [D, S]) = _
      rw [Psi_pair, isLeaf_false_of_ne hx.2.2]; rfl
  | DD D₁ D₂ =>
      rcases D₁ with ⟨_ | ⟨S₁, _ | ⟨S₂, l⟩⟩⟩
      · exact absurd rfl hx.2.1
      · have : S₁ = leaf := hx.1.1 S₁ rfl
        subst this
        show Psi (node [leaf, D₂]) = _
        rw [Psi_pair, isLeaf_false_of_ne hx.2.2.2]; rfl
      · show Psi (node (D₂ :: S₁ :: S₂ :: l)) = _
        rw [Psi_long, isLeaf_false_of_ne hx.2.2.2]; rfl

/-- `Ψ` preserves the number of vertices. -/
theorem size_Psi (T : PTree) (hT : adm T) (hne : T ≠ leaf) : imgSize (Psi T) = size T := by
  rcases T with ⟨_ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l⟩⟩⟩⟩
  · exact absurd rfl hne
  · have : T₁ = leaf := hT.1 T₁ rfl
    subst this; simp [Psi, imgSize, size, sizeL, leaf]
  · rw [Psi_pair]
    cases h₁ : isLeaf T₁ <;> cases h₂ : isLeaf T₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [imgSize, size, sizeL]; omega
    · simp only [imgSize, size, sizeL]; omega
    · rw [eq_leaf h₁]; simp only [imgSize, size, sizeL, stick, leaf]; omega
    · rw [eq_leaf h₁, eq_leaf h₂]; simp only [imgSize, size, sizeL, stick, leaf]
  · rw [Psi_long]
    cases h₁ : isLeaf T₁ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [imgSize, size, sizeL]; omega
    · rw [eq_leaf h₁]; simp only [imgSize, size, sizeL, leaf]

end PseudoInvolution.Schroeder
