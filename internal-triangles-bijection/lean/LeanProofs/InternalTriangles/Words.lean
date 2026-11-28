import Mathlib

/-!
# Words in U and D: Dyck words, bridges and first passages

The word side of the bijection for Stanley, *Catalan Numbers*, Problem A5(b) (note: stanley-cat-a5-internal-triangles,
`PROOF.md`, Section 2). Everything rests on one parser, `cut h w`, which reads `w` from height `h` and stops at the
first `D` that would take it below height 0, returning the part before that `D` and the part after it.

* `dyck` / `undyck`: binary trees and Dyck words (`dyck (node l r) = U dyck(l) D dyck(r)`), mutually inverse.
* Lemma 5 (`bridge`, `parseBridge`): a word with as many `U` as `D` is a unique sequence of excursions,
  `U dyck(S) D` above the axis and `D bar(dyck(S)) U` below it.
* Lemma 6 (`enc`, `dec`): a word with `k` more `D` than `U` is uniquely `P_1 D P_2 D ⋯ P_k D B` with `P_i` Dyck
  words and `B` a bridge. This is the first-passage form; the note states the mirror image (last passages,
  `B D E_1 ⋯ D E_k`). Both are bijections onto the same set.
-/

set_option linter.unusedSectionVars false

namespace InternalTriangles

open DyckStep BinaryTree

abbrev Word := List DyckStep

/-! ## Heights -/

/-- Started at height `h`, the word never goes below 0. -/
def Above (h : ℕ) (w : Word) : Prop := ∀ i, (w.take i).count D ≤ (w.take i).count U + h

def IsDyck (w : Word) : Prop := Above 0 w ∧ w.count U = w.count D

lemma above_nil (h : ℕ) : Above h [] := fun i => by simp

lemma above_cons_U (h : ℕ) (w : Word) : Above h (U :: w) ↔ Above (h + 1) w := by
  constructor
  · intro H i; have := H (i + 1); simp [List.count_cons] at this; omega
  · intro H i; cases i with
    | zero => simp
    | succ i => have := H i; simp [List.count_cons]; omega

lemma above_cons_D (h : ℕ) (w : Word) : Above h (D :: w) ↔ 1 ≤ h ∧ Above (h - 1) w := by
  constructor
  · intro H
    have h1 := H 1; simp at h1
    refine ⟨by omega, fun i => ?_⟩
    have := H (i + 1); simp [List.count_cons] at this; omega
  · rintro ⟨h1, H⟩ i; cases i with
    | zero => simp
    | succ i => have := H i; simp [List.count_cons]; omega

lemma above_mono {h h' : ℕ} (hh : h ≤ h') {w : Word} (H : Above h w) : Above h' w :=
  fun i => (H i).trans (by omega)

lemma above_le (h : ℕ) (w : Word) (H : Above h w) : w.count D ≤ w.count U + h := by
  have := H w.length; rwa [List.take_length] at this

lemma above_append (h : ℕ) (p q : Word) (H : Above h p) :
    Above h (p ++ q) ↔ Above (h + p.count U - p.count D) q := by
  induction p generalizing h with
  | nil => simp
  | cons s p ih =>
      cases s with
      | U =>
          rw [above_cons_U] at H
          rw [List.cons_append, above_cons_U, ih _ H]
          simp only [List.count_cons]
          apply iff_of_eq; congr 1; simp; omega
      | D =>
          rw [above_cons_D] at H
          rw [List.cons_append, above_cons_D, ih _ H.2]
          simp only [H.1, true_and, List.count_cons]
          have := above_le _ _ H.2
          have := H.1
          apply iff_of_eq; congr 1; simp; omega

/-! ## The parser -/

/-- Read from height `h` up to the first `D` that would go below 0; return the parts before and after it. -/
def cut : ℕ → Word → Word × Word
  | _, [] => ([], [])
  | h, U :: w => ((U :: (cut (h + 1) w).1), (cut (h + 1) w).2)
  | 0, D :: w => ([], w)
  | h + 1, D :: w => ((D :: (cut h w).1), (cut h w).2)

lemma cut_length (h : ℕ) (w : Word) : (cut h w).1.length + (cut h w).2.length < w.length + 1 := by
  induction w generalizing h with
  | nil => simp [cut]
  | cons s w ih =>
      cases s with
      | U => have := ih (h + 1); simp [cut]; omega
      | D => cases h with
        | zero => simp [cut]
        | succ h => have := ih h; simp [cut]; omega

/-- Reading a word that stays at or above 0 passes over it. -/
lemma cut_append (h : ℕ) (p r : Word) (H : Above h p) :
    cut h (p ++ r) = (p ++ (cut (h + p.count U - p.count D) r).1, (cut (h + p.count U - p.count D) r).2) := by
  induction p generalizing h with
  | nil => simp
  | cons s p ih =>
      cases s with
      | U =>
          rw [above_cons_U] at H
          simp only [List.cons_append, cut, ih _ H]
          have e : h + 1 + p.count U - p.count D = h + (U :: p).count U - (U :: p).count D := by simp; omega
          rw [e]
      | D =>
          rw [above_cons_D] at H
          obtain ⟨h1, H⟩ := H
          obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
          simp only [List.cons_append, cut, Nat.add_sub_cancel] at H ⊢
          rw [ih _ H]
          have := above_le _ _ H
          have e : h + p.count U - p.count D = h + 1 + (D :: p).count U - (D :: p).count D := by simp; omega
          rw [e]

lemma cut_dyck (P r : Word) (hP : IsDyck P) : cut 0 (P ++ D :: r) = (P, r) := by
  rw [cut_append 0 P _ hP.1, hP.2]; simp [cut]

/-- If the word ends below 0, the parser finds the first passage. -/
lemma cut_spec (h : ℕ) (w : Word) (hw : w.count U + h < w.count D) :
    (cut h w).1 ++ D :: (cut h w).2 = w ∧ Above h (cut h w).1 ∧
      (cut h w).1.count U + h = (cut h w).1.count D := by
  induction w generalizing h with
  | nil => simp at hw
  | cons s w ih =>
      cases s with
      | U =>
          simp only [List.count_cons] at hw
          obtain ⟨e, ha, hc⟩ := ih (h + 1) (by simp at hw; omega)
          refine ⟨by simp [cut, e], by simpa [cut, above_cons_U] using ha, ?_⟩
          simp [cut, List.count_cons]; omega
      | D =>
          cases h with
          | zero => exact ⟨by simp [cut], by simp [cut, above_nil], by simp [cut]⟩
          | succ h =>
              simp only [List.count_cons] at hw
              obtain ⟨e, ha, hc⟩ := ih h (by simp at hw; omega)
              refine ⟨by simp [cut, e], ?_, ?_⟩
              · simp only [cut]; rw [above_cons_D]; exact ⟨by omega, by simpa using ha⟩
              · simp [cut, List.count_cons]; omega

/-! ## Dyck words and binary trees -/

def dyck : BinaryTree Unit → Word
  | nil => []
  | node _ l r => U :: (dyck l ++ D :: dyck r)

lemma isDyck_dyck : ∀ t, IsDyck (dyck t)
  | nil => ⟨above_nil 0, rfl⟩
  | node _ l r => by
      obtain ⟨hl1, hl2⟩ := isDyck_dyck l
      obtain ⟨hr1, hr2⟩ := isDyck_dyck r
      refine ⟨?_, ?_⟩
      · rw [dyck, above_cons_U, above_append _ _ _ (above_mono (by omega) hl1), hl2]
        simpa [above_cons_D] using hr1
      · simp [dyck, hl2, hr2]; omega

lemma count_U_dyck : ∀ t : BinaryTree Unit, (dyck t).count U = t.numNodes
  | nil => rfl
  | node _ l r => by simp [dyck, count_U_dyck l, count_U_dyck r, numNodes]

def undyck : Word → BinaryTree Unit
  | [] => nil
  | U :: w => node () (undyck (cut 0 w).1) (undyck (cut 0 w).2)
  | D :: _ => nil
  termination_by w => w.length
  decreasing_by all_goals (have := cut_length 0 w; simp; omega)

lemma undyck_dyck : ∀ t, undyck (dyck t) = t
  | nil => by simp [dyck, undyck]
  | node _ l r => by
      rw [dyck, undyck, cut_dyck _ _ (isDyck_dyck l), undyck_dyck l, undyck_dyck r]

lemma dyck_undyck (w : Word) (hw : IsDyck w) : dyck (undyck w) = w := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      rcases w with _ | ⟨s, w⟩
      · simp [undyck, dyck]
      · cases s with
        | D => exact absurd hw.1 (by rw [above_cons_D]; simp)
        | U =>
            have hc : w.count U + 0 < w.count D := by
              have := hw.2; simp [List.count_cons] at this; omega
            obtain ⟨e, ha, hca⟩ := cut_spec 0 w hc
            have hl := cut_length 0 w
            set a := (cut 0 w).1; set b := (cut 0 w).2
            have hA : IsDyck a := ⟨ha, by omega⟩
            have hB : IsDyck b := by
              have h1 := hw.1
              rw [above_cons_U, ← e, above_append _ _ _ (above_mono (by omega) ha), above_cons_D] at h1
              refine ⟨by simpa [← hca] using h1.2, ?_⟩
              have := hw.2; rw [← e] at this; simp [List.count_cons] at this; omega
            rw [undyck, dyck, ih a.length (by simp at h; omega) a hA rfl,
              ih b.length (by simp at h; omega) b hB rfl, e]

/-! ## Reflection -/

def flip : DyckStep → DyckStep
  | U => D
  | D => U

def bar (w : Word) : Word := w.map flip

@[simp] lemma bar_nil : bar [] = [] := rfl
@[simp] lemma bar_cons (s : DyckStep) (w : Word) : bar (s :: w) = flip s :: bar w := rfl
@[simp] lemma bar_append (p q : Word) : bar (p ++ q) = bar p ++ bar q := List.map_append ..
@[simp] lemma bar_bar (w : Word) : bar (bar w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [flip, ih]
@[simp] lemma length_bar (w : Word) : (bar w).length = w.length := List.length_map ..
lemma count_U_bar (w : Word) : (bar w).count U = w.count D := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [flip, List.count_cons, ih]
lemma count_D_bar (w : Word) : (bar w).count D = w.count U := by
  simpa using (count_U_bar (bar w)).symm

/-! ## Lemma 5: bridges are sequences of excursions -/

/-- An excursion: `true` above the axis, `false` below. -/
def exc : Bool × BinaryTree Unit → Word
  | (true, S) => U :: (dyck S ++ [D])
  | (false, S) => D :: (bar (dyck S) ++ [U])

def bridge (l : List (Bool × BinaryTree Unit)) : Word := l.flatMap exc

def parseBridge : Word → List (Bool × BinaryTree Unit)
  | [] => []
  | U :: w => (true, undyck (cut 0 w).1) :: parseBridge (cut 0 w).2
  | D :: w => (false, undyck (cut 0 (bar w)).1) :: parseBridge (bar (cut 0 (bar w)).2)
  termination_by w => w.length
  decreasing_by
    · have := cut_length 0 w; simp; omega
    · have := cut_length 0 (bar w); simp at this ⊢; omega

lemma parseBridge_bridge (l : List (Bool × BinaryTree Unit)) : parseBridge (bridge l) = l := by
  induction l with
  | nil => simp [bridge, parseBridge]
  | cons x l ih =>
      obtain ⟨b, S⟩ := x
      cases b with
      | true =>
          have : bridge ((true, S) :: l) = U :: (dyck S ++ D :: bridge l) := by simp [bridge, exc]
          rw [this, parseBridge, cut_dyck _ _ (isDyck_dyck S), undyck_dyck, ih]
      | false =>
          have : bridge ((false, S) :: l) = D :: (bar (dyck S ++ D :: bar (bridge l))) := by
            simp [bridge, exc, flip]
          rw [this, parseBridge, bar_bar, cut_dyck _ _ (isDyck_dyck S), undyck_dyck, bar_bar, ih]

lemma bridge_parseBridge (w : Word) (hw : w.count U = w.count D) : bridge (parseBridge w) = w := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      rcases w with _ | ⟨s, w⟩
      · simp [parseBridge, bridge]
      · cases s with
        | U =>
            have hc : w.count U + 0 < w.count D := by simp [List.count_cons] at hw; omega
            obtain ⟨e, ha, hca⟩ := cut_spec 0 w hc
            have hl := cut_length 0 w
            rw [parseBridge]
            have hb : (cut 0 w).2.count U = (cut 0 w).2.count D := by
              have := hw; rw [← e] at this; simp [List.count_cons] at this; omega
            have := ih _ (by simp at h; omega) (cut 0 w).2 hb rfl
            simp only [bridge, List.flatMap_cons, exc] at this ⊢
            rw [this, dyck_undyck _ ⟨ha, by omega⟩]
            conv_rhs => rw [← e]
            simp
        | D =>
            have hc : (bar w).count U + 0 < (bar w).count D := by
              rw [count_U_bar, count_D_bar]; simp [List.count_cons] at hw; omega
            obtain ⟨e, ha, hca⟩ := cut_spec 0 (bar w) hc
            have hl := cut_length 0 (bar w)
            rw [parseBridge]
            have hb : (bar (cut 0 (bar w)).2).count U = (bar (cut 0 (bar w)).2).count D := by
              rw [count_U_bar, count_D_bar]
              have := congrArg (fun x => x.count U) e; have h2 := congrArg (fun x => x.count D) e
              simp only [List.count_append, List.count_cons, count_U_bar, count_D_bar] at this h2
              simp [List.count_cons] at hw; simp at this h2; omega
            have := ih _ (by simp at h hl ⊢; omega) _ hb rfl
            simp only [bridge, List.flatMap_cons, exc] at this ⊢
            rw [this, dyck_undyck _ ⟨ha, by omega⟩]
            have e' := congrArg bar e
            rw [bar_bar] at e'
            conv_rhs => rw [← e']
            simp [flip]

lemma count_bridge (l : List (Bool × BinaryTree Unit)) :
    (bridge l).count U = (l.map fun x => x.2.numNodes + 1).sum ∧
      (bridge l).count D = (l.map fun x => x.2.numNodes + 1).sum := by
  induction l with
  | nil => simp [bridge]
  | cons x l ih =>
      obtain ⟨b, S⟩ := x
      have hS := count_U_dyck S
      have hS' := (isDyck_dyck S).2
      simp only [bridge, List.flatMap_cons] at ih ⊢
      cases b <;> simp [exc, List.count_cons, count_U_bar, count_D_bar, ih.1, ih.2, flip] <;> omega

/-! ## Lemma 6 (first-passage form) -/

/-- `P_1 D P_2 D ⋯ P_k D B`, with `P_i = dyck(t_i)`. -/
def enc : List (BinaryTree Unit) → Word → Word
  | [], B => B
  | t :: ts, B => dyck t ++ D :: enc ts B

def dec : ℕ → Word → List (BinaryTree Unit) × Word
  | 0, w => ([], w)
  | k + 1, w => (undyck (cut 0 w).1 :: (dec k (cut 0 w).2).1, (dec k (cut 0 w).2).2)

lemma dec_enc (ts : List (BinaryTree Unit)) (B : Word) : dec ts.length (enc ts B) = (ts, B) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.length_cons, enc, dec, cut_dyck _ _ (isDyck_dyck t), undyck_dyck, ih]

lemma enc_dec (k : ℕ) (w : Word) (hw : w.count D = w.count U + k) :
    enc (dec k w).1 (dec k w).2 = w ∧ (dec k w).1.length = k ∧ (dec k w).2.count U = (dec k w).2.count D := by
  induction k generalizing w with
  | zero => simp [dec, enc]; omega
  | succ k ih =>
      obtain ⟨e, ha, hca⟩ := cut_spec 0 w (by omega)
      have hb : (cut 0 w).2.count D = (cut 0 w).2.count U + k := by
        have := hw; rw [← e] at this; simp [List.count_cons] at this; omega
      obtain ⟨e2, l2, c2⟩ := ih _ hb
      refine ⟨?_, by simp [dec, l2], by simpa [dec] using c2⟩
      simp only [dec, enc, e2, dyck_undyck _ ⟨ha, by omega⟩, e]

lemma count_enc (ts : List (BinaryTree Unit)) (B : Word) :
    (enc ts B).count U = (ts.map numNodes).sum + B.count U ∧
      (enc ts B).count D = (ts.map numNodes).sum + ts.length + B.count D := by
  induction ts with
  | nil => simp [enc]
  | cons t ts ih =>
      have h1 := count_U_dyck t; have h2 := (isDyck_dyck t).2
      simp [enc, List.count_cons, ih.1, ih.2]; omega

end InternalTriangles
