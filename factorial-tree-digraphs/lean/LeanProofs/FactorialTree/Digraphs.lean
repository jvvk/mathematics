import Mathlib

/-!
# Paths-and-cycles digraphs: the two-case split by the new vertex

Digraphs with in- and out-degree at most one are partial injections `succ : α → Option α`. Their components are
directed paths and cycles, and the paths are counted by their starts (vertices of in-degree 0). The new vertex is
`none : Option α`.

* `insS`, `splitNotStart`: Case S of the note. Digraphs in which `none` is not a start are the pairs `(x, H)`:
  `x = none` makes `none` a loop, `x = some a` inserts `none` right after `a`.
* `insJ`, `splitStart`: Case J. Digraphs in which `none` is a start are `H` (the path is `none` alone) or `(y, H)` with
  `y` a start of `H` (the path goes on to `y`).
-/

set_option linter.unusedSectionVars false

namespace FactorialTree

open Finset

/-- Digraphs with in- and out-degree at most one, as partial injections. -/
def PInj (α : Type*) := {f : α → Option α // ∀ a b c, f a = some c → f b = some c → a = b}

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable instance : Fintype (PInj α) := by unfold PInj; classical infer_instance

/-- `v` starts a path: nothing points to it. -/
def IsStart (f : PInj α) (v : α) : Prop := ∀ u, f.1 u ≠ some v

noncomputable instance (f : PInj α) : DecidablePred (IsStart f) := Classical.decPred _

/-- The number of path components. -/
noncomputable def nStarts (f : PInj α) : ℕ := (univ.filter (IsStart f)).card

lemma nStarts_eq_sum (f : PInj α) : nStarts f = ∑ v, if IsStart f v then 1 else 0 := by
  rw [nStarts, Finset.card_filter]

/-! ## Transport along a bijection of vertex sets -/

/-- Relabel a digraph along `e`. -/
def PInj.map (e : α ≃ β) (f : PInj α) : PInj β :=
  ⟨fun b => (f.1 (e.symm b)).map e, by
    intro a b c ha hb
    obtain ⟨c1, h1, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨c2, h2, hc⟩ := Option.map_eq_some_iff.mp hb
    have : c2 = c1 := e.injective hc
    subst this
    exact e.symm.injective (f.2 _ _ _ h1 h2)⟩

lemma PInj.map_apply (e : α ≃ β) (f : PInj α) (a : α) : (f.map e).1 (e a) = (f.1 a).map e := by
  simp [PInj.map]

/-- Relabelling is a bijection of digraphs. -/
def PInj.congr (e : α ≃ β) : PInj α ≃ PInj β where
  toFun := PInj.map e
  invFun := PInj.map e.symm
  left_inv f := Subtype.ext <| funext fun a => by simp [PInj.map, Option.map_map, Function.comp_def]
  right_inv f := Subtype.ext <| funext fun a => by simp [PInj.map, Option.map_map, Function.comp_def]

lemma isStart_map (e : α ≃ β) (f : PInj α) (a : α) : IsStart (f.map e) (e a) ↔ IsStart f a := by
  constructor
  · intro h u hu
    apply h (e u)
    rw [PInj.map_apply, hu]; rfl
  · intro h u hu
    simp only [PInj.map, Option.map_eq_some_iff] at hu
    obtain ⟨c, hc, hce⟩ := hu
    exact h _ (by rw [hc, e.injective hce])

lemma nStarts_map (e : α ≃ β) (f : PInj α) : nStarts (f.map e) = nStarts f := by
  rw [nStarts_eq_sum, nStarts_eq_sum]
  exact (Fintype.sum_equiv e _ _ (fun a => by simp only [isStart_map])).symm

/-! ## Case S: the new vertex is not a path start -/

/-- The successor function of `H` with `none` inserted: as a loop (`x = none`) or right after `x = some a`. -/
def insSFun (x : Option α) (H : PInj α) : Option α → Option (Option α)
  | none => x.elim (some none) fun a => (H.1 a).map some
  | some b => if x = some b then some none else (H.1 b).map some

lemma insSFun_eq_some_none (x : Option α) (H : PInj α) (u : Option α) :
    insSFun x H u = some none ↔ u = x := by
  rcases u with _ | b <;> rcases x with _ | a <;> simp [insSFun, eq_comm]

lemma insSFun_eq_some_some (x : Option α) (H : PInj α) (u : Option α) (c : α) :
    insSFun x H u = some (some c) ↔ ∃ b, H.1 b = some c ∧ u = (if x = some b then none else some b) := by
  rcases u with _ | u
  · rcases x with _ | a
    · simp [insSFun]
    · simp only [insSFun, Option.elim_some, Option.map_eq_some_iff, Option.some.injEq]
      constructor
      · rintro ⟨d, hd, rfl⟩; exact ⟨a, hd, by simp⟩
      · rintro ⟨b, hb, hu⟩
        split_ifs at hu <;> simp_all
  · simp only [insSFun]
    split_ifs with hx
    · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_exists, not_and]
      intro b _ hu
      split_ifs at hu <;> simp_all
    · simp only [Option.map_eq_some_iff, Option.some.injEq]
      constructor
      · rintro ⟨d, hd, rfl⟩; exact ⟨u, hd, by simp [hx]⟩
      · rintro ⟨b, hb, hu⟩
        split_ifs at hu <;> simp_all

/-- Insert `none` into `H`: as a loop (`x = none`) or right after `x = some a`. -/
def insS (x : Option α) (H : PInj α) : PInj (Option α) :=
  ⟨insSFun x H, by
    intro u v c hu hv
    rcases c with _ | c
    · rw [insSFun_eq_some_none] at hu hv; rw [hu, hv]
    · rw [insSFun_eq_some_some] at hu hv
      obtain ⟨b, hb, rfl⟩ := hu
      obtain ⟨b', hb', rfl⟩ := hv
      rw [H.2 _ _ _ hb hb']⟩

lemma insS_notStart (x : Option α) (H : PInj α) : ¬ IsStart (insS x H) none :=
  fun h => h x ((insSFun_eq_some_none x H x).2 rfl)

@[simp] lemma join_map_some' (o : Option α) : (o.map some).join = o := by cases o <;> rfl

lemma join_map_some (o : Option (Option α)) (h : o ≠ some none) : (o.join).map some = o := by
  rcases o with _ | _ | c <;> simp_all

/-- The vertex of `G` that the removal of `none` reads `H a` from: `none` itself when `none` follows `a`. -/
def src (x : Option α) (a : α) : Option α := if x = some a then none else some a

lemma join_insSFun_src (x : Option α) (H : PInj α) (a : α) : (insSFun x H (src x a)).join = H.1 a := by
  unfold src
  split_ifs with h
  · subst h; simp [insSFun]
  · simp [insSFun, h]

/-- Case S is a bijection: `(x, H) ↦ insS x H` onto the digraphs in which `none` is not a start. -/
lemma insS_bijective :
    Function.Bijective (fun p : Option α × PInj α => (⟨insS p.1 p.2, insS_notStart p.1 p.2⟩ :
      {f : PInj (Option α) // ¬ IsStart f none})) := by
  constructor
  · rintro ⟨x, H⟩ ⟨x', H'⟩ h
    have hf : insSFun x H = insSFun x' H' := congrArg (fun f : {f : PInj (Option α) // _} => f.1.1) h
    have hx : x = x' := by
      have := (insSFun_eq_some_none x' H' x).1 (by rw [← hf]; exact (insSFun_eq_some_none x H x).2 rfl)
      exact this
    subst hx
    refine Prod.ext rfl (Subtype.ext (funext fun a => ?_))
    rw [← join_insSFun_src x H a, ← join_insSFun_src x H' a, hf]
  · rintro ⟨f, hf⟩
    simp only [IsStart, not_forall, not_not] at hf
    obtain ⟨x, hx⟩ := hf
    have hsrc : ∀ a b, f.1 (src x a) = f.1 (src x b) → (f.1 (src x a)).isSome → a = b := by
      intro a b hab hs
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      have := f.2 _ _ _ hc (hab ▸ hc)
      unfold src at this
      split_ifs at this <;> simp_all
    let H : PInj α := ⟨fun a => (f.1 (src x a)).join, by
      intro a b c ha hb
      apply hsrc a b
      · rw [Option.join_eq_some_iff] at ha hb; rw [ha, hb]
      · rw [Option.join_eq_some_iff] at ha; rw [ha]; rfl⟩
    have notnone : ∀ v, v ≠ x → f.1 v ≠ some none := fun v hv h => hv (f.2 _ _ _ h hx)
    refine ⟨(x, H), Subtype.ext (Subtype.ext (funext fun v => ?_))⟩
    show insSFun x H v = f.1 v
    rcases v with _ | b
    · rcases x with _ | a
      · simp [insSFun, hx]
      · simp only [insSFun, Option.elim_some, H, src]
        exact join_map_some _ (notnone none (by simp))
    · simp only [insSFun]
      split_ifs with hb
      · rw [← hb, hx]
      · simp only [H, src, if_neg hb]
        exact join_map_some _ (notnone (some b) (Ne.symm hb))

/-! ## Case J: the new vertex starts a path -/

/-- `none` followed by `y` (`y = none`: `none` is a path by itself), then `H`. -/
def insJFun (y : Option α) (H : PInj α) : Option α → Option (Option α)
  | none => y.map some
  | some a => (H.1 a).map some

/-- The digraphs of Case J: `H`, with `y` a start of `H` whenever `y = some b`. -/
abbrev JData (α : Type*) [Fintype α] [DecidableEq α] := {p : Option α × PInj α // ∀ b, p.1 = some b → IsStart p.2 b}


def insJ (p : JData α) : PInj (Option α) :=
  ⟨insJFun p.1.1 p.1.2, by
    obtain ⟨⟨y, H⟩, hy⟩ := p
    intro u v c hu hv
    rcases u with _ | u <;> rcases v with _ | v <;>
      simp only [insJFun, Option.map_eq_some_iff] at hu hv
    · rfl
    · obtain ⟨b, hb, rfl⟩ := hu; obtain ⟨d, hd, hdb⟩ := hv; cases hdb
      exact absurd hd (hy b hb v)
    · obtain ⟨b, hb, rfl⟩ := hv; obtain ⟨d, hd, hdb⟩ := hu; cases hdb
      exact absurd hd (hy b hb u)
    · obtain ⟨b, hb, rfl⟩ := hu; obtain ⟨d, hd, hdb⟩ := hv; cases hdb
      rw [H.2 _ _ _ hb hd]⟩

lemma insJ_isStart (p : JData α) : IsStart (insJ p) none := by
  intro u hu
  rcases u with _ | u <;> simp [insJ, insJFun] at hu

/-- Case J is a bijection onto the digraphs in which `none` is a start. -/
lemma insJ_bijective :
    Function.Bijective (fun p : JData α => (⟨insJ p, insJ_isStart p⟩ : {f : PInj (Option α) // IsStart f none})) := by
  constructor
  · rintro ⟨⟨y, H⟩, hy⟩ ⟨⟨y', H'⟩, hy'⟩ h
    have hf : insJFun y H = insJFun y' H' := congrArg (fun f : {f : PInj (Option α) // _} => f.1.1) h
    have h1 : y = y' := Option.map_injective (Option.some_injective _) (congrFun hf none)
    have h2 : H = H' := Subtype.ext (funext fun a =>
      Option.map_injective (Option.some_injective _) (congrFun hf (some a)))
    subst h1; subst h2; rfl
  · rintro ⟨f, hf⟩
    have hne : ∀ v, f.1 v ≠ some none := hf
    let H : PInj α := ⟨fun a => (f.1 (some a)).join, by
      intro a b c ha hb
      rw [Option.join_eq_some_iff] at ha hb
      exact Option.some_injective _ (f.2 _ _ _ ha hb)⟩
    refine ⟨⟨((f.1 none).join, H), ?_⟩, ?_⟩
    · intro b hb a ha
      rw [Option.join_eq_some_iff] at hb
      have : f.1 (some a) = some (some b) := by rw [← Option.join_eq_some_iff]; exact ha
      exact absurd (f.2 _ _ _ hb this) (by simp)
    · refine Subtype.ext (Subtype.ext (funext fun v => ?_))
      show insJFun _ H v = f.1 v
      rcases v with _ | a
      · exact join_map_some _ (hne none)
      · exact join_map_some _ (hne (some a))

end FactorialTree
