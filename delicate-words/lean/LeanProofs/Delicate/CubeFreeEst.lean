/-
# The finite estimates behind the cube-free case, stated on words

Words are lists over `Bool`. `CEst` collects the finite facts used in the proof that every cube-free
word has another cube-free word close to it. They speak only about words; the automata that prove them
do not appear here.
-/
import Mathlib

namespace Delicate.Binary

open Finset

/-- Words over two letters. -/
abbrev Word := List Bool

/-- No cube of period at most `m`. -/
def Legal (m : ℕ) (w : Word) : Prop := ∀ u : Word, u ≠ [] → u.length ≤ m → ¬ (u ++ u ++ u) <:+: w

/-- No cube at all. -/
def CubeFree (w : Word) : Prop := ∀ u : Word, u ≠ [] → ¬ (u ++ u ++ u) <:+: w

theorem CubeFree.legal {w : Word} (h : CubeFree w) (m : ℕ) : Legal m w := fun u hu _ => h u hu

theorem CubeFree.infix {v w : Word} (h : CubeFree w) (hv : v <:+: w) : CubeFree v :=
  fun u hu hs => h u hu (hs.trans hv)

theorem Legal.infix {m : ℕ} {v w : Word} (h : Legal m w) (hv : v <:+: w) : Legal m v :=
  fun u hu hm hs => h u hu hm (hs.trans hv)

theorem CubeFree.reverse {w : Word} (h : CubeFree w) : CubeFree w.reverse := by
  intro u hu hs
  refine h u.reverse (by simpa using hu) ?_
  have := List.reverse_infix.2 hs
  simpa using this

theorem Legal.reverse {m : ℕ} {w : Word} (h : Legal m w) : Legal m w.reverse := by
  intro u hu hm hs
  refine h u.reverse (by simpa using hu) (by simpa using hm) ?_
  have := List.reverse_infix.2 hs
  simpa using this

theorem legal_reverse {m : ℕ} {w : Word} : Legal m w.reverse ↔ Legal m w :=
  ⟨fun h => by simpa using h.reverse, Legal.reverse⟩

/-- A cube of period `p` at position `s`. -/
def CubeAt (w : Word) (s p : ℕ) : Prop :=
  1 ≤ p ∧ s + 3 * p ≤ w.length ∧ ∀ k, s ≤ k → k < s + 2 * p → w[k]? = w[k + p]?

theorem CubeAt.infix {w : Word} {s p : ℕ} (h : CubeAt w s p) :
    ∃ u : Word, u ≠ [] ∧ u.length = p ∧ (u ++ u ++ u) <:+: w := by
  obtain ⟨hp, hs, hk⟩ := h
  have hl : ((w.drop s).take p).length = p := by simp; omega
  refine ⟨(w.drop s).take p, ?_, hl, ?_⟩
  · intro h0; rw [h0] at hl; simp at hl; omega
  · have e1 : (w.drop (s + p)).take p = (w.drop s).take p := by
      refine List.ext_getElem? fun k => ?_
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · rw [hk (s + k) (by omega) (by omega)]; congr 1; omega
      · rfl
    have e2 : (w.drop (s + p + p)).take p = (w.drop s).take p := by
      rw [← e1]
      refine List.ext_getElem? fun k => ?_
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · rw [hk (s + p + k) (by omega) (by omega)]; congr 1; omega
      · rfl
    have e3 : (w.drop s).take p ++ (w.drop s).take p ++ (w.drop s).take p =
        (w.drop s).take (p + p + p) := by
      rw [List.take_add, List.take_add, List.drop_drop, List.drop_drop, ← add_assoc, e1, e2]
    rw [e3]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem cubeAt_of_eq {w X u Y : Word} (hu : u ≠ []) (h : w = X ++ (u ++ u ++ u) ++ Y) :
    CubeAt w X.length u.length := by
  refine ⟨List.length_pos_iff.2 hu, by subst h; simp; omega, fun k h1 h2 => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  have e : w = X ++ (u ++ (u ++ (u ++ Y))) := by rw [h]; simp
  have e2 : (u ++ (u ++ (u ++ Y)))[m]? = (u ++ (u ++ (u ++ Y)))[m + u.length]? := by
    rw [List.getElem?_append_right (l₁ := u) (i := m + u.length) (by omega), Nat.add_sub_cancel]
    rcases lt_or_ge m u.length with c | c
    · rw [List.getElem?_append_left c, List.getElem?_append_left c]
    · rw [List.getElem?_append_right c, List.getElem?_append_right c,
        List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  rw [e, add_assoc, List.getElem?_append_right (l₁ := X) (i := X.length + m) (by omega),
    List.getElem?_append_right (l₁ := X) (i := X.length + (m + u.length)) (by omega),
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, e2]

theorem cubeFree_iff {w : Word} : CubeFree w ↔ ∀ s p, ¬ CubeAt w s p := by
  constructor
  · intro h s p hc
    obtain ⟨u, h1, -, h2⟩ := hc.infix
    exact h u h1 h2
  · rintro h u hu ⟨X, Y, hw⟩
    exact h _ _ (cubeAt_of_eq hu hw.symm)

theorem legal_iff {m : ℕ} {w : Word} : Legal m w ↔ ∀ s p, p ≤ m → ¬ CubeAt w s p := by
  constructor
  · intro h s p hp hc
    obtain ⟨u, h1, h3, h2⟩ := hc.infix
    exact h u h1 (h3 ▸ hp) h2
  · rintro h u hu hm ⟨X, Y, hw⟩
    exact h _ _ hm (cubeAt_of_eq hu hw.symm)

/-- All words of length `n`. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => univ.biUnion fun a : Bool => (words n).image (List.cons a)

@[simp] theorem mem_words {n : ℕ} {v : Word} : v ∈ words n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons a v => cases a <;> simp [words, ih]

/-- Upper bound for the growth rate. -/
def lam : ℚ := 145758 / 100000

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem one_le_lam : 1 ≤ lam := by norm_num [lam]

open Classical in
/-- Number of words of length `h` that continue `S` without a cube of period up to 13. -/
noncomputable def ext (S : Word) (h : ℕ) : ℕ := ((words h).filter fun x => Legal 13 (S ++ x)).card

open Classical in
/-- **The finite estimates.** `f S` measures how freely `S` can be continued, compared with the empty
word. `Good S` is a condition on a context that holds at enough places of every cube-free word. -/
structure CEst where
  f : Word → ℚ
  Good : Word → Prop
  f_nil : f [] = 1
  f_good : ∀ S, Good S → 15 / 100 ≤ f S
  upper : ∀ S h, S = [] ∨ Good S → 12 ≤ h → h ≤ 500 → (ext S h : ℚ) ≤ 3 * f S * lam ^ h
  upper_short : ∀ S h, S = [] ∨ Good S → h ≤ 500 → (ext S h : ℚ) ≤ 20 * f S * lam ^ h
  /-- Many words join two contexts. -/
  lower : ∀ S T g, S = [] ∨ Good S → T = [] ∨ Good T → 240 ≤ g → g ≤ 480 →
    277 / 100 * f S * f T * lam ^ g ≤
      (((words g).filter fun x => Legal 13 (S ++ x ++ T.reverse)).card : ℚ)
  /-- Few continuations of a good context meet a cube of period 14 to 23. -/
  middle : ∀ S, Good S →
    (((words 100).filter fun x => Legal 13 (S ++ x) ∧ ¬ Legal 23 (S ++ x)).card : ℚ) ≤
      3 / 100 * f S * lam ^ 100
  /-- Flipping a letter gives a good context at 45 of any 120 consecutive places. -/
  dense : ∀ (w : Word) (b : ℕ), CubeFree w → b + 120 ≤ w.length →
    45 ≤ ((Ico b (b + 120)).filter fun i => Good (w.take i ++ [!w.getD i false])).card

end Delicate.Binary
