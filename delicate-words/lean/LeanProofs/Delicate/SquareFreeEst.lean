/-
# The finite estimates behind the square-free case, stated on words

Words are lists over `Fin 3`. `Est` collects the finite facts used in the proof that every long
square-free word has another square-free word close to it. They speak only about words; the
automata that prove them do not appear here. The rest of this file derives the counting lemmas
that follow from `Est` alone.
-/
import Mathlib

namespace Delicate.Ternary

open Finset

/-- Words over three letters. -/
abbrev Word := List (Fin 3)

/-- No square of period at most `d`. -/
def Legal (d : ℕ) (w : Word) : Prop := ∀ u : Word, u ≠ [] → u.length ≤ d → ¬ (u ++ u) <:+: w

/-- No square at all. -/
def SquareFree (w : Word) : Prop := ∀ u : Word, u ≠ [] → ¬ (u ++ u) <:+: w

theorem SquareFree.legal {w : Word} (h : SquareFree w) (d : ℕ) : Legal d w := fun u hu _ => h u hu

theorem Legal.infix {d : ℕ} {v w : Word} (h : Legal d w) (hv : v <:+: w) : Legal d v :=
  fun u hu hd hs => h u hu hd (hs.trans hv)

theorem Legal.reverse {d : ℕ} {w : Word} (h : Legal d w) : Legal d w.reverse := by
  intro u hu hd hs
  refine h u.reverse (by simpa using hu) (by simpa using hd) ?_
  have := List.reverse_infix.2 hs
  simpa using this

theorem legal_reverse {d : ℕ} {w : Word} : Legal d w.reverse ↔ Legal d w :=
  ⟨fun h => by simpa using h.reverse, Legal.reverse⟩

theorem SquareFree.reverse {w : Word} (h : SquareFree w) : SquareFree w.reverse := by
  intro u hu hs
  refine h u.reverse (by simpa using hu) ?_
  have := List.reverse_infix.2 hs
  simpa using this

/-- All words of length `n`. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => univ.biUnion fun a : Fin 3 => (words n).image (List.cons a)

@[simp] theorem mem_words {n : ℕ} {v : Word} : v ∈ words n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons a v => simp [words, ih]

/-- A minimal square: `u ++ u` is a square whose proper factors contain none. -/
def MinSq (u : Word) : Prop :=
  u ≠ [] ∧ ∀ v : Word, v ≠ [] → v.length < u.length → ¬ (v ++ v) <:+: (u ++ u)

/-- The growth constant. -/
def H : ℚ := 1301939 / 1000000

theorem H_pos : 0 < H := by norm_num [H]
theorem one_le_H : 1 ≤ H := by norm_num [H]

open Classical in
/-- The words `v` of length `j` for which `w ++ v ++ z.reverse` has no square of period up to 24. -/
noncomputable def bridges (w z : Word) (j : ℕ) : Finset Word :=
  (words j).filter fun v => Legal 24 (w ++ v ++ z.reverse)

open Classical in
/-- The continuations `v` of `w` of length `j` along which the weight stays positive. -/
noncomputable def paths (h : Word → ℚ) (w : Word) (j : ℕ) : Finset Word :=
  (words j).filter fun v => ∀ k ≤ j, 0 < h (w ++ v.take k)

open Classical in
/-- **The finite estimates.** `h` is the weight of a word, `q w c` the score for replacing the letter
`c` that follows `w` by `alt w c`. -/
structure Est where
  h : Word → ℚ
  q : Word → Fin 3 → ℚ
  alt : Word → Fin 3 → Fin 3
  h_nonneg : ∀ w, 0 ≤ h w
  h_le_one : ∀ w, h w ≤ 1
  h_low : ∀ w, 0 < h w → 118 / 1000 ≤ h w
  /-- Weights grow by at most `H` in one step. -/
  step : ∀ w, 0 < h w → ∑ c, h (w ++ [c]) ≤ H * h w
  /-- A legal word with 100 letters on both sides of a place has positive weight there. -/
  live : ∀ w v, Legal 24 (w ++ v) → 100 ≤ w.length → 100 ≤ v.length → 0 < h w
  /-- The weight depends only on the last 47 letters. -/
  local47 : ∀ w w' s : Word, Legal 24 w → Legal 24 w' → 47 ≤ s.length → s <:+ w → s <:+ w' →
    h w = h w'
  bridge_low : ∀ w z, 0 < h w → 0 < h z →
    221 / 1000 * H ^ 100 * h w * h z ≤ ((bridges w z 100).card : ℚ)
  bridge_high : ∀ w z j, 0 < h w → 0 < h z → 100 ≤ j →
    ((bridges w z j).card : ℚ) ≤ 225 / 1000 * H ^ j * h w * h z
  /-- Minimal squares of periods 25 to 46. -/
  sq_live : ∀ u, MinSq u → 25 ≤ u.length → u.length ≤ 46 →
    0 < h (u ++ u) ∧ 0 < h (u ++ u).reverse
  sq_sum : ∑ p ∈ Icc (25 : ℕ) 46, ((99 + 2 * p : ℕ) : ℚ) *
    (∑ u ∈ (words p).filter MinSq, h (u ++ u) * h (u ++ u).reverse) / H ^ (2 * p) < 4 / 10
  /-- A positive score is a real alternative with many continuations free of squares of period up to 46. -/
  score : ∀ w c, 42 / 100 < q w c → alt w c ≠ c ∧ 0 < h (w ++ [alt w c]) ∧
    ∀ j ≤ 491, q w c * H ^ j * h (w ++ [alt w c]) ≤
      ∑ v ∈ (paths h (w ++ [alt w c]) j).filter (fun v => Legal 46 (w ++ [alt w c] ++ v)),
        h (w ++ [alt w c] ++ v)
  /-- Scores are large on average along every word. -/
  walk : ∀ (x : Word) (i₀ : ℕ), Legal 46 x → 100 ≤ i₀ → i₀ + 400 ≤ x.length →
    35 ≤ ∑ i ∈ range 300, max (q (x.take (i₀ + i)) (x.getD (i₀ + i) 0) - 42 / 100) 0

theorem sum_words_succ {n : ℕ} {f : Word → ℚ} :
    ∑ v ∈ words (n + 1), f v = ∑ a : Fin 3, ∑ v ∈ words n, f (a :: v) := by
  rw [words, sum_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_image (by intro x _ y _ h; simpa using h)]
  · intro a _ b _ hab
    simp only [Function.onFun, disjoint_left, mem_image, not_exists, not_and]
    rintro _ ⟨v, _, rfl⟩ v' _ h
    exact hab (by simpa using (List.cons.inj h).1.symm)

namespace Est
variable (E : Est)

/-- Total weight of the continuations of length `j`. -/
theorem mass_le (j : ℕ) : ∀ w, 0 < E.h w → ∑ v ∈ paths E.h w j, E.h (w ++ v) ≤ H ^ j * E.h w := by
  classical
  induction j with
  | zero => intro w hw; simp [paths, words, hw]
  | succ j ih =>
    intro w hw
    have key : ∀ a : Fin 3, ∑ v ∈ words j,
        (if ∀ k ≤ j + 1, 0 < E.h (w ++ (a :: v).take k) then E.h (w ++ a :: v) else 0) ≤
        H ^ j * E.h (w ++ [a]) := by
      intro a
      by_cases ha : 0 < E.h (w ++ [a])
      · refine le_trans (le_of_eq ?_) (ih (w ++ [a]) ha)
        rw [paths, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        have : (∀ k ≤ j + 1, 0 < E.h (w ++ (a :: v).take k)) ↔
            ∀ k ≤ j, 0 < E.h (w ++ [a] ++ v.take k) := by
          constructor
          · intro h k hk; simpa using h (k + 1) (by omega)
          · intro h k hk
            cases k with
            | zero => simpa using hw
            | succ k => simpa using h k (by omega)
        simp only [this, List.append_assoc, List.singleton_append]
      · rw [sum_eq_zero]
        · exact mul_nonneg (pow_nonneg H_pos.le _) (E.h_nonneg _)
        · intro v _
          rw [ite_eq_right]
          intro h
          exact ha (by simpa using h 1 (by omega))
    calc _ = ∑ a : Fin 3, ∑ v ∈ words j,
        (if ∀ k ≤ j + 1, 0 < E.h (w ++ (a :: v).take k) then E.h (w ++ a :: v) else 0) := by
          rw [paths, sum_filter, sum_words_succ]
      _ ≤ ∑ a : Fin 3, H ^ j * E.h (w ++ [a]) := sum_le_sum fun a _ => key a
      _ = H ^ j * ∑ a : Fin 3, E.h (w ++ [a]) := by rw [mul_sum]
      _ ≤ H ^ j * (H * E.h w) := mul_le_mul_of_nonneg_left (E.step w hw) (pow_nonneg H_pos.le _)
      _ = _ := by ring

/-- Number of continuations of length `j`. -/
theorem card_paths_le {w : Word} (hw : 0 < E.h w) (j : ℕ) :
    ((paths E.h w j).card : ℚ) * (118 / 1000) ≤ H ^ j * E.h w := by
  classical
  refine le_trans ?_ (E.mass_le j w hw)
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun v hv => E.h_low _ ?_
  have := (mem_filter.1 hv)
  have h2 := this.2 j le_rfl
  rwa [List.take_of_length_le (by rw [mem_words.1 this.1])] at h2

/-- In a legal word every place with margins of 100 letters has positive weight. -/
theorem mem_paths {w v z : Word} {j : ℕ} (hv : v.length = j) (hl : Legal 24 (w ++ v ++ z))
    (hw : 100 ≤ w.length) (hz : 100 ≤ z.length) : v ∈ paths E.h w j := by
  classical
  refine mem_filter.2 ⟨mem_words.2 hv, fun k _ => ?_⟩
  refine E.live _ (v.drop k ++ z) ?_ (by simp; omega) (by simp; omega)
  have : w ++ v.take k ++ (v.drop k ++ z) = w ++ v ++ z := by
    rw [List.append_assoc, ← List.append_assoc (v.take k), List.take_append_drop, List.append_assoc]
  rwa [this]

end Est
end Delicate.Ternary
