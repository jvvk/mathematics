/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# The window problem and its exact failure weight

Colours are coded `0, 1, 2`; a helper (the colour offered by a matching partner) is coded `0, 1, 2`,
or `3` for no offer. A window of `n` vertices with prescribed outside pairs is completable when some
colour sequence `c 0, ..., c (n + 1)` starts with the prescribed pair, ends with the target pair, and
every window position `i` sees all three colours among `c i, c (i + 1), c (i + 2)` and its helper
(`cov`). Working text: `gtfoc1-gera/domatic3/checks/codex-round3/result.md`, Section 1, "Exact
calculation of the failure probability" (Codex round 3, checked in `checks/r3_coldcheck.py`).

* A set of ordered colour pairs is a bitmask below `2 ^ 9` (pair `(a, b)` is bit `3 a + b`);
  `tr h S` is the set of pairs reachable in one step with helper `h` (`testBit_tr`).
* `reachB start n word`: the pairs reachable after `n` steps; `exists_seq_of_testBit_reachB`: a
  reachable target gives a completing sequence.
* `dp start n`: the weighted list of reachable sets after `n` steps (each word weighted by `3` per
  blank and `1` per colour). `sum_words`: for every `g`, the `ν`-weighted sum of `g (reachB ...)` over
  all `4 ^ n` words is the list sum divided by `6 ^ n`, where `ν` gives a blank `1/2` and each colour
  `1/6`.
* `missTotal_eq`: the total failure weight at `n = 84` over the nine start and target classes,
  evaluated by the kernel (`decide +kernel`, about one minute). This is the computer-assisted step
  of the proof; the recurrence itself is proved above, only its value is computed.
-/

@[expose] public section

namespace DomaticGirth336

namespace Window

/-! ### Cover and one-step transition -/

/-- Colours `a, b, c` and helper `h` (`3` = none) cover all three colours. -/
def cov (a b c h : ℕ) : Bool :=
  (a == 0 || b == 0 || c == 0 || h == 0) && (a == 1 || b == 1 || c == 1 || h == 1) &&
    (a == 2 || b == 2 || c == 2 || h == 2)

/-- The pairs `(b, c)` reachable from pair number `k = 3 a + b` with helper `h`. -/
def tmask (h k : ℕ) : ℕ :=
  (if cov (k / 3) (k % 3) 0 h then 1 <<< (3 * (k % 3)) else 0) |||
  (if cov (k / 3) (k % 3) 1 h then 1 <<< (3 * (k % 3) + 1) else 0) |||
  (if cov (k / 3) (k % 3) 2 h then 1 <<< (3 * (k % 3) + 2) else 0)

/-- Fold of `tmask` over the bits of `S` in a list of pair numbers. -/
def trL (h S : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | k :: l, acc => trL h S l (if S.testBit k then acc ||| tmask h k else acc)

/-- One step: the pairs reachable from the set `S` with helper `h`. -/
def tr (h S : ℕ) : ℕ := trL h S [0, 1, 2, 3, 4, 5, 6, 7, 8] 0

theorem testBit_trL (h S j : ℕ) (l : List ℕ) (acc : ℕ) (hj : (trL h S l acc).testBit j = true) :
    acc.testBit j = true ∨ ∃ k ∈ l, S.testBit k = true ∧ (tmask h k).testBit j = true := by
  induction l generalizing acc with
  | nil => exact Or.inl hj
  | cons k l ih =>
    rcases ih _ hj with h1 | ⟨k', hk', h2⟩
    · by_cases hS : S.testBit k = true
      · simp only [hS, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨k, List.mem_cons_self, hS, h1⟩
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at h1; exact Or.inl h1
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', h2⟩

/-- The bits of `tmask`, checked over the `4 · 9 · 9` cases. -/
theorem testBit_tmask : ∀ h < 4, ∀ k < 9, ∀ b < 3, ∀ c < 3,
    (tmask h k).testBit (3 * b + c) = (k % 3 == b && cov (k / 3) b c h) := by decide

/-- **One step.** A pair `(b, c)` reachable from `S` with helper `h` comes from some `(a, b)` in
`S` with `a, b, c, h` covering. -/
theorem testBit_tr {h S b c : ℕ} (hh : h < 4) (hb : b < 3) (hc : c < 3)
    (ht : (tr h S).testBit (3 * b + c) = true) :
    ∃ a < 3, S.testBit (3 * a + b) = true ∧ cov a b c h = true := by
  rcases testBit_trL h S _ _ 0 ht with h0 | ⟨k, hk, hS, hm⟩
  · simp at h0
  · have hk9 : k < 9 := by simp at hk; omega
    rw [testBit_tmask h hh k hk9 b hb c hc, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨k / 3, by omega, ?_, hm.2⟩
    rwa [show 3 * (k / 3) + b = k by omega]

/-! ### Reachable pairs after `n` steps -/

/-- The set of pair `(a, b)` alone. -/
def single (a b : ℕ) : ℕ := 2 ^ (3 * a + b)

/-- The pairs reachable after reading a word of helpers. -/
def reachB (start : ℕ) : (n : ℕ) → (Fin n → Fin 4) → ℕ
  | 0, _ => start
  | n + 1, word => tr (word (Fin.last n)) (reachB start n (Fin.init word))

/-- **Completion.** If the target pair `(x, y)` is reachable from the single pair `(α, α')`, some
sequence starting `α, α'` and ending `x, y` covers at every position. -/
theorem exists_seq_of_testBit_reachB {α α' : ℕ} (hα : α < 3) (hα' : α' < 3) :
    ∀ (n : ℕ) (word : Fin n → Fin 4) {x y : ℕ}, x < 3 → y < 3 →
      (reachB (single α α') n word).testBit (3 * x + y) = true →
      ∃ c : ℕ → ℕ, (∀ i, c i < 3) ∧ c 0 = α ∧ c 1 = α' ∧ c n = x ∧ c (n + 1) = y ∧
        ∀ i : Fin n, cov (c i) (c (i + 1)) (c (i + 2)) (word i) = true := by
  intro n
  induction n with
  | zero =>
    intro word x y hx hy h
    have he : 3 * x + y = 3 * α + α' := by
      by_contra hne
      rw [reachB, single, Nat.testBit_two_pow_of_ne (Ne.symm hne)] at h
      exact Bool.false_ne_true h
    refine ⟨fun i => if i = 0 then α else α', fun i => by dsimp only; split_ifs <;> omega, rfl, rfl,
      by simp only [↓reduceIte]; omega, by simp only [zero_add, one_ne_zero, ↓reduceIte]; omega,
      fun i => i.elim0⟩
  | succ n ih =>
    intro word x y hx hy h
    obtain ⟨a, ha, hS, hcov⟩ := testBit_tr (word (Fin.last n)).isLt hx hy h
    obtain ⟨c, hc3, h0, h1, hn, hn1, hcv⟩ := ih (Fin.init word) ha hx hS
    refine ⟨fun i => if i = n + 2 then y else c i, fun i => by dsimp only; split_ifs <;> simp_all,
      by simp only [show (0 : ℕ) ≠ n + 2 by omega, ↓reduceIte, h0],
      by simp only [show (1 : ℕ) ≠ n + 2 by omega, ↓reduceIte, h1],
      by simp only [show n + 1 ≠ n + 2 by omega, ↓reduceIte, hn1],
      by simp only [↓reduceIte], fun i => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have := hcv j
      simp only [Fin.val_castSucc, show (j : ℕ) ≠ n + 2 by omega,
        show (j : ℕ) + 1 ≠ n + 2 by omega, show (j : ℕ) + 2 ≠ n + 2 by omega, ↓reduceIte]
      simpa [Fin.init] using this
    · simp only [Fin.val_last, show n ≠ n + 2 by omega, show n + 1 ≠ n + 2 by omega, ↓reduceIte,
        hn, hn1]
      exact hcov

/-- A covering code word sees every colour. -/
theorem cover_of_cov {a b c h : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hh : h < 4)
    (hcov : cov a b c h = true) {z : ℕ} (hz : z < 3) : a = z ∨ b = z ∨ c = z ∨ h = z := by
  simp only [cov, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
  omega

/-! ### The weighted list of reachable sets -/

/-- Add weight `m` to set `S` in an association list. -/
def addEntry (S m : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(S, m)]
  | e :: l => if S == e.1 then (e.1, e.2 + m) :: l else e :: addEntry S m l

/-- One step of the weighted list: a blank has weight `3`, each colour weight `1`. -/
def stepL : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | acc, [] => acc
  | acc, e :: l => stepL (addEntry (tr 2 e.1) e.2 (addEntry (tr 1 e.1) e.2
      (addEntry (tr 0 e.1) e.2 (addEntry (tr 3 e.1) (3 * e.2) acc)))) l

/-- The weighted list of reachable sets after `n` steps from `start`. -/
def dp (start : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(start, 1)]
  | n + 1 => stepL [] (dp start n)

/-- The weighted sum of `g` over a list. -/
noncomputable def lsum (l : List (ℕ × ℕ)) (g : ℕ → ℝ) : ℝ := (l.map fun e => (e.2 : ℝ) * g e.1).sum

theorem lsum_addEntry (S m : ℕ) (l : List (ℕ × ℕ)) (g : ℕ → ℝ) :
    lsum (addEntry S m l) g = lsum l g + m * g S := by
  induction l with
  | nil => simp [addEntry, lsum]
  | cons e l ih =>
    by_cases h : S = e.1
    · subst h; simp [addEntry, lsum]; ring
    · have h' : (S == e.1) = false := by simpa using h
      simp only [addEntry, h', Bool.false_eq_true, ↓reduceIte]
      simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

/-- The expected value of `g` after one more helper. -/
noncomputable def stepG (g : ℕ → ℝ) (S : ℕ) : ℝ :=
  3 * g (tr 3 S) + g (tr 0 S) + g (tr 1 S) + g (tr 2 S)

theorem lsum_stepL (acc l : List (ℕ × ℕ)) (g : ℕ → ℝ) :
    lsum (stepL acc l) g = lsum acc g + lsum l (stepG g) := by
  induction l generalizing acc with
  | nil => simp [stepL, lsum]
  | cons e l ih =>
    rw [stepL, ih, lsum_addEntry, lsum_addEntry, lsum_addEntry, lsum_addEntry]
    simp only [lsum, List.map_cons, List.sum_cons, stepG]
    push_cast; ring

/-- The weight of a helper: `1/2` for a blank (code `3`), `1/6` for each colour. -/
noncomputable def ν (h : Fin 4) : ℝ := if (h : ℕ) = 3 then 1 / 2 else 1 / 6

theorem sum_ν (f : ℕ → ℝ) : ∑ h : Fin 4, ν h * f h = (3 * f 3 + f 0 + f 1 + f 2) / 6 := by
  simp only [Fin.sum_univ_four, ν]; norm_num; ring

/-- **The recurrence.** The `ν`-weighted sum of `g` over all words of length `n` is the list sum
of `g` divided by `6 ^ n`. -/
theorem sum_words (start : ℕ) (n : ℕ) (g : ℕ → ℝ) :
    ∑ word : Fin n → Fin 4, (∏ i, ν (word i)) * g (reachB start n word) =
      lsum (dp start n) g / 6 ^ n := by
  induction n generalizing g with
  | zero => simp [reachB, dp, lsum]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, reachB, Fin.init_snoc]
    rw [Finset.sum_comm]
    have : ∀ x : Fin n → Fin 4, ∑ h : Fin 4, (∏ i, ν (x i)) * ν h * g (tr h (reachB start n x)) =
        (∏ i, ν (x i)) * (stepG g (reachB start n x) / 6) := by
      intro x
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [sum_ν (fun h => g (tr h (reachB start n x)))]
      simp only [stepG]
    simp only [this, ← mul_div_assoc]
    rw [← Finset.sum_div, ih, dp, lsum_stepL, pow_succ]
    simp [lsum]
    ring

/-! ### The kernel value -/

/-- The weight of sets in the list missing bit `t`. -/
def missN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: l, t => (if e.1.testBit t then 0 else e.2) + missN l t

theorem lsum_miss (l : List (ℕ × ℕ)) (t : ℕ) :
    lsum l (fun S => if S.testBit t then 0 else 1) = missN l t := by
  induction l with
  | nil => simp [lsum, missN]
  | cons e l ih =>
    simp only [lsum, List.map_cons, List.sum_cons, missN] at ih ⊢
    rw [ih]; split_ifs <;> push_cast <;> ring

/-- The pair number of `(β, β + 1)`. -/
def tgt (β : ℕ) : ℕ := 3 * β + (β + 1) % 3

/-- The failure weights for one start class `α`, summed over the three target classes. -/
def missRow (n α : ℕ) : ℕ :=
  let l := dp (single α ((α + 1) % 3)) n
  missN l (tgt 0) + missN l (tgt 1) + missN l (tgt 2)

/-- **Kernel computation.** The total failure weight over the nine start and target classes at
window length `84`. -/
theorem missTotal_eq : missRow 84 0 + missRow 84 1 + missRow 84 2 =
    49523452486665134363607577722400849617427959262916893229349750 := by
  decide +kernel

end Window

end DomaticGirth336
