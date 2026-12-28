/-
# Counting the continuations of a word

Walks of the automaton correspond to words, so the tables count words.
-/
import LeanProofs.Delicate.CubeAutomaton

namespace DelicateCompute

open Delicate.Binary List

theorem sum_words_succ (n : ℕ) (F : Word → ℕ) :
    ∑ x ∈ words (n + 1), F x = ∑ x ∈ words n, F (false :: x) + ∑ x ∈ words n, F (true :: x) := by
  rw [words, Finset.sum_biUnion]
  · rw [Fintype.sum_bool, Finset.sum_image (by simp), Finset.sum_image (by simp), add_comm]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact hab (by simpa using (cons.inj h).1.symm)

theorem sum_words_add (m n : ℕ) (F : Word → ℕ) :
    ∑ x ∈ words (m + n), F x = ∑ y ∈ words m, ∑ z ∈ words n, F (y ++ z) := by
  induction m generalizing F with
  | zero => simp [words]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, sum_words_succ, sum_words_succ, ih, ih]
    simp

namespace Aut
variable {A : Aut}

/-- Sum of `k` over the ends of the walks of length `h` from `v`. -/
def walks (A : Aut) (v h : ℕ) (k : ℕ → ℕ) : ℕ :=
  ∑ x ∈ words h, if A.acc v x = true then k (A.run v x) else 0

theorem walks_zero (v : ℕ) (k : ℕ → ℕ) : A.walks v 0 k = k v := by simp [walks, words, acc, run]

theorem walks_succ (v h : ℕ) (k : ℕ → ℕ) : A.walks v (h + 1) k =
    (if A.rej v false = true then 0 else A.walks (A.go v false) h k) +
    (if A.rej v true = true then 0 else A.walks (A.go v true) h k) := by
  rw [walks, sum_words_succ]
  congr 1 <;> split <;> rename_i h0 <;> simp [walks, acc, run, h0]

theorem walks_add (v g h : ℕ) (k : ℕ → ℕ) :
    A.walks v (g + h) k = A.walks v g fun t => A.walks t h k := by
  simp only [walks, sum_words_add, acc_append, run_append]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : A.acc v y = true <;> simp [h0]

theorem Tree.run_lt (G : Tree A) (β : List Bool) : ∀ {v : ℕ}, v < A.n → A.run v β < A.n := by
  induction β with
  | nil => exact fun h => h
  | cons e β ih => exact fun h => ih (G.go_lt _ h e)

theorem Tree.walks_split (G : Tree A) {v : ℕ} (hv : v < A.n) (h : ℕ) (k : ℕ → ℕ) :
    A.walks v h k = ∑ t ∈ Finset.range A.n, A.walks v h (fun s => if s = t then 1 else 0) * k t := by
  simp only [walks, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : A.acc v x = true
  · simp [h0, G.run_lt x hv]
  · simp [h0]

theorem next_getD {v : ℕ} (hv : v < A.n) (e : Bool) :
    (A.next e).getD v 0 = if A.rej v e = true then A.n else A.go v e := by
  rw [next, tab_getD, ite_eq_left hv]

theorem next_table {x : Array ℕ} (h0 : x.getD A.n 0 = 0) {v : ℕ} (hv : v < A.n) (e : Bool) :
    x.getD ((A.next e).getD v 0) 0 = if A.rej v e = true then 0 else x.getD (A.go v e) 0 := by
  rw [next_getD hv]; split
  exacts [h0, rfl]

end Aut

theorem iter_out {n : ℕ} {f : Array ℕ → Array ℕ} (hf : ∀ x, (f x).getD n 0 = 0) {x : Array ℕ}
    (hx : x.getD n 0 = 0) (h : ℕ) : (iter f h x).getD n 0 = 0 := by
  cases h with
  | zero => exact hx
  | succ h => rw [iter_succ]; exact hf _

namespace Aut
variable {A : Aut}

theorem Tree.table (G : Tree A) (k : ℕ → ℕ) (h : ℕ) : ∀ v < A.n,
    (iter (walkCount A.n (A.next false) (A.next true)) h (tab A.n k)).getD v 0 = A.walks v h k := by
  induction h with
  | zero => intro v hv; rw [iter, tab_getD, ite_eq_left hv, walks_zero]
  | succ h ih =>
    intro v hv
    have h0 := iter_out (n := A.n) (f := walkCount A.n (A.next false) (A.next true))
      (fun x => by rw [walkCount, tab_getD, ite_eq_right (lt_irrefl _)]) (x := tab A.n k)
      (by rw [tab_getD, ite_eq_right (lt_irrefl _)]) h
    rw [iter_succ, walkCount, tab_getD, ite_eq_left hv, next_table h0 hv, next_table h0 hv,
      ih _ (G.go_lt v hv false), ih _ (G.go_lt v hv true), walks_succ]

/-- Number of walks of length `h`. -/
def num (A : Aut) (v h : ℕ) : ℕ := A.walks v h fun _ => 1

theorem Tree.counts_eq (G : Tree A) {v : ℕ} (hv : v < A.n) : (counts A).getD v 0 = A.num v 100 :=
  G.table _ _ v hv

theorem num_eq (v h : ℕ) : A.num v h = ((words h).filter fun x => A.acc v x = true).card := by
  rw [num, walks, Finset.card_filter]

/-! ### Growth -/

/-- Rounded bounds after `h` steps. -/
def up (A : Aut) (h : ℕ) : Array ℕ :=
  iter (upStep A.n (A.next false) (A.next true)) h (tab A.n fun _ => 1000000000000)
def down (A : Aut) (h : ℕ) : Array ℕ :=
  iter (downStep A.n (A.next false) (A.next true)) h (tab A.n fun _ => 1000000000000)

theorem Tree.up_ge (G : Tree A) (h : ℕ) : ∀ v < A.n,
    (A.num v h : ℚ) * 1000000000000 ≤ (A.up h).getD v 0 * lam ^ h := by
  induction h with
  | zero => intro v hv; rw [up, iter, tab_getD, ite_eq_left hv, num, walks_zero]; norm_num
  | succ h ih =>
    intro v hv
    have h0 : (A.up h).getD A.n 0 = 0 := iter_out
      (fun x => by rw [upStep, tab_getD, ite_eq_right (lt_irrefl _)])
      (by rw [tab_getD, ite_eq_right (lt_irrefl _)]) h
    have key : ((A.num v (h + 1) : ℕ) : ℚ) * 1000000000000 ≤
        (((A.up h).getD ((A.next false).getD v 0) 0 + (A.up h).getD ((A.next true).getD v 0) 0 : ℕ) : ℚ)
          * lam ^ h := by
      rw [next_table h0 hv, next_table h0 hv, num, walks_succ]
      push_cast
      rw [add_mul, add_mul]
      refine add_le_add ?_ ?_ <;> split
      · simp
      · exact ih _ (G.go_lt v hv false)
      · simp
      · exact ih _ (G.go_lt v hv true)
    refine key.trans ?_
    have e : A.up (h + 1) = upStep A.n (A.next false) (A.next true) (A.up h) := iter_succ _ _ _
    rw [e, upStep, tab_getD, ite_eq_left hv, pow_succ, ← mul_assoc, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg lam_pos.le _)
    generalize (A.up h).getD ((A.next false).getD v 0) 0 + (A.up h).getD ((A.next true).getD v 0) 0 = a
    have h1 : a * 100000 ≤ (a * 100000 + 145757) / 145758 * 145758 := by omega
    have h2 : (a : ℚ) * 100000 ≤ ((a * 100000 + 145757) / 145758 : ℕ) * 145758 := by exact_mod_cast h1
    rw [lam]; linarith

theorem Tree.down_le (G : Tree A) (h : ℕ) : ∀ v < A.n,
    ((A.down h).getD v 0 : ℚ) * lam ^ h ≤ A.num v h * 1000000000000 := by
  induction h with
  | zero => intro v hv; rw [down, iter, tab_getD, ite_eq_left hv, num, walks_zero]; norm_num
  | succ h ih =>
    intro v hv
    have h0 : (A.down h).getD A.n 0 = 0 := iter_out
      (fun x => by rw [downStep, tab_getD, ite_eq_right (lt_irrefl _)])
      (by rw [tab_getD, ite_eq_right (lt_irrefl _)]) h
    have key : (((A.down h).getD ((A.next false).getD v 0) 0 +
        (A.down h).getD ((A.next true).getD v 0) 0 : ℕ) : ℚ) * lam ^ h ≤
        ((A.num v (h + 1) : ℕ) : ℚ) * 1000000000000 := by
      rw [next_table h0 hv, next_table h0 hv, num, walks_succ]
      push_cast
      rw [add_mul, add_mul]
      refine add_le_add ?_ ?_ <;> split
      · simp
      · exact ih _ (G.go_lt v hv false)
      · simp
      · exact ih _ (G.go_lt v hv true)
    refine le_trans ?_ key
    have e : A.down (h + 1) = downStep A.n (A.next false) (A.next true) (A.down h) := iter_succ _ _ _
    rw [e, downStep, tab_getD, ite_eq_left hv, pow_succ, ← mul_assoc, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg lam_pos.le _)
    generalize (A.down h).getD ((A.next false).getD v 0) 0 +
      (A.down h).getD ((A.next true).getD v 0) 0 = a
    have h1 : a * 100000 / 145758 * 145758 ≤ a * 100000 := by omega
    have h2 : ((a * 100000 / 145758 : ℕ) : ℚ) * 145758 ≤ a * 100000 := by exact_mod_cast h1
    rw [lam]; linarith

/-! ### Joining a state to a fixed end -/

/-- From every state the walks of length `100 + m` that can be followed by `r` are at least `0.99` of
the expected number. -/
theorem Tree.join (G : Tree A) {v : ℕ} (hv : v < A.n)
    (hc : ∀ t < A.n, 99 * A.walks 0 100 (fun s => if s = t then 1 else 0) * A.num v 100 ≤
      100 * A.num 0 100 * A.walks v 100 (fun s => if s = t then 1 else 0)) (m : ℕ) (k : ℕ → ℕ) :
    99 * A.walks 0 (100 + m) k * A.num v 100 ≤ 100 * A.num 0 100 * A.walks v (100 + m) k := by
  rw [walks_add, walks_add, G.walks_split G.pos, G.walks_split hv, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have := Nat.mul_le_mul_right (A.walks t m k) (hc t (Finset.mem_range.1 ht))
  calc _ = _ := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem walks_tail (v h : ℕ) (r : List Bool) :
    A.walks v h (fun t => if A.acc t r = true then 1 else 0) =
      ((words h).filter fun x => A.acc v (x ++ r) = true).card := by
  rw [walks, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_append]
  by_cases h0 : A.acc v x = true <;> simp [h0]

/-! ### Good places along a walk -/

/-- Following `e` from `v` leads, without a cube, to a state marked in `q`. -/
def Marked (A : Aut) (q : Array ℕ) (v : ℕ) (e : Bool) : Prop :=
  A.rej v e = false ∧ q.getD (A.go v e) 0 = 1

open Classical in
/-- Along every walk of length `k` at least as many places are good as the table says. -/
theorem Tree.places (G : Tree A) (q : Array ℕ) (hq : q.getD A.n 0 = 0) (h1 : ∀ v, q.getD v 0 ≤ 1)
    (k : ℕ) : ∀ v < A.n, ∀ u : List Bool, k ≤ u.length → A.acc v u = true →
    (iter (placeStep A.n (A.next false) (A.next true) q) k (tab A.n fun _ => 0)).getD v 0 ≤
      ((Finset.range k).filter fun i =>
        A.Marked q (A.run v (u.take i)) (!u.getD i false)).card := by
  induction k with
  | zero => intro v hv u _ _; rw [iter, tab_getD, ite_eq_left hv]; exact Nat.zero_le _
  | succ k ih =>
    intro v hv u hu ha
    obtain ⟨e, u, rfl⟩ : ∃ e u', u = e :: u' := by
      cases u with
      | nil => simp at hu
      | cons e u => exact ⟨e, u, rfl⟩
    simp only [acc, Bool.and_eq_true, Bool.not_eq_true'] at ha
    have h2 := ih _ (G.go_lt v hv e) u (by simpa using hu) ha.2
    set x := iter (placeStep A.n (A.next false) (A.next true) q) k (tab A.n fun _ => 0)
    have h3 : (Finset.range (k + 1)).filter (fun i =>
        A.Marked q (A.run v ((e :: u).take i)) (!(e :: u).getD i false)) =
        (if A.Marked q v (!e) then {0} else ∅) ∪
        ((Finset.range k).filter fun i =>
          A.Marked q (A.run (A.go v e) (u.take i)) (!u.getD i false)).image Nat.succ := by
      ext i
      cases i with
      | zero => by_cases h : A.Marked q v (!e) <;> simp [run, h]
      | succ i => by_cases h : A.Marked q v (!e) <;> simp [run, h]
    have h4 : q.getD ((A.next (!e)).getD v 0) 0 ≤
        (if A.Marked q v (!e) then ({0} : Finset ℕ) else ∅).card := by
      rw [next_table hq hv]
      have h7 := h1 (A.go v (!e))
      by_cases h5 : A.rej v (!e) = true
      · rw [ite_eq_left h5]; exact Nat.zero_le _
      · rw [ite_eq_right h5]
        by_cases h6 : q.getD (A.go v (!e)) 0 = 1
        · rw [ite_eq_left ⟨by simpa using h5, h6⟩]; exact h7
        · have : q.getD (A.go v (!e)) 0 = 0 := by omega
          rw [this]; exact Nat.zero_le _
    have h5 : (A.next e).getD v 0 = A.go v e := by rw [next_getD hv, ha.1]; simp
    have h6 : x.getD (A.go v e) 1000 = x.getD (A.go v e) 0 := by
      have hx : ∀ d, x.getD (A.go v e) d = x.getD (A.go v e) 0 := by
        intro d
        cases k with
        | zero => simp only [x, iter, tab_getD, G.go_lt v hv e, ite_true]
        | succ k => simp only [x, iter_succ, placeStep, tab_getD, G.go_lt v hv e, ite_true]
      exact hx _
    rw [h3, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective,
      iter_succ, placeStep, tab_getD, ite_eq_left hv]
    · refine le_trans ?_ (add_le_add h4 h2)
      cases e
      · exact (min_le_left _ _).trans (by rw [h5, h6]; rfl)
      · exact (min_le_right _ _).trans (by rw [h5, h6]; rfl)
    · rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hj
      split at hi <;> simp at hi

end Aut
end DelicateCompute
