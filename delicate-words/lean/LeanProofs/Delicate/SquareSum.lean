/-
# The sum over minimal squares of periods 25 to 46
-/
import LeanProofs.Delicate.Weights

namespace DelicateCompute

open Delicate.Ternary List

open Classical in
theorem le_dfsSum (f : ℕ → List Letter → ℕ) (k : ℕ) : ∀ (p : ℕ) (rw : Word),
    ∑ n ∈ Finset.range (k + 1), ∑ t ∈ words n,
      (if SquareFree (rw.reverse ++ t) then f (p + n) (t.reverse ++ rw) else 0) ≤ dfsSum f k p rw := by
  induction k with
  | zero =>
    intro p rw
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, words, dfsSum]
    split <;> simp
  | succ k ih =>
    intro p rw
    rw [Finset.sum_range_succ', dfsSum, add_comm]
    refine Nat.add_le_add (by simp only [words, Finset.sum_singleton]; split <;> simp) ?_
    simp only [sum_words_succ']
    rw [Finset.sum_comm]
    have key : ∀ c : Letter, ∑ n ∈ Finset.range (k + 1), ∑ t ∈ words n,
        (if SquareFree (rw.reverse ++ c :: t) then f (p + (n + 1)) ((c :: t).reverse ++ rw) else 0) ≤
        if endsSq (p + 1) (c :: rw) then 0 else dfsSum f k (p + 1) (c :: rw) := by
      intro c
      split
      case isTrue h =>
        refine le_of_eq (Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun t _ => ?_)
        rw [ite_eq_right]
        intro hf
        obtain ⟨v, h1, _, h3⟩ := endsSq_spec h
        exact hf v h1 (h3.isInfix.trans ⟨[], t, by simp⟩)
      case isFalse h =>
        refine le_trans (le_of_eq ?_) (ih (p + 1) (c :: rw))
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => ?_
        simp [add_comm, add_left_comm]
    rw [Fin.sum_univ_three]
    have := key 0; have := key 1; have := key 2
    omega

/-- Product of the two weights of a square, read forwards and backwards. -/
noncomputable def sqW (u : Word) : ℕ :=
  nw (A24.run 0 (bits (u ++ u))) * nw (A24.run 0 (bits (u ++ u)).reverse)

theorem sqW_map (σ : Equiv.Perm (Fin 3)) (u : Word) : sqW (u.map σ) = sqW u := by
  rw [sqW, ← map_append, bits_map, sqW]

theorem minSq_map_iff (σ : Equiv.Perm (Fin 3)) {u : Word} : MinSq (u.map σ) ↔ MinSq u :=
  ⟨fun h => by simpa [Function.comp_def] using minSq_map h σ.symm, fun h => minSq_map h σ⟩

set_option maxRecDepth 20000 in
theorem hh_sqW {u : Word} (h : MinSq u) (h1 : 25 ≤ u.length) :
    hh (u ++ u) * hh (u ++ u).reverse = sqW u / 10 ^ 16 := by
  have hL := legal_of_minSq h h1
  rw [hh, hh, wt, wt, ite_eq_left hL, ite_eq_left hL.reverse, Aut.st, Aut.st, bits_reverse, sqW]
  push_cast; ring

theorem sum_words_map (σ : Equiv.Perm (Fin 3)) (n : ℕ) (F : Word → ℕ) :
    ∑ t ∈ words n, F (t.map σ) = ∑ t ∈ words n, F t :=
  Finset.sum_nbij' (fun t => t.map σ) (fun t => t.map σ.symm) (by simp) (by simp)
    (by simp [Function.comp_def]) (by simp [Function.comp_def]) (by simp)

theorem six_pairs (Z : ℕ) : ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then 0 else Z) = 6 * Z := by
  have h : ∀ a : Fin 3, ∑ b : Fin 3, (if a = b then 0 else Z) = 2 * Z := by
    intro a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ite_eq_left rfl, add_zero,
      Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.ne_of_mem_erase hb).symm]
    simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

open Classical in
/-- Up to renaming, a minimal square starts with `0, 1`. -/
theorem sum_minSq (n : ℕ) : ∑ u ∈ words (n + 2), (if MinSq u then sqW u else 0) =
    6 * ∑ t ∈ words n, (if MinSq (0 :: 1 :: t) then sqW (0 :: 1 :: t) else 0) := by
  simp only [sum_words_succ']
  have h1 : ∀ a b : Letter, ∑ t ∈ words n, (if MinSq (a :: b :: t) then sqW (a :: b :: t) else 0) =
      if a = b then 0 else
        ∑ t ∈ words n, (if MinSq (0 :: 1 :: t) then sqW (0 :: 1 :: t) else 0) := by
    intro a b
    split
    case isTrue h =>
      subst h
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro h
      exact (isChain_cons_cons.1 (squareFree_adj (minSq_squareFree h))).1 rfl
    case isFalse h =>
      obtain ⟨σ, rfl, rfl⟩ := exists_perm a b h
      rw [← sum_words_map σ]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : σ 0 :: σ 1 :: t.map σ = (0 :: 1 :: t).map σ := rfl
      rw [this, minSq_map_iff, sqW_map]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b]
  exact six_pairs _

theorem sqCoef_spec (p : ℕ) : ((99 + 2 * p : ℕ) : ℚ) / H ^ (2 * p) ≤ sqCoef p / 10 ^ 20 := by
  have h : (99 + 2 * p) * 10 ^ 20 * 1000000 ^ (2 * p) < 1301939 ^ (2 * p) * sqCoef p :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h' : (((99 + 2 * p : ℕ) : ℚ) * 10 ^ 20 * 1000000 ^ (2 * p) : ℚ) < 1301939 ^ (2 * p) * sqCoef p := by
    exact_mod_cast h
  rw [H, div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

open Classical in
theorem sqTerm_eq {t : Word} {p : ℕ} (hp : (0 :: 1 :: t : Word).length = p) (h1 : 25 ≤ p) (h2 : p ≤ 46)
    (h : MinSq (0 :: 1 :: t)) :
    sqTerm A24 L24 hs24 (tab 47 sqCoef) p (t.reverse ++ [1, 0]) = sqW (0 :: 1 :: t) * sqCoef p := by
  have hm := minB_of h
  have e : (0 :: 1 :: t : Word).reverse = t.reverse ++ [1, 0] := by simp
  rw [hp, e] at hm
  have e2 : (t.reverse ++ [1, 0]).reverse = (0 :: 1 :: t : Word) := by simp
  simp only [sqTerm, hm, e2, tab_getD, show ¬ p < 25 by omega, show p < 47 by omega, sqW, nw]
  simp

set_option maxRecDepth 20000 in
open Classical in
theorem hh_sq_sum : ∑ p ∈ Finset.Icc (25 : ℕ) 46, ((99 + 2 * p : ℕ) : ℚ) *
    (∑ u ∈ (words p).filter MinSq, hh (u ++ u) * hh (u ++ u).reverse) / H ^ (2 * p) < 4 / 10 := by
  classical
  set Q : ℕ → ℕ := fun n => ∑ t ∈ words n, (if MinSq (0 :: 1 :: t) then sqW (0 :: 1 :: t) else 0) with hQ
  set S := dfsSum (sqTerm A24 L24 hs24 (tab 47 sqCoef)) 44 2 [1, 0] with hS
  have h1 : ∑ p ∈ Finset.Icc 25 46, Q (p - 2) * sqCoef p ≤ S := by
    refine le_trans ?_ (le_dfsSum _ 44 2 [1, 0])
    have hinj : ∑ p ∈ Finset.Icc 25 46, Q (p - 2) * sqCoef p =
        ∑ n ∈ Finset.Icc 23 44, Q n * sqCoef (2 + n) :=
      Finset.sum_nbij' (fun p => p - 2) (fun n => n + 2)
        (by intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega)
        (by intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega)
        (by intro p hp; simp only [Finset.mem_Icc] at hp; omega)
        (by intro p hp; simp only [Finset.mem_Icc] at hp; omega)
        (by intro p hp; simp only [Finset.mem_Icc] at hp; rw [show 2 + (p - 2) = p by omega])
    rw [hinj]
    refine (Finset.sum_le_sum fun n hn => ?_).trans (Finset.sum_le_sum_of_subset
      (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega))
    simp only [Finset.mem_Icc] at hn
    rw [hQ, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    by_cases hm : MinSq (0 :: 1 :: t)
    · have hf : SquareFree ([1, 0].reverse ++ t) := minSq_squareFree hm
      rw [ite_eq_left hm, ite_eq_left hf, sqTerm_eq (by simp [mem_words.1 ht]; omega) (by omega)
        (by omega) hm]
    · rw [ite_eq_right hm]; simp
  have h2 : ∀ p ∈ Finset.Icc 25 46, ((99 + 2 * p : ℕ) : ℚ) *
      (∑ u ∈ (words p).filter MinSq, hh (u ++ u) * hh (u ++ u).reverse) / H ^ (2 * p) ≤
      6 * (Q (p - 2) * sqCoef p : ℕ) / 10 ^ 36 := by
    intro p hp
    simp only [Finset.mem_Icc] at hp
    have e : ∑ u ∈ (words p).filter MinSq, hh (u ++ u) * hh (u ++ u).reverse =
        6 * Q (p - 2) / 10 ^ 16 := by
      have := sum_minSq (p - 2)
      rw [show p - 2 + 2 = p by omega, ← Finset.sum_filter] at this
      have h3 : ((∑ u ∈ (words p).filter MinSq, sqW u : ℕ) : ℚ) = 6 * Q (p - 2) := by
        rw [this, Nat.cast_mul]; rfl
      rw [← h3, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => hh_sqW (Finset.mem_filter.1 hu).2 ?_
      rw [mem_words.1 (Finset.mem_filter.1 hu).1]; exact hp.1
    rw [e]
    have h4 := mul_le_mul_of_nonneg_right (sqCoef_spec p)
      (show (0 : ℚ) ≤ 6 * Q (p - 2) / 10 ^ 16 by positivity)
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq ?_))
    push_cast; ring
  refine (Finset.sum_le_sum h2).trans_lt ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
  have h3 : 6 * S * 10 < 4 * 10 ^ 36 := of_decide_eq_true facts24.squares_sum
  have h3' : (6 * S * 10 : ℚ) < 4 * 10 ^ 36 := by exact_mod_cast h3
  have h1' : ((∑ p ∈ Finset.Icc 25 46, Q (p - 2) * sqCoef p : ℕ) : ℚ) ≤ S := by exact_mod_cast h1
  rw [div_lt_iff₀ (by positivity)]
  linarith

end DelicateCompute
