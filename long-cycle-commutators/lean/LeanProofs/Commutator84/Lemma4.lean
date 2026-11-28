import LeanProofs.Commutator84.Step4e
import LeanProofs.Commutator84.Count

/-!
# Lemma 4 of the note: `O_n = 4 n! W_{n-1}`

After Steps 1 to 4 (`Step4.O_eq`) what is left is four copies of: a point `z` carrying both marks, and the word pair on
the other `n - 1` points with the remaining `n - 1` marks and the orders of the marks. Removing `z` from `A` and `B`
(`sum_insert_z`) and numbering the other points `0, …, n - 2` by `Fin.succAbove z` (`toWord`, `ofWord`) turns this
into the word-pair count `Φ (n - 1)` of `Count.lean`, which is `(n - 1)! W_{n-1}`. The `n` choices of `z` give `n!`.
-/

namespace Commutator84

open Finset Step4

variable {m : ℕ}

/-- The sums over the sets containing `z` are sums over the subsets of the other points. -/
lemma sum_insert_z {n : ℕ} (z : Fin n) (h : Finset (Fin n) → ℤ) :
    ∑ A : Finset (Fin n), (if z ∈ A then h A else 0) = ∑ A' ∈ (univ.erase z).powerset, h (insert z A') := by
  rw [← Finset.sum_filter]
  have himg : (univ.filter fun A : Finset (Fin n) => z ∈ A) = (univ.erase z).powerset.image (insert z) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hz; exact ⟨A.erase z, fun y hy => mem_erase.2 ⟨ne_of_mem_erase hy, mem_univ _⟩, insert_erase hz⟩
    · rintro ⟨A', -, rfl⟩; exact mem_insert_self _ _
  rw [himg, sum_image]
  intro A1 h1 A2 h2 heq
  have n1 : z ∉ A1 := fun hz => by simpa using mem_powerset.1 h1 hz
  have n2 : z ∉ A2 := fun hz => by simpa using mem_powerset.1 h2 hz
  rw [← erase_insert n1, ← erase_insert n2, heq]

/-- The weight of a pair of subsets of the other points. -/
def cw (m : ℕ) (A B : Finset (Fin (m + 1))) : ℤ :=
  if A.card + B.card = m then ((A.card.factorial * B.card.factorial : ℕ) : ℤ) else 0

/-- Removing `z`: the weight and the word count do not change. -/
lemma reindex_z (z : Fin (m + 1)) :
    ∑ A : Finset (Fin (m + 1)), ∑ B : Finset (Fin (m + 1)),
        (if z ∈ A then (if z ∈ B then wA A B.card * Step4.T (fR A B) (univ.erase z) else 0) else 0) =
      ∑ A' ∈ (univ.erase z).powerset, ∑ B' ∈ (univ.erase z).powerset, cw m A' B' * Step4.T (fR A' B') (univ.erase z) := by
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_insert_z z (fun A => ∑ B, if z ∈ B then wA A B.card * Step4.T (fR A B) (univ.erase z) else 0)]
  refine Finset.sum_congr rfl fun A' hA' => ?_
  rw [sum_insert_z z]
  refine Finset.sum_congr rfl fun B' hB' => ?_
  have nA : z ∉ A' := fun hz => by simpa using mem_powerset.1 hA' hz
  have nB : z ∉ B' := fun hz => by simpa using mem_powerset.1 hB' hz
  have hw : wA (insert z A') (insert z B').card = cw m A' B' := by
    unfold wA cw
    rw [card_insert_of_notMem nA, card_insert_of_notMem nB, Nat.add_sub_cancel, Nat.add_sub_cancel]
    congr 1; apply propext; omega
  have hT : Step4.T (fR (insert z A') (insert z B')) (univ.erase z) = Step4.T (fR A' B') (univ.erase z) := by
    refine T_congr fun y hy => ?_
    have hyz : y ≠ z := ne_of_mem_erase hy
    simp [fR, mem_insert, hyz]
  rw [hw, hT]

/-- The word of a pair of subsets of the other points, numbered by `succAbove z`. -/
def ofWord (z : Fin (m + 1)) (w : Fin m → Mark) : Finset (Fin (m + 1)) × Finset (Fin (m + 1)) :=
  ((univ.filter fun i => (w i).1 = true).map ⟨z.succAbove, Fin.succAbove_right_injective⟩,
   (univ.filter fun i => (w i).2 = true).map ⟨z.succAbove, Fin.succAbove_right_injective⟩)

def toWord (z : Fin (m + 1)) (p : Finset (Fin (m + 1)) × Finset (Fin (m + 1))) : Fin m → Mark :=
  fun i => (decide (z.succAbove i ∈ p.1), decide (z.succAbove i ∈ p.2))

lemma mem_ofWord1 (z : Fin (m + 1)) (w : Fin m → Mark) (i : Fin m) :
    z.succAbove i ∈ (ofWord z w).1 ↔ (w i).1 = true := by
  simp [ofWord]

lemma mem_ofWord2 (z : Fin (m + 1)) (w : Fin m → Mark) (i : Fin m) :
    z.succAbove i ∈ (ofWord z w).2 ↔ (w i).2 = true := by
  simp [ofWord]

lemma card_ofWord1 (z : Fin (m + 1)) (w : Fin m → Mark) : (ofWord z w).1.card = na w := by
  simp only [ofWord, card_map, na, ma, card_filter]

lemma card_ofWord2 (z : Fin (m + 1)) (w : Fin m → Mark) : (ofWord z w).2.card = nb w := by
  simp only [ofWord, card_map, nb, mb, card_filter]

lemma fR_ofWord (z : Fin (m + 1)) (w : Fin m → Mark) (i : Fin m) :
    fR (ofWord z w).1 (ofWord z w).2 (z.succAbove i) = sg (w i) := by
  unfold fR sg
  rw [show decide (z.succAbove i ∈ (ofWord z w).1) = (w i).1 by simp [mem_ofWord1],
    show decide (z.succAbove i ∈ (ofWord z w).2) = (w i).2 by simp [mem_ofWord2]]
  obtain ⟨a, b⟩ := w i
  cases a <;> cases b <;> simp [ms, mk, ma, mb]

lemma image_succAbove (z : Fin (m + 1)) : (univ : Finset (Fin m)).map ⟨z.succAbove, Fin.succAbove_right_injective⟩ =
    univ.erase z := by
  ext y
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_erase, and_true]
  constructor
  · rintro ⟨i, rfl⟩; exact Fin.succAbove_ne z i
  · intro hy; exact Fin.exists_succAbove_eq hy

/-- The word count on the other points is the word count of the marked word. -/
lemma T_ofWord (z : Fin (m + 1)) (w : Fin m → Mark) :
    Step4.T (fR (ofWord z w).1 (ofWord z w).2) (univ.erase z) =
      ∑ Y : Finset (Fin m), ((m - Y.card).factorial * Y.card.factorial : ℕ) * ∏ i ∈ Y, sg (w i) := by
  unfold Step4.T
  rw [← image_succAbove z]
  set e : Fin m ↪ Fin (m + 1) := ⟨z.succAbove, Fin.succAbove_right_injective⟩
  symm
  refine Finset.sum_nbij' (fun Y => Y.map e) (fun Y => univ.filter fun i => e i ∈ Y) ?_ ?_ ?_ ?_ ?_
  · intro Y _; simp only [mem_powerset]; exact map_subset_map.2 (subset_univ Y)
  · intro _ _; exact mem_univ _
  · intro Y _; ext i; simp
  · intro Y hY
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy
      obtain ⟨i, -, rfl⟩ := mem_map.1 (mem_powerset.1 hY hy)
      exact ⟨i, hy, rfl⟩
  · intro Y _
    simp only [prod_map, e, Function.Embedding.coeFn_mk, fR_ofWord, card_map]
    rw [← Finset.map_sdiff, card_map, card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin]

/-- **Per `z`:** the pairs of subsets of the other points give `Φ m`. -/
lemma per_z (z : Fin (m + 1)) :
    ∑ A' ∈ (univ.erase z).powerset, ∑ B' ∈ (univ.erase z).powerset, cw m A' B' * Step4.T (fR A' B') (univ.erase z) =
      Phi m := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (ofWord z) (toWord z) ?_ ?_ ?_ ?_ ?_
  · intro w _
    simp only [mem_product, mem_powerset]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hy
      exact mem_erase.2 ⟨Fin.succAbove_ne z i, mem_univ _⟩
  · intro _ _; exact mem_univ _
  · intro w _
    funext i
    simp only [toWord, mem_ofWord1, mem_ofWord2]
    obtain ⟨a, b⟩ := w i
    cases a <;> cases b <;> rfl
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    obtain ⟨h1, h2⟩ := hp
    refine Prod.ext ?_ ?_ <;> ext y <;>
      simp only [ofWord, toWord, mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq,
        Function.Embedding.coeFn_mk]
    · constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase (h1 hy))
        exact ⟨i, hy, rfl⟩
    · constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase (h2 hy))
        exact ⟨i, hy, rfl⟩
  · intro w _
    rw [T_ofWord]
    unfold cw wt
    rw [card_ofWord1, card_ofWord2]
    rfl

/-- **Lemma 4.** `O_n = 4 n! W_{n-1}` for `n ≥ 1`. -/
theorem lemma4 (n : ℕ) (hn : 0 < n) : O n = 4 * n.factorial * W (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Step4.O_eq hn, Nat.add_sub_cancel]
  have hz : ∀ A B : Finset (Fin (m + 1)), wA A B.card * ∑ z ∈ A ∩ B, Step4.T (fR A B) (univ.erase z) =
      ∑ z, (if z ∈ A then (if z ∈ B then wA A B.card * Step4.T (fR A B) (univ.erase z) else 0) else 0) := by
    intro A B
    rw [Finset.mul_sum, Finset.sum_ite_mem, univ_inter, Finset.sum_ite_mem]
  simp only [hz]
  rw [show ∀ F : Finset (Fin (m + 1)) → Finset (Fin (m + 1)) → Fin (m + 1) → ℤ,
      ∑ A, ∑ B, ∑ z, F A B z = ∑ z, ∑ A, ∑ B, F A B z from fun F => by
    rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]]
  simp only [reindex_z, per_z, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Phi_eq, Nat.factorial_succ]
  push_cast; ring

end Commutator84
