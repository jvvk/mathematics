import LeanProofs.Commutator84.Basic

/-!
# Stanley's Problem 84: the telescope (Lemma 5 of the note)

A *marked word* of length `m` gives each position none, one or both of the marks `A` and `B` (here a pair of
booleans). `W m` is the signed size of the triples (marked word with `m` marks, cut, orders of the `A`- and
`B`-marks), with sign `(-1)` to the number of marks to the right of the cut. The orders are counted by their number,
`a! b!` for `a` marks `A` and `b` marks `B` (`wt`).

`telescope` is Lemma 5: for odd `n = m + 1`, `(n + 1) W_{n-1} = 2^n n!`. The proof counts the flagged set `𝒯` twice,
as in the note:

* `first_count`: flag `L` at `j` cancels flag `R` at `j + 1`; this is a telescoping sum, and the survivors give
  `2 V_n`;
* `second_count`: at a position with no mark or two marks the flags cancel; at a singly marked position, deleting it
  (`Fin.insertNth` read backwards) gives a triple counted by `W_{n-1}`, and re-inserting the mark into its order
  gives `a + 1` or `b + 1` choices, `n + 1` in all;
* `V_eq`: `V_n = ∑_a C(n,a) C(n,n-a) a! (n-a)!`, which is `V_closed` of `Basic.lean`.
-/

namespace Commutator84

open Finset

/-- The marks at one position: (has `A`, has `B`). -/
abbrev Mark := Bool × Bool

def ma (x : Mark) : ℕ := if x.1 then 1 else 0
def mb (x : Mark) : ℕ := if x.2 then 1 else 0
def mk (x : Mark) : ℕ := ma x + mb x

variable {m : ℕ}

def na (w : Fin m → Mark) : ℕ := ∑ i, ma (w i)
def nb (w : Fin m → Mark) : ℕ := ∑ i, mb (w i)

/-- The number of marks at positions `≥ k` (0-indexed), i.e. to the right of a cut after `k` positions. -/
def tail (w : Fin m → Mark) (k : ℕ) : ℕ := ∑ i, if k ≤ i.val then mk (w i) else 0

/-- Words with `m` marks in total, weighted by the number of orders of their marks. -/
def wt (w : Fin m → Mark) : ℤ := if na w + nb w = m then ((na w).factorial * (nb w).factorial : ℤ) else 0

/-- `W_m`: marked words with `m` marks, a cut `0 ≤ k ≤ m`, orders; sign `(-1)^(marks after the cut)`. -/
def W (m : ℕ) : ℤ := ∑ w : Fin m → Mark, wt w * ∑ k ∈ range (m + 1), (-1 : ℤ) ^ tail w k

/-- `V_n`: marked words of length `n` with `n` marks, with orders. -/
def V (m : ℕ) : ℤ := ∑ w : Fin m → Mark, wt w

lemma tail_zero (w : Fin m → Mark) : tail w 0 = na w + nb w := by
  simp [tail, na, nb, mk, Finset.sum_add_distrib]

lemma tail_top (w : Fin m → Mark) : tail w m = 0 := by
  simp only [tail]
  exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

lemma tail_succ (w : Fin m → Mark) (k : ℕ) (hk : k < m) :
    tail w k = mk (w ⟨k, hk⟩) + tail w (k + 1) := by
  simp only [tail]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hk⟩), if_pos le_rfl, add_left_cancel_iff,
    ← Finset.add_sum_erase _ (fun i : Fin m => if k + 1 ≤ i.val then mk (w i) else 0) (Finset.mem_univ ⟨k, hk⟩),
    if_neg (by simp), zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≠ ⟨k, hk⟩ := Finset.ne_of_mem_erase hi
  have : i.val ≠ k := fun h => this (Fin.ext h)
  by_cases h : k + 1 ≤ i.val
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-! ## First count: the telescope -/

/-- The signed size of `𝒯`: flag `L` at `j` has sign `(-1)^(marks after j)`, flag `R` has `-(-1)^(marks at or after j)`. -/
def T (m : ℕ) : ℤ :=
  ∑ w : Fin m → Mark, wt w * ∑ k ∈ range m, ((-1 : ℤ) ^ tail w (k + 1) - (-1 : ℤ) ^ tail w k)

lemma first_count (m : ℕ) (hm : Odd m) : T m = 2 * V m := by
  unfold T V
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_range_sub (fun k => (-1 : ℤ) ^ tail w k), tail_top, tail_zero, pow_zero]
  unfold wt
  split_ifs with h
  · rw [h, hm.neg_one_pow]; ring
  · simp

/-! ## Second count: delete a singly marked position -/

lemma flag_pair (w : Fin m → Mark) (k : ℕ) (hk : k < m) :
    (-1 : ℤ) ^ tail w (k + 1) - (-1 : ℤ) ^ tail w k =
      if mk (w ⟨k, hk⟩) = 1 then 2 * (-1 : ℤ) ^ tail w (k + 1) else 0 := by
  rw [tail_succ w k hk, pow_add]
  have h3 : mk (w ⟨k, hk⟩) ≤ 2 := by
    simp only [mk, ma, mb]; split_ifs <;> omega
  rcases Nat.lt_or_ge (mk (w ⟨k, hk⟩)) 3 with h | h
  · interval_cases hc : mk (w ⟨k, hk⟩) <;> simp <;> ring
  · omega

lemma na_insert (p : Fin (m + 1)) (x : Mark) (w : Fin m → Mark) : na (Fin.insertNth p x w) = ma x + na w := by
  simp [na, Fin.sum_univ_succAbove _ p]

lemma nb_insert (p : Fin (m + 1)) (x : Mark) (w : Fin m → Mark) : nb (Fin.insertNth p x w) = mb x + nb w := by
  simp [nb, Fin.sum_univ_succAbove _ p]

lemma tail_insert (p : Fin (m + 1)) (x : Mark) (w : Fin m → Mark) :
    tail (Fin.insertNth p x w) (p.val + 1) = tail w p.val := by
  simp only [tail]
  rw [Fin.sum_univ_succAbove _ p, Fin.insertNth_apply_same, if_neg (by omega), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.insertNth_apply_succAbove]
  have : (p.val + 1 ≤ (p.succAbove i).val) ↔ p.val ≤ i.val := by
    rcases lt_or_ge i.castSucc p with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.coe_castSucc]
      have : i.val < p.val := h
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
      have : p.val ≤ i.val := h
      omega
  by_cases h : p.val ≤ i.val
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

/-- Re-inserting the deleted mark into its order: `(a+1)! b! + a! (b+1)! = (a+b+2) a! b!`. -/
lemma insert_orders (p : Fin (m + 1)) (w : Fin m → Mark) :
    ∑ x : Mark, (if mk x = 1 then wt (Fin.insertNth p x w) else 0) = (m + 2) * wt w := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, na_insert, nb_insert, mk, ma, mb]
  simp only [if_true, if_false, Bool.false_eq_true]
  norm_num
  by_cases h : na w + nb w = m
  · rw [if_pos (by omega), if_pos (by omega), if_pos h]
    rw [add_comm 1 (na w), add_comm 1 (nb w), Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [show (m : ℤ) = na w + nb w by exact_mod_cast h.symm]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg h]; ring

/-- One position `p`: the singly marked words, with the mark at `p` deleted. -/
lemma second_count_at (p : Fin (m + 1)) :
    ∑ w : Fin (m + 1) → Mark, wt w * (if mk (w p) = 1 then 2 * (-1 : ℤ) ^ tail w (p.val + 1) else 0) =
      2 * (m + 2) * ∑ w : Fin m → Mark, wt w * (-1 : ℤ) ^ tail w p.val := by
  rw [← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Mark) p) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, tail_insert]
  have := insert_orders p w
  calc ∑ x : Mark, wt (Fin.insertNth p x w) * (if mk x = 1 then 2 * (-1 : ℤ) ^ tail w p.val else 0)
      = (∑ x : Mark, (if mk x = 1 then wt (Fin.insertNth p x w) else 0)) * (2 * (-1 : ℤ) ^ tail w p.val) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    _ = 2 * (m + 2) * (wt w * (-1 : ℤ) ^ tail w p.val) := by rw [this]; ring

lemma second_count (m : ℕ) : T (m + 1) = 2 * (m + 2) * W m := by
  have step1 : T (m + 1) = ∑ p : Fin (m + 1), ∑ w : Fin (m + 1) → Mark,
      wt w * (if mk (w p) = 1 then 2 * (-1 : ℤ) ^ tail w (p.val + 1) else 0) := by
    unfold T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [flag_pair w p.val p.isLt]
  rw [step1, Finset.sum_congr rfl fun p _ => second_count_at p, ← Finset.mul_sum, W]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => wt w * (-1 : ℤ) ^ tail w k)]

/-- Choosing a set of positions: a sum over `Fin n → Bool` grouped by the number of `true`s. -/
lemma sum_bool_fun (n : ℕ) (F : ℕ → ℤ) :
    ∑ f : Fin n → Bool, F (∑ i, if f i then 1 else 0) = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * F k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun f => univ.filter fun i => f i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun f => by funext i; simp
      right_inv := fun S => by ext; simp }
  rw [Fintype.sum_equiv e _ (fun S => F S.card) (fun f => by
    show F _ = F (univ.filter fun i => f i = true).card
    rw [Finset.card_filter])]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp [nsmul_eq_mul]

/-- `V_n = ∑_a C(n,a) C(n,n-a) a! (n-a)! = 2^n n!`: choose the `A`-positions and the `B`-positions. -/
lemma V_eq (n : ℕ) : V n = 2 ^ n * n.factorial := by
  let c : (Fin n → Bool) → ℕ := fun f => ∑ i, if f i then 1 else 0
  let G : ℕ → ℕ → ℤ := fun j k => if j + k = n then ((j.factorial * k.factorial : ℕ) : ℤ) else 0
  have h0 : V n = ∑ f : Fin n → Bool, ∑ g : Fin n → Bool, G (c f) (c g) := by
    unfold V
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)) _ _
      fun w => ?_)
    simp only [wt, na, nb, ma, mb, G, c, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
    push_cast; rfl
  have h1 : ∑ f : Fin n → Bool, ∑ g : Fin n → Bool, G (c f) (c g) =
      ∑ j ∈ range (n + 1), (n.choose j : ℤ) * ∑ k ∈ range (n + 1), (n.choose k : ℤ) * G j k := by
    calc ∑ f : Fin n → Bool, ∑ g : Fin n → Bool, G (c f) (c g)
        = ∑ f : Fin n → Bool, ∑ k ∈ range (n + 1), (n.choose k : ℤ) * G (c f) k :=
          Finset.sum_congr rfl fun f _ => sum_bool_fun n (G (c f))
      _ = _ := sum_bool_fun n (fun j => ∑ k ∈ range (n + 1), (n.choose k : ℤ) * G j k)
  have h2 : ∀ j ∈ range (n + 1), (n.choose j : ℤ) * ∑ k ∈ range (n + 1), (n.choose k : ℤ) * G j k =
      ((n.choose j * n.choose (n - j) * j.factorial * (n - j).factorial : ℕ) : ℤ) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [Finset.sum_eq_single (n - j)]
    · simp only [G]; rw [if_pos (by omega)]; push_cast; ring
    · intro k _ hk; simp only [G]; rw [if_neg (by omega)]; simp
    · intro h; simp at h
  rw [h0, h1, Finset.sum_congr rfl h2, ← Nat.cast_sum, V_closed]
  push_cast; ring

/-- **Lemma 5 of the note.** For odd `n = m + 1`, `(n + 1) W_{n-1} = 2^n n!`. -/
theorem telescope (m : ℕ) (hm : Odd (m + 1)) : ((m + 1 : ℕ) + 1 : ℤ) * W m = 2 ^ (m + 1) * (m + 1).factorial := by
  have h := (first_count (m + 1) hm).symm.trans (second_count m)
  rw [V_eq] at h
  push_cast
  linarith

end Commutator84
