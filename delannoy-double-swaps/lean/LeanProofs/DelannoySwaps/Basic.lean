import Mathlib

/-!
# Delannoy's double exchanges (L'Intermédiaire Q1304, 1898)

Positions round a circle are `ZMod m`; `s i` exchanges the entries at positions `i` and `i + 1`, and a move is
`g p i = s i * s (i + p)`.

* `tele`: the product `g_i g_{i+p} ⋯ g_{i+(k-1)p}` telescopes to `s_i s_{i+kp}` (Lemma 3).
* `sq_identity`, `gen_identity`: with `X = s_0 s_d`, `Y = s_{d+1} s_{2d+1}`, `d ≥ 2` and `m ≥ 2d+3`,
  `(XY)^2 = (s_d s_{d+1})⁻¹` (the key step of Lemma 4).
* `rot_conj`: rotation conjugates `s i` to `s (i+1)`, so it permutes the moves.
* `closure_le_centralizer`, `three_cycle_not_mem`: for `m = 2n`, `p = n`, every reachable permutation commutes
  with the antipodal shift `j ↦ j + n`, and the 3-cycle `s_0 s_1` is not reachable (the obstruction in Theorem 1,
  part 1; Delannoy's belief fails).
-/

namespace DelannoySwaps

open Equiv

variable {m : ℕ}

/-- The exchange of the entries at positions `i` and `i + 1`. -/
def s (i : ZMod m) : Perm (ZMod m) := swap i (i + 1)

/-- Delannoy's move: exchange two neighbours and the two entries `p` places to their right. -/
def g (p i : ZMod m) : Perm (ZMod m) := s i * s (i + p)

theorem s_mul_self (i : ZMod m) : s i * s i = 1 := swap_mul_self _ _

/-- Lemma 3: the product of the moves at `i, i+p, …, i+(k-1)p` telescopes. -/
theorem tele (p i : ZMod m) (k : ℕ) :
    ((List.range k).map (fun j : ℕ => g p (i + (j : ZMod m) * p))).prod = s i * s (i + (k : ZMod m) * p) := by
  induction k with
  | zero => simp [s_mul_self]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, g]
    rw [mul_assoc, ← mul_assoc (s (i + (k : ZMod m) * p)), s_mul_self, one_mul]
    congr 2
    push_cast
    ring

/-- The group identity behind Lemma 4. -/
theorem sq_identity {G : Type*} [Group G] (a b c e : G) (hab : Commute a b) (hac : Commute a c)
    (hae : Commute a e) (heb : Commute e b) (hec : Commute e c) (ha : a * a = 1) (he : e * e = 1)
    (h3 : (b * c) ^ 3 = 1) : (a * b * c * e) ^ 2 = (b * c)⁻¹ := by
  have hE : Commute e (b * c) := heb.mul_right hec
  have hA : Commute a (b * c) := hab.mul_right hac
  have hx : Commute (b * c) (a * e) := (hA.mul_left hE).symm
  have h1 : a * b * c * e = a * e * (b * c) := by
    rw [mul_assoc a b c, mul_assoc a (b * c) e, ← hE.eq, ← mul_assoc]
  have hae1 : a * e * (a * e) = 1 := by
    rw [mul_assoc, ← mul_assoc e a e, ← hae.eq, mul_assoc a e e, he, mul_one, ha]
  rw [h1, sq, hx.mul_mul_mul_comm, hae1, one_mul]
  apply eq_inv_of_mul_eq_one_left
  rw [← h3, pow_succ, sq]

theorem swap_commute {α : Type*} [DecidableEq α] {a b c d : α} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : Commute (swap a b) (swap c d) := by
  ext x
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

theorem three_cycle_cube {α : Type*} [Fintype α] [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : (swap a b * swap b c) ^ 3 = 1 := by
  rw [swap_comm a b, ← Perm.IsThreeCycle.orderOf (Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac)]
  exact pow_orderOf_eq_one _

theorem natCast_ne {a b : ℕ} (hab : a < b) (hb : b < m) : (a : ZMod m) ≠ (b : ZMod m) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hab.trans hb), Nat.mod_eq_of_lt hb]
  omega

theorem add_natCast_ne (i : ZMod m) {a b : ℕ} (hab : a < b) (hb : b < m) :
    i + (a : ZMod m) ≠ i + (b : ZMod m) := fun h => natCast_ne hab hb (add_left_cancel h)

theorem s_nat (i : ℕ) : s (i : ZMod m) = swap (i : ZMod m) ((i + 1 : ℕ) : ZMod m) := by
  simp [s]

/-- Lemma 4, key step: `(XY)^2 = (s_d s_{d+1})⁻¹` for `X = s_0 s_d`, `Y = s_{d+1} s_{2d+1}`. -/
theorem gen_identity (d : ℕ) (hd : 2 ≤ d) (hm : 2 * d + 3 ≤ m) :
    (s ((0 : ℕ) : ZMod m) * s (d : ZMod m) * (s ((d + 1 : ℕ) : ZMod m) * s ((2 * d + 1 : ℕ) : ZMod m))) ^ 2 =
      (s (d : ZMod m) * s ((d + 1 : ℕ) : ZMod m))⁻¹ := by
  have : NeZero m := ⟨by omega⟩
  simp only [s_nat]
  have n : ∀ {a b : ℕ}, a < b → b < m → (a : ZMod m) ≠ (b : ZMod m) := fun h1 h2 => natCast_ne h1 h2
  rw [← mul_assoc]
  apply sq_identity
  · exact swap_commute (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))
      (n (by omega) (by omega))
  · exact swap_commute (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))
      (n (by omega) (by omega))
  · exact swap_commute (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))
      (n (by omega) (by omega))
  · exact (swap_commute (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))
      (n (by omega) (by omega))).symm
  · exact (swap_commute (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))
      (n (by omega) (by omega))).symm
  · exact swap_mul_self _ _
  · exact swap_mul_self _ _
  · exact three_cycle_cube (n (by omega) (by omega)) (n (by omega) (by omega)) (n (by omega) (by omega))

/-- Rotation by one place conjugates `s i` to `s (i + 1)`, so it permutes the moves. -/
theorem rot_conj (i : ZMod m) :
    Equiv.addRight (1 : ZMod m) * s i * (Equiv.addRight (1 : ZMod m))⁻¹ = s (i + 1) := by
  rw [s, ← swap_apply_apply]
  simp [s]

/-- The antipodal shift `j ↦ j + n` on `ZMod (2n)`. -/
def tau (n : ℕ) : Perm (ZMod (2 * n)) := Equiv.addRight (n : ZMod (2 * n))

theorem tau_conj_s (n : ℕ) (i : ZMod (2 * n)) : tau n * s i * (tau n)⁻¹ = s (i + (n : ZMod (2 * n))) := by
  rw [s, tau, ← swap_apply_apply]
  simp [s, add_right_comm]

theorem n_add_n (n : ℕ) : ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) = 0 := by
  rw [← two_mul]; exact_mod_cast ZMod.natCast_self (2 * n)

theorem s_commute_antipode (n : ℕ) (hn : 2 ≤ n) (i : ZMod (2 * n)) :
    Commute (s i) (s (i + (n : ZMod (2 * n)))) := by
  have e0 : s i = swap (i + ((0 : ℕ) : ZMod (2 * n))) (i + ((1 : ℕ) : ZMod (2 * n))) := by simp [s]
  have e1 : s (i + (n : ZMod (2 * n))) =
      swap (i + ((n : ℕ) : ZMod (2 * n))) (i + ((n + 1 : ℕ) : ZMod (2 * n))) := by
    simp [s, add_assoc]
  rw [e0, e1]
  exact swap_commute (add_natCast_ne i (by omega) (by omega)) (add_natCast_ne i (by omega) (by omega))
    (add_natCast_ne i (by omega) (by omega)) (add_natCast_ne i (by omega) (by omega))

/-- Each move `g_i = s_i s_{i+n}` commutes with the antipodal shift when `m = 2n`, `n ≥ 2`. -/
theorem move_commutes (n : ℕ) (hn : 2 ≤ n) (i : ZMod (2 * n)) :
    tau n * g (n : ZMod (2 * n)) i * (tau n)⁻¹ = g (n : ZMod (2 * n)) i := by
  have h : tau n * g (n : ZMod (2 * n)) i * (tau n)⁻¹ =
      (tau n * s i * (tau n)⁻¹) * (tau n * s (i + (n : ZMod (2 * n))) * (tau n)⁻¹) := by
    simp only [g]; group
  rw [h, tau_conj_s, tau_conj_s, add_assoc, n_add_n, add_zero, g]
  exact (s_commute_antipode n hn i).eq.symm

/-- Every permutation reachable by moves with `p = n` commutes with the antipodal shift. -/
theorem closure_le_centralizer (n : ℕ) (hn : 2 ≤ n) :
    Subgroup.closure (Set.range (g (n : ZMod (2 * n)))) ≤ Subgroup.centralizer {tau n} := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  rintro _ rfl
  have := move_commutes n hn i
  rw [mul_inv_eq_iff_eq_mul] at this
  exact this

/-- The 3-cycle `s_0 s_1` does not commute with the antipodal shift, so it is not reachable: Delannoy's
belief fails for `m = 2n`, `p = n`. -/
theorem three_cycle_not_mem (n : ℕ) (hn : 2 ≤ n) :
    s (0 : ZMod (2 * n)) * s 1 ∉ Subgroup.closure (Set.range (g (n : ZMod (2 * n)))) := by
  intro hmem
  have hc := Subgroup.mem_centralizer_iff.mp (closure_le_centralizer n hn hmem) (tau n) rfl
  have h0 := congrArg (fun f : Perm (ZMod (2 * n)) => f 0) hc
  simp only [Perm.mul_apply, tau, Equiv.coe_addRight, zero_add, s] at h0
  rw [one_add_one_eq_two] at h0
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    revert h0; decide
  · have ne : ∀ {a b : ℕ}, a < b → b < 2 * n → (a : ZMod (2 * n)) ≠ (b : ZMod (2 * n)) :=
      fun h1 h2 => natCast_ne h1 h2
    have h01 : (0 : ZMod (2 * n)) ≠ 1 := by simpa using ne (a := 0) (b := 1) (by omega) (by omega)
    have h02 : (0 : ZMod (2 * n)) ≠ 2 := by simpa using ne (a := 0) (b := 2) (by omega) (by omega)
    have hn0 : (n : ZMod (2 * n)) ≠ 0 := by simpa using (ne (a := 0) (b := n) (by omega) (by omega)).symm
    have hn1 : (n : ZMod (2 * n)) ≠ 1 := by simpa using (ne (a := 1) (b := n) (by omega) (by omega)).symm
    have hn2 : (n : ZMod (2 * n)) ≠ 2 := by simpa using (ne (a := 2) (b := n) (by omega) (by omega)).symm
    rw [swap_apply_of_ne_of_ne h01 h02, swap_apply_left, swap_apply_of_ne_of_ne hn1 hn2,
      swap_apply_of_ne_of_ne hn0 hn1] at h0
    exact h01 (by simpa using (add_eq_right.mp h0).symm)

end DelannoySwaps
