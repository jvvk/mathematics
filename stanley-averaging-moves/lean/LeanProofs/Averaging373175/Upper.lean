import LeanProofs.Averaging373175.Basic

/-!
# MO 373175: the upper bound for U (PROOF.md §1)

The potential is `Ψ = 4Φ = Σ (2x - (n+1))²`. A move `(a, b)` lowers it by exactly `2(a-b)² ≥ 8`
(PROOF.md: `Φ` drops by `(a-b)²/2 ≥ 2`). `Ψ({1..n}) = (n³ - n)/3`, `Ψ ≥ 0`, and for even `n`
every term is an odd square, so `Ψ(final) ≥ n`. Hence every legal sequence has at most `U(n)` moves.
-/

namespace Averaging373175

open Finset

/-- PROOF.md §1: a move `(a, b)` lowers `Ψ = 4Φ` by exactly `2(a-b)²`. -/
theorem psi_step {s : ℤ} {M : Multiset ℤ} {a b : ℤ} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b)
    (hp : a % 2 = b % 2) :
    Psi s M = Psi s ((a + b) / 2 ::ₘ (a + b) / 2 ::ₘ (M.erase a).erase b) + 2 * (a - b) ^ 2 := by
  conv_lhs => rw [decomp ha hb hab]
  have h2 := two_mul_mid hp
  simp only [Psi, Multiset.map_cons, Multiset.sum_cons]
  have : (2 * ((a + b) / 2) - s) = a + b - s := by rw [h2]
  rw [this]
  ring

/-- PROOF.md §1: same parity and `a ≠ b` give `|a - b| ≥ 2`, so the drop `2(a-b)²` is at least 8. -/
lemma sq_sub_ge_four {a b : ℤ} (hab : a ≠ b) (hp : a % 2 = b % 2) : 4 ≤ (a - b) ^ 2 := by
  have h : 2 ≤ |a - b| := by
    rcases le_or_gt a b with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have h0 : (0 : ℤ) ≤ |a - b| := abs_nonneg _
  have : (2 : ℤ) ^ 2 ≤ |a - b| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at this
  linarith

/-- PROOF.md §1: each move lowers `Ψ` by at least 8 (`Φ` by at least 2). -/
lemma Step.psi_drop {s : ℤ} {M M' : Multiset ℤ} (h : Step M M') : Psi s M' + 8 ≤ Psi s M := by
  obtain ⟨a, b, ha, hb, hab, hp, rfl⟩ := h
  rw [psi_step ha hb hab hp]
  have := sq_sub_ge_four hab hp
  linarith

/-- PROOF.md §1: along `k` moves `Ψ` drops by at least `8k`. -/
lemma Reach.psi_drop {s : ℤ} {k : ℕ} {M M' : Multiset ℤ} (h : Reach k M M') :
    Psi s M' + 8 * k ≤ Psi s M := by
  induction h with
  | refl => simp
  | step hs _ ih => have := hs.psi_drop (s := s); push_cast; linarith

lemma psi_nonneg (s : ℤ) (M : Multiset ℤ) : 0 ≤ Psi s M :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity

/-- PROOF.md §1: for `n` even the mean `(n+1)/2` is a half-integer, so each term `(2x - (n+1))²`
is an odd square, at least 1, and `Ψ ≥ card`. -/
lemma psi_ge_card {s : ℤ} (hs : s % 2 = 1) (M : Multiset ℤ) : (Multiset.card M : ℤ) ≤ Psi s M := by
  unfold Psi
  have : ∀ x ∈ M, (1 : ℤ) ≤ (2 * x - s) ^ 2 := by
    intro x _
    have hne : 2 * x - s ≠ 0 := by omega
    have := sq_pos_of_ne_zero hne
    omega
  calc (Multiset.card M : ℤ) = (M.map fun _ => (1 : ℤ)).sum := by simp
    _ ≤ (M.map fun x => (2 * x - s) ^ 2).sum := Multiset.sum_map_le_sum_map _ _ this

/-- PROOF.md §1: `Φ({1..n}) = (n³-n)/12`, i.e. `3 Ψ({1..n}) = n³ - n`. -/
lemma three_psi_M0 (n : ℕ) : 3 * Psi ((n : ℤ) + 1) (M0 n) = (n : ℤ) ^ 3 - n := by
  have key : ∀ (s : ℤ) (k : ℕ), 3 * ∑ x ∈ Icc (1 : ℤ) k, (2 * x - s) ^ 2 =
      2 * k * (k + 1) * (2 * k + 1) - 6 * s * k * (k + 1) + 3 * k * s ^ 2 := by
    intro s k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ, mul_add, ih]; push_cast; ring
  have : Psi ((n : ℤ) + 1) (M0 n) = ∑ x ∈ Icc (1 : ℤ) n, (2 * x - ((n : ℤ) + 1)) ^ 2 := rfl
  rw [this, key]
  ring

/-- PROOF.md §1, the inequality behind `U(n) ≤ (n³-n)/24` (n odd) and `(n³-4n)/24` (n even):
`24 k ≤ n³ - n`, and `24 k ≤ n³ - 4n` when `n` is even. -/
theorem twentyfour_mul_le {n k : ℕ} {M : Multiset ℤ} (h : Reach k (M0 n) M) :
    24 * (k : ℤ) ≤ (n : ℤ) ^ 3 - n ∧ (n % 2 = 0 → 24 * (k : ℤ) ≤ (n : ℤ) ^ 3 - 4 * n) := by
  have hd := h.psi_drop (s := (n : ℤ) + 1)
  have h3 := three_psi_M0 n
  refine ⟨by have := psi_nonneg ((n : ℤ) + 1) M; linarith, fun he => ?_⟩
  have hc := psi_ge_card (s := (n : ℤ) + 1) (by omega) M
  rw [h.card_eq, card_M0] at hc
  linarith

/-- **Upper bound (PROOF.md §1).** Every legal move sequence from `{1, ..., n}`, complete or not,
has at most `U(n)` moves. -/
theorem upper_bound {n k : ℕ} {M : Multiset ℤ} (h : Reach k (M0 n) M) : k ≤ U n := by
  obtain ⟨h1, h2⟩ := twentyfour_mul_le h
  have hn3 : n ≤ n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  unfold U
  split_ifs with hodd
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ((n ^ 3 - n : ℕ) : ℤ) = (n : ℤ) ^ 3 - n := by push_cast [Nat.cast_sub hn3]; ring
    omega
  · have he : n % 2 = 0 := by omega
    have h2 := h2 he
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n <;> (simp_all; try omega)
    · have h4 : 4 * n ≤ n ^ 3 := by
        calc 4 * n ≤ n * n * n := by
              have : 4 ≤ n * n := by nlinarith
              nlinarith
          _ = n ^ 3 := by ring
      have : ((n ^ 3 - 4 * n : ℕ) : ℤ) = (n : ℤ) ^ 3 - 4 * n := by
        push_cast [Nat.cast_sub h4]; ring
      omega

end Averaging373175
