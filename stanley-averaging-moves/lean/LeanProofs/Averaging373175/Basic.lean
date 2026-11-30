import Mathlib

/-!
# MO 373175 (Stanley): averaging moves on a multiset of integers. Definitions.

Follows `mo-373175-averaging/PROOF.md`, "The procedure".

A state is a `Multiset ℤ`. A move picks two values `a ≠ b` of the same parity, both present, and
replaces one copy of each by two copies of `(a+b)/2`. A state is terminal when no move exists,
that is, when it has at most one value of each parity. `Reach k M M'` says that `k` legal moves lead
from `M` to `M'`. The start state is `M0 n = {1, ..., n}`.
-/

namespace Averaging373175

open Finset

/-- One averaging move `(a, b) ↦ ((a+b)/2, (a+b)/2)` (PROOF.md, "The procedure"). -/
def Step (M M' : Multiset ℤ) : Prop :=
  ∃ a b : ℤ, a ∈ M ∧ b ∈ M ∧ a ≠ b ∧ a % 2 = b % 2 ∧
    M' = (a + b) / 2 ::ₘ (a + b) / 2 ::ₘ (M.erase a).erase b

/-- `Reach k M M'`: a legal sequence of exactly `k` moves from `M` to `M'`. -/
inductive Reach : ℕ → Multiset ℤ → Multiset ℤ → Prop
  | refl (M : Multiset ℤ) : Reach 0 M M
  | step {k : ℕ} {M M' M'' : Multiset ℤ} : Step M M' → Reach k M' M'' → Reach (k + 1) M M''

/-- Terminal state: values of the same parity are equal (PROOF.md, "The procedure"). -/
def Terminal (M : Multiset ℤ) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a % 2 = b % 2 → a = b

/-- The start state `{1, ..., n}`. -/
def M0 (n : ℕ) : Multiset ℤ := (Icc (1 : ℤ) n).val

/-- The most moves, PROOF.md "Theorem". -/
def U (n : ℕ) : ℕ := if n % 2 = 1 then (n ^ 3 - n) / 24 else (n ^ 3 - 4 * n) / 24

/-- The least moves, PROOF.md "Theorem". -/
def L (n : ℕ) : ℕ := if n % 2 = 1 then (n - 1) / 2 else 2 * (n / 4)

/-- `Ψ = 4Φ = Σ (2x - (n+1))²` with `s = n + 1` (PROOF.md §1, scaled by 4 to avoid fractions). -/
def Psi (s : ℤ) (M : Multiset ℤ) : ℤ := (M.map fun x => (2 * x - s) ^ 2).sum

/-- The number `D` of distinct values (PROOF.md §3). -/
def D (M : Multiset ℤ) : ℕ := M.toFinset.card

/-! ### Basic facts -/

lemma terminal_iff_no_step (M : Multiset ℤ) : Terminal M ↔ ¬ ∃ M', Step M M' := by
  constructor
  · rintro h ⟨M', a, b, ha, hb, hab, hp, -⟩
    exact hab (h a ha b hb hp)
  · intro h a ha b hb hp
    by_contra hab
    exact h ⟨_, a, b, ha, hb, hab, hp, rfl⟩

/-- The state before a move splits as `a ::ₘ b ::ₘ R`. -/
lemma decomp {M : Multiset ℤ} {a b : ℤ} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b) :
    M = a ::ₘ b ::ₘ (M.erase a).erase b := by
  have hb' : b ∈ M.erase a := (Multiset.mem_erase_of_ne (Ne.symm hab)).2 hb
  rw [Multiset.cons_erase hb', Multiset.cons_erase ha]

lemma two_mul_mid {a b : ℤ} (h : a % 2 = b % 2) : 2 * ((a + b) / 2) = a + b := by
  omega

lemma Step.card_eq {M M' : Multiset ℤ} (h : Step M M') :
    Multiset.card M' = Multiset.card M := by
  obtain ⟨a, b, ha, hb, hab, -, rfl⟩ := h
  conv_rhs => rw [decomp ha hb hab]
  simp

lemma Step.sum_eq {M M' : Multiset ℤ} (h : Step M M') : M'.sum = M.sum := by
  obtain ⟨a, b, ha, hb, hab, hp, rfl⟩ := h
  conv_rhs => rw [decomp ha hb hab]
  simp only [Multiset.sum_cons]
  have := two_mul_mid hp
  ring_nf
  omega

lemma Reach.card_eq {k : ℕ} {M M' : Multiset ℤ} (h : Reach k M M') :
    Multiset.card M' = Multiset.card M := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, hs.card_eq]

lemma Reach.sum_eq {k : ℕ} {M M' : Multiset ℤ} (h : Reach k M M') : M'.sum = M.sum := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, hs.sum_eq]

lemma Reach.trans {k l : ℕ} {A B C : Multiset ℤ} (h₁ : Reach k A B) (h₂ : Reach l B C) :
    Reach (k + l) A C := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact Reach.step hs (ih h₂)

lemma Reach.snoc {k : ℕ} {A B C : Multiset ℤ} (h : Reach k A B) (hs : Step B C) :
    Reach (k + 1) A C :=
  h.trans (Reach.step hs (Reach.refl C))

/-! ### Sums over `{1, ..., n}` -/

lemma Icc_succ (n : ℕ) : Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Icc 1 (n : ℤ)) := by
  ext x; simp only [mem_Icc, mem_insert]; push_cast; omega

lemma sum_Icc_succ (f : ℤ → ℤ) (n : ℕ) :
    ∑ x ∈ Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ), f x = f ((n : ℤ) + 1) + ∑ x ∈ Icc (1 : ℤ) n, f x := by
  rw [Icc_succ, sum_insert]
  simp

lemma card_M0 (n : ℕ) : Multiset.card (M0 n) = n := by
  simp [M0]

lemma two_mul_sum_Icc (n : ℕ) : 2 * ∑ x ∈ Icc (1 : ℤ) n, x = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ, mul_add, ih]; push_cast; ring

lemma sum_M0 (n : ℕ) : 2 * (M0 n).sum = n * (n + 1) := by
  rw [← two_mul_sum_Icc, Finset.sum_eq_multiset_sum, Multiset.map_id']; rfl

end Averaging373175
