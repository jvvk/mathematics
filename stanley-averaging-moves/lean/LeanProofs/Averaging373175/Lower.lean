import LeanProofs.Averaging373175.Basic

/-!
# MO 373175: the lower bound for L (PROOF.md §3)

`D` is the number of distinct values. A move drops `D` by at most 2; initially `D = n`, at the end
`D ≤ 2`, and for even `n` the final state is not constant (the mean is a half-integer), so `D = 2`.
For `n = 4k` one more move is needed: in a sequence where every move drops `D` by exactly 2, the
removed values are distinct original elements whose sum is even (it is a sum of `a + b = 2·mid`),
so the two survivors `p, q` have `p + q ≡ n(n+1)/2 ≡ 0 (mod 2)`, contradicting opposite parity.
-/

namespace Averaging373175

open Finset

/-- The shape of `toFinset` across a move: `M = a ::ₘ b ::ₘ R`, `M' ⊇ R`. -/
lemma Step.toFinset_shape {M M' : Multiset ℤ} (h : Step M M') :
    ∃ a b : ℤ, ∃ R : Multiset ℤ, a % 2 = b % 2 ∧
      M.toFinset = insert a (insert b R.toFinset) ∧ R.toFinset ⊆ M'.toFinset := by
  obtain ⟨a, b, ha, hb, hab, hp, rfl⟩ := h
  refine ⟨a, b, (M.erase a).erase b, hp, ?_, ?_⟩
  · conv_lhs => rw [decomp ha hb hab]
    simp [Multiset.toFinset_cons]
  · intro x hx
    simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hx ⊢
    exact Or.inr (Or.inr hx)

/-- PROOF.md §3: a move lowers `D` by at most 2. -/
lemma Step.D_le {M M' : Multiset ℤ} (h : Step M M') : D M ≤ D M' + 2 := by
  obtain ⟨a, b, R, -, h1, h2⟩ := h.toFinset_shape
  unfold D
  rw [h1]
  calc (insert a (insert b R.toFinset)).card ≤ (insert b R.toFinset).card + 1 := card_insert_le _ _
    _ ≤ R.toFinset.card + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ M'.toFinset.card + 2 := by have := card_le_card h2; omega

/-- The parity invariant of PROOF.md §3 ("`n = 4k` needs one more move"): the values removed so far,
`S0 - Σ (distinct values present)`, have even sum. -/
def Inv (S0 : ℤ) (M : Multiset ℤ) : Prop := Even (S0 - ∑ x ∈ M.toFinset, x)

/-- PROOF.md §3: a move that lowers `D` by exactly 2 removes two values `a, b` (with `a + b` even)
from the set of distinct values and adds none, so the invariant is kept. -/
lemma Step.inv_of_drop_two {S0 : ℤ} {M M' : Multiset ℤ} (h : Step M M') (hD : D M = D M' + 2)
    (hI : Inv S0 M) : Inv S0 M' := by
  obtain ⟨a, b, R, hp, h1, h2⟩ := h.toFinset_shape
  unfold D at hD
  rw [h1] at hD
  have c1 := card_insert_le a (insert b R.toFinset)
  have c2 := card_insert_le b R.toFinset
  have c3 := card_le_card h2
  have ha : a ∉ insert b R.toFinset := by
    intro hm; rw [card_insert_of_mem hm] at hD; omega
  have hb : b ∉ R.toFinset := by
    intro hm; have := card_insert_of_mem hm; omega
  have heq : R.toFinset = M'.toFinset := eq_of_subset_of_card_le h2 (by
    rw [card_insert_of_notMem ha, card_insert_of_notMem hb] at hD; omega)
  unfold Inv at hI ⊢
  rw [h1, sum_insert ha, sum_insert hb, heq] at hI
  rw [Int.even_iff] at hI ⊢
  omega

/-- PROOF.md §3: along `k` moves `D` drops by at most `2k`; if it drops by exactly `2k`, every move
dropped it by exactly 2, and the invariant is carried through. -/
lemma Reach.D_le_and_inv {k : ℕ} {A B : Multiset ℤ} (h : Reach k A B) :
    D A ≤ D B + 2 * k ∧ ∀ S0, D A = D B + 2 * k → Inv S0 A → Inv S0 B := by
  induction h with
  | refl => exact ⟨by simp, fun _ _ h => h⟩
  | step hs _ ih =>
    have := hs.D_le
    refine ⟨by omega, fun S0 hD hI => ih.2 S0 (by omega) (hs.inv_of_drop_two (by omega) hI)⟩

/-- PROOF.md §3: a terminal state has at most one value of each parity, so `D ≤ 2`. -/
lemma Terminal.D_le_two {M : Multiset ℤ} (h : Terminal M) : D M ≤ 2 := by
  unfold D
  have : M.toFinset.card ≤ ({0, 1} : Finset ℤ).card := by
    apply card_le_card_of_injOn (fun x => x % 2)
    · intro x _
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro x hx y hy hxy
      exact h x (Multiset.mem_toFinset.1 hx) y (Multiset.mem_toFinset.1 hy) hxy
  simpa using this

lemma D_M0 (n : ℕ) : D (M0 n) = n := by
  simp [D, M0]

/-- PROOF.md §3: for even `n > 0` the mean `(n+1)/2` is not an integer, so a state with the same
size and sum as `{1..n}` is not constant: `D ≥ 2`. -/
lemma two_le_D {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) {M : Multiset ℤ}
    (hc : Multiset.card M = n) (hs : 2 * M.sum = n * (n + 1)) : 2 ≤ D M := by
  by_contra hlt
  have hne : M ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨c, hcM⟩ := Multiset.exists_mem_of_ne_zero hne
  have hall : ∀ b ∈ M, b = c := by
    intro b hb
    have : M.toFinset.card ≤ 1 := by unfold D at hlt; omega
    exact card_le_one.1 this b (Multiset.mem_toFinset.2 hb) c (Multiset.mem_toFinset.2 hcM)
  have hrep : M = Multiset.replicate n c := Multiset.eq_replicate.2 ⟨hc, hall⟩
  rw [hrep, Multiset.sum_replicate, nsmul_eq_mul] at hs
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have : 2 * c = n + 1 := by
    apply mul_left_cancel₀ hn'
    linarith
  omega

/-- **Lower bound (PROOF.md §3).** Every complete sequence (ending in a terminal state) from
`{1, ..., n}` has at least `L(n)` moves. -/
theorem lower_bound {n k : ℕ} {M : Multiset ℤ} (h : Reach k (M0 n) M) (ht : Terminal M) :
    L n ≤ k := by
  obtain ⟨h1, h2⟩ := h.D_le_and_inv
  rw [D_M0] at h1
  have hD2 := ht.D_le_two
  unfold L
  split_ifs with hodd
  · omega
  · -- n even
    by_contra hk
    -- only `n = 4j` with `k = 2j - 1` survives the counting bound
    have hn4 : n % 4 = 0 := by omega
    have hn : 0 < n := by omega
    have hcard : Multiset.card M = n := by rw [h.card_eq, card_M0]
    have hsum : 2 * M.sum = n * (n + 1) := by rw [h.sum_eq, sum_M0]
    have hD : 2 ≤ D M := two_le_D hn (by omega) hcard hsum
    have hInv := h2 (∑ x ∈ Icc (1 : ℤ) n, x) (by rw [D_M0]; omega)
      (by simp [Inv, M0])
    -- the final distinct values are `{p, q}` with `p ≠ q` of opposite parity
    obtain ⟨p, q, hpq, hPQ⟩ := card_eq_two.1 (show M.toFinset.card = 2 by unfold D at hD hD2; omega)
    have hp : p ∈ M := Multiset.mem_toFinset.1 (by rw [hPQ]; simp)
    have hq : q ∈ M := Multiset.mem_toFinset.1 (by rw [hPQ]; simp)
    have hpar : p % 2 ≠ q % 2 := fun e => hpq (ht p hp q hq e)
    unfold Inv at hInv
    rw [hPQ, sum_pair hpq, Int.even_iff] at hInv
    have hS := two_mul_sum_Icc n
    obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
    push_cast at hS
    -- `Σ_{x=1}^{4j} x = 2j(4j+1)` is even
    have hS' : ∑ x ∈ Icc (1 : ℤ) ((4 * j : ℕ) : ℤ), x = 2 * j * (4 * j + 1) := by
      push_cast; linarith
    rw [hS'] at hInv
    have : (2 * (j : ℤ) * (4 * j + 1)) % 2 = 0 := by
      rw [show 2 * (j : ℤ) * (4 * j + 1) = 2 * (j * (4 * j + 1)) by ring]; simp
    omega

end Averaging373175
