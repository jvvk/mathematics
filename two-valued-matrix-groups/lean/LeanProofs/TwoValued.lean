import LeanProofs.TwoValued.Cases
import LeanProofs.TwoValued.Counterexample
import LeanProofs.TwoValued.Sym

/-!
# Groups of two-valued matrices (MathOverflow 516032)

Let `G` be a group of real `n × n` matrices under multiplication, `n ≥ 2`, all of whose entries lie in a fixed set
`{a, b}`. The identity of `G` need not be the identity matrix. Must `G` embed in the symmetric group `S_n`?

* `embeds_of_nonneg`: yes for every `n` when `a, b ≥ 0` (P. Flor, Compositio Math. 21 (1969), Theorem 3).
* `embeds_of_prime`: yes for every prime `n`.
* `embeds_of_le_eight`: yes for every `2 ≤ n ≤ 8`.

The answer is no for `n = 64`, see `LeanProofs.TwoValued.Counterexample`. The other composite `n ≥ 9` with `a < 0 < b` are open. The hypothesis `2 ≤ n` is needed: `{1, -1}` is such a group for `n = 1`.
-/

namespace TwoValued

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- The mixed-sign case for the sizes treated. -/
theorem embeds_of_mixed (hn : 2 ≤ n) (hsize : n.Prime ∨ n ≤ 8) (h : IsTwoValued φ a b) (ha : a < 0) (hb : 0 < b) :
    EmbedsInSym G n := by
  have hab : a ≠ b := by linarith
  by_cases hr1 : 2 ^ (φ 1).rank ≤ n
  · exact h.embeds_of_rank hr1
  push Not at hr1
  have hr2 : 2 ≤ (φ 1).rank := by
    by_contra hlt
    have : (φ 1).rank = 0 ∨ (φ 1).rank = 1 := by omega
    rcases this with e | e <;> rw [e] at hr1 <;> omega
  obtain ⟨k, l, d, hka, hkb⟩ := exists_data (by rw [← h.mul, one_mul]) (h.val 1) ha hb hr2
  have hk := d.kpos
  have hl := d.lpos
  have hln := d.llt
  have htr := d.trace_le
  have hcop : IsCoprime (n : ℤ) l → EmbedsInSym G n := h.embeds_of_coprime d hka hkb hr2
  by_cases hp : n.Prime
  · refine hcop ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 fun hdvd ↦ ?_)
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have hn8 := hsize.resolve_left hp
  have hr2' : (2 : ℤ) ≤ (φ 1).rank := by exact_mod_cast hr2
  have hone : 4 ≤ (φ 1).rank → k = 1 := by
    intro h4
    have h4' : (4 : ℤ) ≤ (φ 1).rank := by exact_mod_cast h4
    have hn8' : (n : ℤ) ≤ 8 := by exact_mod_cast hn8
    by_contra hne
    have : 2 ≤ k := by omega
    nlinarith
  interval_cases n
  · exact absurd Nat.prime_two hp
  · exact absurd Nat.prime_three hp
  · -- size four
    have h3 : 3 ≤ (φ 1).rank := by
      by_contra hlt
      have e : (φ 1).rank = 2 := by omega
      rw [e] at hr1; omega
    have h3' : (3 : ℤ) ≤ (φ 1).rank := by exact_mod_cast h3
    have : l = 1 := by push_cast at htr; nlinarith
    exact hcop (this ▸ isCoprime_one_right)
  · exact absurd Nat.prime_five hp
  · -- size six
    by_cases h3 : (φ 1).rank = 3
    · rcases h.rank_three hab ha.ne hb.ne' h3 with h6 | h6
      · exact h.embeds_of_cols h6
      · exact h.embeds_of_rows h6
    have h4 : 4 ≤ (φ 1).rank := by
      by_contra hlt
      have e : (φ 1).rank = 2 := by omega
      rw [e] at hr1; omega
    obtain rfl := hone h4
    push_cast at htr hka hkb
    have hl2 : l = 1 ∨ l = 2 := by omega
    rcases hl2 with rfl | rfl
    · exact hcop isCoprime_one_right
    have hr4 : (φ 1).rank = 4 := by omega
    have htrace := d.tr
    rw [hr4] at htrace
    have hdiag : ∀ i, bits b (φ 1) i i = 1 := by
      intro i
      have h0 : ∑ i, (1 - bits b (φ 1) i i) = 0 := by
        rw [Finset.sum_sub_distrib, htrace]; simp
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by have := bits_le b (φ 1) i i; omega).1 h0 i
        (Finset.mem_univ _)
      omega
    refine six h (by push_cast at hka; linarith) (by push_cast at hkb; linarith) (fun g g' i j ↦ ?_) hr4 hdiag
    have := h.bits_mul (k := 1) (l := 2) (by norm_num) (by push_cast at hka ⊢; linarith)
          (by push_cast at hkb ⊢; linarith) g g' i j
    push_cast at this ⊢; linarith
  · exact absurd Nat.prime_seven hp
  · -- size eight
    have h4 : 4 ≤ (φ 1).rank := by
      by_contra hlt
      have e : (φ 1).rank = 2 ∨ (φ 1).rank = 3 := by omega
      rcases e with e | e <;> rw [e] at hr1 <;> omega
    obtain rfl := hone h4
    push_cast at htr hka hkb
    have hl4 : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    rcases hl4 with rfl | rfl | rfl | rfl
    · exact hcop isCoprime_one_right
    · refine eight h (by push_cast at hka; linarith) (by push_cast at hkb; linarith) (fun g g' i j ↦ ?_) h4 ?_
      · have := h.bits_mul (k := 1) (l := 2) (by norm_num) (by push_cast at hka ⊢; linarith)
          (by push_cast at hkb ⊢; linarith) g g' i j
        push_cast at this ⊢; linarith
      · have := d.tr; rw [mul_one] at this; exact this
    · exact hcop (by norm_num)
    · have ea : a = -1 / 2 := by push_cast at hka; linarith
      have eb : b = 1 / 2 := by push_cast at hkb; linarith
      subst ea eb
      exact eight_sym h (by omega)

/-- Groups of two-valued `n × n` matrices embed in `S_n` when `n ≥ 2` is prime or at most eight. -/
theorem embeds (hn : 2 ≤ n) (hsize : n.Prime ∨ n ≤ 8) (h : IsTwoValued φ a b) : EmbedsInSym G n := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact embeds_of_nonneg h ha hb
  · rcases ha.eq_or_lt with rfl | ha
    · exact embeds_of_nonpos h le_rfl hb.le
    · exact embeds_of_mixed hn hsize h.symm hb ha
  · rcases hb.eq_or_lt with rfl | hb
    · exact embeds_of_nonpos h ha.le le_rfl
    · exact embeds_of_mixed hn hsize h ha hb
  · exact embeds_of_nonpos h ha.le hb.le

/-- **Prime sizes.** -/
theorem embeds_of_prime (hp : n.Prime) (h : IsTwoValued φ a b) :
    ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f := embeds hp.two_le (Or.inl hp) h

/-- **Sizes two to eight.** -/
theorem embeds_of_le_eight (hn : 2 ≤ n) (hn8 : n ≤ 8) (h : IsTwoValued φ a b) :
    ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f := embeds hn (Or.inr hn8) h

end TwoValued
