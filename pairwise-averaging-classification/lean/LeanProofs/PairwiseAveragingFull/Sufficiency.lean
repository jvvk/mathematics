import LeanProofs.PairwiseAveragingFull.Pairing
import LeanProofs.PairwiseAveragingFull.Five
import LeanProofs.PairwiseAveragingFull.Six

/-!
# Pairwise averaging: sufficiency

**Theorem** (report, "Setup for sufficiency"). For `n ≠ 3`, an integer list of length `n` with sum `0` that is
nonconstant modulo every odd prime dividing `n` is solvable.

Induction on `n`. Lengths `0` and `1` are constant. Otherwise pair the positions by the pairing lemma and average
every pair at once. For even `n ≠ 6` the result is a doubled list of length `n / 2` meeting the same condition
(`n / 2 ≠ 3`); for `n = 6` use `Six`; for `n = 5` use `Five`; for odd `n ≥ 7` use `OddCore`.
-/

namespace PairwiseAveragingFull

open Finset

theorem cong_equiv {σ τ : Type*} (p : ℕ) (f : τ → ℤ) (e : σ ≃ τ) : Cong p (f ∘ e) ↔ Cong p f := by
  constructor
  · intro h a b; have := h (e.symm a) (e.symm b); simpa using this
  · intro h a b; exact h _ _

/-- The odd primes dividing `n`. -/
def oddPrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (· ≠ 2)

theorem mem_oddPrimes {n p : ℕ} (hn : n ≠ 0) : p ∈ oddPrimes n ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  simp [oddPrimes, Nat.mem_primeFactors, hn, and_assoc, and_comm, and_left_comm]

theorem two_mul_add_one_lt (k : ℕ) (hk : 2 ≤ k) : 2 * k + 1 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The swap of the two members of every pair. -/
def flipAll {γ : Type*} {k : ℕ} : (Fin k × Bool) ⊕ γ → (Fin k × Bool) ⊕ γ
  | .inl (i, b) => .inl (i, !b)
  | .inr u => .inr u

theorem flipAll_flipAll {γ : Type*} {k : ℕ} (a : (Fin k × Bool) ⊕ γ) : flipAll (flipAll a) = a := by
  rcases a with ⟨i, b⟩ | u <;> simp [flipAll]

theorem sum_pairs {γ : Type*} [Fintype γ] {k : ℕ} (y : (Fin k × Bool) ⊕ γ → ℤ) :
    ∑ a, y a = ∑ i, out y (.inl i) + ∑ u, y (.inr u) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [out, Fintype.sum_bool, add_comm]

/-- **Sufficiency.** -/
theorem sufficiency : ∀ n, n ≠ 3 → ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ w : α → ℤ, ∑ a, w a = 0 → (∀ p, p.Prime → p ≠ 2 → p ∣ n → ¬ Cong p w) →
    Solvable (fun a => (w a : ℚ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn3 α _ _ hcard w hsum hgood
  -- lengths 0 and 1
  by_cases hn1 : n ≤ 1
  · refine solvable_of_const fun i j => ?_
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
    rw [Subsingleton.elim i j]
  have hn0 : n ≠ 0 := by omega
  set P := oddPrimes n
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have := (mem_oddPrimes hn0).mp hp; exact ⟨this.1, this.2.1⟩
  have hPd : ∀ p ∈ P, p ∣ n := fun p hp => ((mem_oddPrimes hn0).mp hp).2.2
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- even length `n = 2k`
    have hk1 : 1 ≤ k := by omega
    have hcardι : Fintype.card ((Fin k × Bool) ⊕ Empty) = Fintype.card α := by
      simp [hcard, hk]; ring
    let e : α ≃ (Fin k × Bool) ⊕ Empty := Fintype.equivOfCardEq hcardι.symm
    set y : (Fin k × Bool) ⊕ Empty → ℤ := w ∘ e.symm
    have hPk : ∀ p ∈ P, p ∣ k := by
      intro p hp
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes (hP p hp).1 Nat.prime_two).mpr (hP p hp).2
      exact h2.dvd_of_dvd_mul_left (by have := hPd p hp; rw [hk] at this; convert this using 1; ring)
    have h3P : 3 ^ P.card ≤ k := three_pow_card_le (by omega) hP hPk
    have hcardP : P.card < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (not_lt.mp hc)
      have := Nat.lt_pow_self (n := k) (show 1 < 3 by norm_num)
      omega
    have h4 : 2 ≤ P.card → 4 ≤ Fintype.card (Fin k) + Fintype.card Empty := by
      intro h2
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) h2
      simp; omega
    have hy : ∀ p ∈ P, ¬ Cong p y := fun p hp hc =>
      hgood p (hP p hp).1 (hP p hp).2 (hPd p hp) ((cong_equiv p w e.symm).mp hc)
    obtain ⟨π, hπ⟩ := pairing P hP hcardP h4 y hy
    set y' := y ∘ π
    set u : Fin k → ℤ := fun i => out y' (.inl i)
    have hsum' : ∑ i, u i = 0 := by
      have h1 := sum_pairs y'
      have h2 : ∑ a, y' a = ∑ a, w a := by
        simp only [y', y, Function.comp]
        rw [Equiv.sum_comp π (fun a => w (e.symm a)), Equiv.sum_comp e.symm w]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
      rw [← h1, h2, hsum]
    have hu : ∀ p, p.Prime → p ≠ 2 → p ∣ k → ¬ Cong p u := by
      intro p hp hp2 hpk hc
      have hpP : p ∈ P := (mem_oddPrimes hn0).mpr ⟨hp, hp2, hk ▸ dvd_add hpk hpk⟩
      apply hπ p hpP
      rintro (i | v) (j | v')
      · exact hc i j
      · exact v'.elim
      · exact v.elim
      · exact v.elim
    -- average every pair
    have hstep : Solvable (fun p : Fin k × Bool => (1 / 2 : ℚ) * u p.1) → Solvable (fun a => (w a : ℚ)) := by
      intro h
      have e1 : (fun a => (w a : ℚ)) ∘ e.symm ∘ π = fun a => (y' a : ℚ) := rfl
      rw [← solvable_comp_iff e.symm, ← solvable_comp_iff π]
      change Solvable (fun a => (y' a : ℚ))
      refine solvable_of_reachable (reachable_involution _ flipAll flipAll_flipAll) ?_
      have e2 : (fun a => ((y' a : ℚ) + y' (flipAll a)) / 2) =
          (fun p : Fin k × Bool => (1 / 2 : ℚ) * u p.1) ∘ Equiv.sumEmpty _ _ := by
        funext a
        rcases a with ⟨i, b⟩ | v
        · cases b <;> simp [flipAll, u, out] <;> ring
        · exact v.elim
      rw [e2, solvable_comp_iff]
      exact h
    apply hstep
    rw [solvable_smul_iff (by norm_num)]
    by_cases hk3 : k = 3
    · subst hk3
      exact six u hsum' (hu 3 Nat.prime_three (by norm_num) dvd_rfl)
    · apply solvable_double (w := fun i => (u i : ℚ))
      exact ih k (by omega) hk3 (Fin k) (Fintype.card_fin k) u hsum' hu
  · -- odd length `n = 2k + 1`
    have hk2 : 2 ≤ k := by omega
    have hcardι : Fintype.card (OddPos k) = Fintype.card α := by
      simp [OddPos, hcard, hk]; ring
    let e : α ≃ OddPos k := Fintype.equivOfCardEq hcardι.symm
    set y : OddPos k → ℤ := w ∘ e.symm
    have h3P : 3 ^ P.card ≤ 2 * k + 1 := three_pow_card_le (by omega) hP (fun p hp => hk ▸ hPd p hp)
    have hcardP : P.card < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (not_lt.mp hc)
      have := two_mul_add_one_lt k hk2
      omega
    have h4 : 2 ≤ P.card → 4 ≤ Fintype.card (Fin k) + Fintype.card Unit := by
      intro h2
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) h2
      simp; omega
    have hy : ∀ p ∈ P, ¬ Cong p y := fun p hp hc =>
      hgood p (hP p hp).1 (hP p hp).2 (hPd p hp) ((cong_equiv p w e.symm).mp hc)
    obtain ⟨π, hπ⟩ := pairing P hP hcardP h4 y hy
    set y' := y ∘ π
    set u : Fin k → ℤ := fun i => out y' (.inl i)
    have hsum' : ∑ i, u i + y' (.inr ()) = 0 := by
      have h1 := sum_pairs y'
      have h2 : ∑ a, y' a = ∑ a, w a := by
        simp only [y', y, Function.comp]
        rw [Equiv.sum_comp π (fun a => w (e.symm a)), Equiv.sum_comp e.symm w]
      simp only [Fintype.univ_unit, Finset.sum_singleton] at h1
      rw [← h1, h2, hsum]
    have hS : out y' (.inr ()) = S u := by
      simp only [out, S]; linarith
    -- the outputs are not all congruent modulo `p`, so neither are the pairs
    have hu : ∀ p, p.Prime → p ∣ 2 * k + 1 → ¬ AllCong p u := by
      intro p hp hpn hc
      have hp2 : p ≠ 2 := by
        rintro rfl
        omega
      have hpP : p ∈ P := (mem_oddPrimes hn0).mpr ⟨hp, hp2, hk ▸ hpn⟩
      apply hπ p hpP
      have hn' : ((2 * k + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
      have key : ∀ o, (out y' o : ZMod p) = u ⟨0, by omega⟩ := by
        rintro (i | v)
        · exact hc i _
        · cases v
          rw [hS]
          simp only [S]
          push_cast
          rw [Finset.sum_congr rfl (fun i _ => hc i ⟨0, by omega⟩)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast at hn'
          linear_combination (-(u ⟨0, by omega⟩ : ZMod p)) * hn'
      intro a b; rw [key a, key b]
    have hstep : Solvable (fun a => (1 / 2 : ℚ) * St u a) → Solvable (fun a => (w a : ℚ)) := by
      intro h
      rw [← solvable_comp_iff e.symm, ← solvable_comp_iff π]
      change Solvable (fun a => (y' a : ℚ))
      refine solvable_of_reachable (reachable_involution _ flipAll flipAll_flipAll) ?_
      have e2 : (fun a => ((y' a : ℚ) + y' (flipAll a)) / 2) = fun a => (1 / 2 : ℚ) * St u a := by
        funext a
        rcases a with ⟨i, b⟩ | v
        · cases b <;> simp [flipAll, u, out, St, Λ] <;> ring
        · rw [St_eq]
          simp only [flipAll, Λ_inr]
          rw [← hS]
          simp only [out]; push_cast; ring
      rw [e2]
      exact h
    apply hstep
    rw [solvable_smul_iff (by norm_num)]
    by_cases hk' : k = 2
    · subst hk'
      have h5 : ((u 0 : ℤ) : ZMod 5) ≠ u 1 := by
        intro h01
        apply hu 5 Nat.prime_five (by norm_num)
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h01]
      have := five (u 0) (u 1) h5
      convert this using 2
      funext i; fin_cases i <;> rfl
    · exact odd_core (by omega) u hu

end PairwiseAveragingFull
