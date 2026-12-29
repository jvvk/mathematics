import LeanProofs.PairwiseAveragingFull.Necessity
import LeanProofs.PairwiseAveragingFull.Sufficiency

/-!
# Finite pairwise averaging of rationals (MathOverflow 421671): the decision theorem

A move on a list of rationals picks two different positions and replaces both entries by their average; a list is
solvable if finitely many moves make all entries equal. Definitions and the three statements are in
`LeanProofs.PairwiseAveragingFull.Challenge`, which imports only Mathlib.

* `solvable_iff_span` (every `n ≠ 3`): solvable if and only if `2 ^ k * (mean - x 0)` lies in the `ℤ`-span of the
  differences `x i - x 0` for some `k`.
* `solvable_iff_oddPart_dvd` (normalised form): for integers with `z 0 = 0` and gcd `1`, solvable if and only if
  the odd part of `n` divides `∑ z`.
* `three_solvable_iff` (`n = 3`): solvable if and only if the entries form an arithmetic progression in some order.

The proof follows the report `route-r1-codex/report.md` (29 Dec 2026). Necessity: moves keep the sum and every
entry stays a dyadic point of `x 0 + span` (`Necessity`). Sufficiency: subtract the mean, scale to integers with
sum `0` that are nonconstant modulo every odd prime dividing `n`, then induct on the length (`Sufficiency`), using
the pairing lemma (`Pairing`), doubling for even lengths, five and six entries (`Five`, `Six`), and for odd
lengths at least seven the `L_d` chain on `ℤ/n`, the reflection, and binary reduction (`Circle`, `OddOps`,
`OddCore`). The report's length bound is not formalised.
-/

namespace PairwiseAveragingFull

open Finset

/-- An integer list with first entry `0` and gcd `1`, shifted and scaled by a power of two, is nonconstant modulo
every odd prime. -/
theorem not_cong_of_gcd {n : ℕ} [NeZero n] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b : Fin n → ℤ)
    (hb0 : b 0 = 0) (hg : univ.gcd b = 1) (e : ℕ) (N : ℤ) : ¬ Cong p (fun i => 2 ^ e * b i - N) := by
  haveI := Fact.mk hp
  intro hc
  have h2 : (2 : ZMod p) ^ e ≠ 0 := pow_ne_zero _ (two_ne_zero_zmod hp hp2)
  have hall : ∀ i, (b i : ZMod p) = 0 := by
    intro i
    have := hc i 0
    simp only at this
    rw [hb0] at this
    push_cast at this
    have : (2 : ZMod p) ^ e * b i = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2
  have hd : (p : ℤ) ∣ univ.gcd b :=
    Finset.dvd_gcd fun i _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hall i)
  rw [hg] at hd
  have := Int.eq_one_of_dvd_one (by positivity) hd
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A common denominator: `D (x i - x 0)` is an integer for every `i`. -/
theorem exists_common_den {n : ℕ} [NeZero n] (x : Fin n → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : Fin n → ℤ, ∀ i, (a i : ℚ) = D * (x i - x 0) := by
  set q := fun i => x i - x 0
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => (q i).num *
    ((∏ j, (q j).den) / (q i).den : ℕ), fun i => ?_⟩
  have hdvd : (q i).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨t, ht⟩ := hdvd
  have hden : (q i).den ≠ 0 := (q i).den_nz
  beta_reduce
  rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hden)]
  push_cast
  rw [← Rat.mul_den_eq_num (q i)]
  simp only [q]
  ring

/-- **Decision theorem, `n ≠ 3`.** -/
theorem solvable_iff_span (n : ℕ) [NeZero n] (h3 : n ≠ 3) (x : Fin n → ℚ) :
    Solvable x ↔ ∃ k : ℕ, (2 : ℚ) ^ k * ((∑ i, x i) / n - x 0) ∈
      Submodule.span ℤ (Set.range fun i => x i - x 0) := by
  constructor
  · intro h
    simpa using necessity 0 h
  rintro ⟨k, hk⟩
  by_cases hconst : ∀ i, x i = x 0
  · exact solvable_of_const fun i j => by rw [hconst i, hconst j]
  push Not at hconst
  obtain ⟨i₁, hi₁⟩ := hconst
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hk
  obtain ⟨D, hD, a, ha⟩ := exists_common_den x
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  obtain ⟨b, hb, hb1⟩ := Finset.extract_gcd a hne
  set g := (univ : Finset (Fin n)).gcd a
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hg0 : g ≠ 0 := by
    intro h0
    have : (a i₁ : ℚ) = 0 := by rw [hb i₁ (mem_univ _), h0]; simp
    rw [ha] at this
    exact hi₁ (by have := (mul_eq_zero.mp this).resolve_left hDq; linarith)
  have hb0 : b 0 = 0 := by
    have : (a 0 : ℚ) = 0 := by rw [ha]; simp
    have h' : a 0 = 0 := by exact_mod_cast this
    rw [hb 0 (mem_univ _)] at h'
    exact (mul_eq_zero.mp h').resolve_left hg0
  have hxb : ∀ i, x i = x 0 + g * b i / D := by
    intro i
    have := ha i
    rw [hb i (mem_univ _)] at this
    push_cast at this
    field_simp
    linarith
  set N : ℤ := ∑ i, c i * b i
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  -- `2 ^ k ∑ b = n N`
  have hkey : 2 ^ k * ∑ i, b i = n * N := by
    have hq : (2 : ℚ) ^ k * ((∑ i, x i) / n - x 0) = (2 : ℚ) ^ k * (g * (∑ i, b i) / (D * n)) := by
      congr 1
      rw [Finset.sum_congr rfl (fun i _ => hxb i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
      field_simp
      push_cast
      ring
    have hc' : ∑ i, c i • (x i - x 0) = g * N / D := by
      simp only [N, zsmul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [hxb i]; ring
    rw [hc, hq] at hc'
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have : ((2 ^ k * ∑ i, b i : ℤ) : ℚ) = ((n * N : ℤ) : ℚ) := by
      push_cast
      field_simp at hc'
      push_cast at hc'
      linear_combination hc'
    exact_mod_cast this
  set w : Fin n → ℤ := fun i => 2 ^ k * b i - N
  have hw : ∑ i, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, hkey, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  set C : ℚ := g / (D * 2 ^ k)
  have hC : C ≠ 0 := by
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    positivity
  have hx : x = fun i => C * (w i : ℚ) + (x 0 + C * N) := by
    funext i
    rw [hxb i]
    simp only [C, w]
    push_cast
    field_simp
    ring
  rw [hx, solvable_affine_iff hC]
  exact sufficiency n h3 (Fin n) (Fintype.card_fin n) w hw fun p hp hp2 _ =>
    not_cong_of_gcd hp hp2 b hb0 hb1 k N

/-- **Normalised form.** -/
theorem solvable_iff_oddPart_dvd (n : ℕ) [NeZero n] (h3 : n ≠ 3) (z : Fin n → ℤ) (hz0 : z 0 = 0)
    (hg : univ.gcd z = 1) :
    Solvable (fun i => (z i : ℚ)) ↔ ((n / 2 ^ n.factorization 2 : ℕ) : ℤ) ∣ ∑ i, z i := by
  set v := n.factorization 2
  set o := n / 2 ^ v
  have hn0 : n ≠ 0 := NeZero.ne n
  have hno : 2 ^ v * o = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  constructor
  · intro h
    obtain ⟨r, hr⟩ := necessity 0 h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hr
    simp only [Fintype.card_fin, hz0, Int.cast_zero, sub_zero, zsmul_eq_mul] at hc
    have hint : ((n * ∑ i, c i * z i : ℤ) : ℚ) = ((2 ^ r * ∑ i, z i : ℤ) : ℚ) := by
      push_cast
      rw [hc]
      field_simp
    have hint' : n * ∑ i, c i * z i = 2 ^ r * ∑ i, z i := by exact_mod_cast hint
    have hod : (o : ℤ) ∣ (∑ i, z i) * 2 ^ r := by
      have hon : (o : ℤ) ∣ n := ⟨2 ^ v, by rw [← hno]; push_cast; ring⟩
      rw [mul_comm, ← hint']
      exact Dvd.dvd.mul_right hon _
    have hcop : IsCoprime (o : ℤ) (2 ^ r) := by
      have h1 : Nat.Coprime o 2 := (Nat.coprime_ordCompl Nat.prime_two hn0).symm
      have := Nat.isCoprime_iff_coprime.mpr (h1.pow_right r)
      simpa using this
    exact hcop.dvd_of_dvd_mul_right hod
  · rintro ⟨m, hm⟩
    set w : Fin n → ℤ := fun i => 2 ^ v * z i - m
    have hw : ∑ i, w i = 0 := by
      simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← hno]; push_cast; ring
    have hC : (1 / 2 ^ v : ℚ) ≠ 0 := by positivity
    have hx : (fun i => (z i : ℚ)) = fun i => (1 / 2 ^ v : ℚ) * (w i : ℚ) + m / 2 ^ v := by
      funext i; simp only [w]; push_cast; field_simp; ring
    rw [hx, solvable_affine_iff hC]
    exact sufficiency n h3 (Fin n) (Fintype.card_fin n) w hw fun p hp hp2 _ =>
      not_cong_of_gcd hp hp2 z hz0 hg v m

/-- **Three entries.** -/
theorem three_solvable_iff (x : Fin 3 → ℚ) :
    Solvable x ↔ ∃ σ : Equiv.Perm (Fin 3), x (σ 1) - x (σ 0) = x (σ 2) - x (σ 1) :=
  (three_solvable_iff_mean x).trans (three_ap_iff_mean x).symm

/-! ### The statements of `Challenge` -/

theorem spanStatement_holds : SpanStatement := fun n _ h3 x => solvable_iff_span n h3 x

theorem normalisedStatement_holds : NormalisedStatement := fun n _ h3 z hz0 hg =>
  solvable_iff_oddPart_dvd n h3 z hz0 hg

theorem threeStatement_holds : ThreeStatement := three_solvable_iff

end PairwiseAveragingFull
