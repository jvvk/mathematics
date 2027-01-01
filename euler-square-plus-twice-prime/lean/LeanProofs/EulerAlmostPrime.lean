import Mathlib

/-!
# Euler's 8n+3 problem: every N ≡ 3 (mod 8), N ≥ 11, is a² + 2m with Ω(m) ≤ 4

Euler (letter to Goldbach, 6 May 1747) conjectured that every N ≡ 3 (mod 8) is a² + 2p with p prime.
The almost-prime theorem `euler_four` is the logical skeleton of Theorem 4 of the paper
(paper/euler.tex, Section 10 and Appendix A.3).

What this file proves, and what it takes as hypotheses (house rule: cite or formalise).

Proved here, with no hypotheses:
* `three_mod_eight_mod_four`, `two_mul_half`: the local facts of Section 10.2 (m ≡ 1 mod 4, N - a² even).
* `card_sq_roots_le_two`, `card_sq_roots_le_one`: at most two (one if p ∣ N) classes k mod p with
  p ∣ N - (2k+1)², the "two classes per prime" of Section 10.2.
* `kuhn_identity`: ∑_{p^v ∥ m} v·(1 - log p / Lam) = Ω(m) - log m / Lam.
* `charge_lower`: the pointwise weighted-sieve inequality (10.9) of Section 10.8 (and its unweighted form in Section 10.3).
* `exists_good_of_large`: from the analytic inequality of Section 10.8 (`LargeCertificate`) to Ω(m) ≤ 4.
* `exists_good_of_middle`: from the interval-sieve bounds of Section 10.3 (`MiddleCertificate`) to Ω(m) ≤ 4.
* `block_cover`, `small_to_middle`, `middle_to_large`: the three ranges cover every N ≥ 11.

Hypotheses of `euler_four` (not formalised):
* `DirectCheck`: every N ≡ 3 mod 8 with 11 ≤ N ≤ 13·10⁹ has the form. Certified by `three.c`
  (Section 10.3 and Appendix A.3, output `checked=1624999999`), rechecked by an independent program. Left to the
  program: a finite search, which house rule 2 keeps out of the kernel.
* `MiddleCertificate N i` for the 347 blocks q^i ≤ X ≤ q^(i+20) (q = 101/100, i = 1100, ..., 8020):
  survivor lower bound G·X and charge upper bound T·X with T < (5 - θ)·G. Proved in Section 10.3 by the
  recursion of `prior.py` (output `R = 5 blocks = 347 max = (49914, ...)`).
* `LargeCertificate N` for log X ≥ 79.75: the smooth weighted inequality of Sections 10.4-10.8,
  proved there by the Fourier estimate (10.3), the Poisson law, the error tables and the certificate of
  `large.cpp` (minimum margin 0.002635508284 over 183 blocks). It uses one external estimate,
  Dudek-Johnston, arXiv:2501.18048v3, Lemma A.1 (checked by Claude: (A.2) is Vanlalngaia 2017
  Thm 5; (A.1) recomputed over [2, 4·10⁹]).

The certificates are stated with Lean-defined objects (the candidates a, m = (N - a²)/2, its
factorisation), so the deduction from the numbers to Ω(m) ≤ 4 is checked here, not assumed.
Here X = √N / 2, as in the paper.
-/

namespace EulerAlmostPrime

open ArithmeticFunction Real Finset

/-- N = a² + 2m with a odd, a² < N and Ω(m) ≤ r. -/
def EulerForm (r N : ℕ) : Prop :=
  ∃ a m : ℕ, Odd a ∧ a ^ 2 < N ∧ N = a ^ 2 + 2 * m ∧ cardFactors m ≤ r

/-- The m attached to the odd number a. -/
def mOf (N a : ℕ) : ℕ := (N - a ^ 2) / 2

/-! ## Local facts (paper, Section 10.2) -/

lemma odd_sq_mod_eight {a : ℕ} (ha : Odd a) : ∃ u, a ^ 2 = 8 * u + 1 := by
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨u, hu⟩ := Nat.even_mul_succ_self t
  exact ⟨u, by nlinarith [hu]⟩

theorem three_mod_eight_mod_four {N a m : ℕ} (hN : N % 8 = 3) (ha : Odd a)
    (h : N = a ^ 2 + 2 * m) : m % 4 = 1 := by
  obtain ⟨u, hu⟩ := odd_sq_mod_eight ha
  omega

theorem two_mul_half {N a : ℕ} (hN : N % 8 = 3) (ha : Odd a) (hlt : a ^ 2 < N) :
    N = a ^ 2 + 2 * mOf N a := by
  obtain ⟨u, hu⟩ := odd_sq_mod_eight ha
  unfold mOf; omega

lemma mOf_ne_zero {N a : ℕ} (hN : N % 8 = 3) (ha : Odd a) (hlt : a ^ 2 < N) : mOf N a ≠ 0 := by
  have := two_mul_half hN ha hlt
  intro h0; rw [h0] at this; omega

/-- For an odd prime p, at most two classes k mod p have (2k+1)² = N in ZMod p. -/
theorem card_sq_roots_le_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (N : ZMod p) :
    (univ.filter (fun k : ZMod p => (2 * k + 1) ^ 2 = N)).card ≤ 2 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  set f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C N
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) N
  have hinj : Function.Injective (fun k : ZMod p => 2 * k + 1) := by
    intro x y hxy
    have : 2 * x = 2 * y := by simpa using hxy
    exact mul_left_cancel₀ h2 this
  calc (univ.filter (fun k : ZMod p => (2 * k + 1) ^ 2 = N)).card
      = ((univ.filter (fun k : ZMod p => (2 * k + 1) ^ 2 = N)).image
          (fun k => 2 * k + 1)).card := (card_image_of_injective _ hinj).symm
    _ ≤ f.roots.toFinset.card := by
        apply card_le_card
        intro x hx
        simp only [mem_image, mem_filter, mem_univ, true_and] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
        simp [f, hk]
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ = 2 := Polynomial.natDegree_X_pow_sub_C N

/-- If p ∣ N there is only one class. -/
theorem card_sq_roots_le_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (univ.filter (fun k : ZMod p => (2 * k + 1) ^ 2 = 0)).card ≤ 1 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  apply card_le_one.2
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and, pow_eq_zero_iff (two_ne_zero)] at hx hy
  have : 2 * x = 2 * y := by linear_combination hx - hy
  exact mul_left_cancel₀ h2 this

/-! ## The Kuhn weight identity and inequality (9) -/

lemma cast_cardFactors (m : ℕ) :
    (cardFactors m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, ← Nat.support_factorization]
  push_cast; rfl

lemma log_eq_sum (m : ℕ) (hm : m ≠ 0) :
    Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

/-- ∑_{p^v ∥ m} v (1 - log p / Lam) = Ω(m) - log m / Lam. -/
theorem kuhn_identity (m : ℕ) (hm : m ≠ 0) (Lam : ℝ) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * (1 - Real.log p / Lam) =
      cardFactors m - Real.log m / Lam := by
  rw [cast_cardFactors, log_eq_sum m hm, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

/-- The charge of m: its distinct prime factors outside the prefix `P` with log p < Lam. -/
noncomputable def charge (P : Finset ℕ) (Lam : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors with (p ∉ P ∧ Real.log p < Lam), (1 - Real.log p / Lam)

lemma charge_nonneg (P : Finset ℕ) {Lam : ℝ} (hLam : 0 < Lam) (m : ℕ) : 0 ≤ charge P Lam m := by
  unfold charge
  refine sum_nonneg fun p hp => ?_
  rw [mem_filter] at hp
  have : Real.log p / Lam < 1 := (div_lt_one hLam).2 hp.2.2
  linarith

/-- Inequality (10.9) of the paper, Section 10.8 (multiplicity form): the weight of the charge primes is at
least Ω(m) - θ minus the weight of the prefix primes dividing m. -/
theorem charge_lower_mult (m : ℕ) (hm : m ≠ 0) (P : Finset ℕ) {Lam θ : ℝ} (hLam : 0 < Lam)
    (hθ : Real.log m < θ * Lam) :
    (cardFactors m : ℝ) - θ -
        ∑ p ∈ m.primeFactors with p ∈ P, (m.factorization p : ℝ) * (1 - Real.log p / Lam) ≤
      ∑ p ∈ m.primeFactors with (p ∉ P ∧ Real.log p < Lam),
        (m.factorization p : ℝ) * (1 - Real.log p / Lam) := by
  set g : ℕ → ℝ := fun p => (m.factorization p : ℝ) * (1 - Real.log p / Lam)
  have hid := kuhn_identity m hm Lam
  have hsplit := sum_filter_add_sum_filter_not m.primeFactors (· ∈ P) g
  have hsplit2 := sum_filter_add_sum_filter_not (m.primeFactors.filter (· ∉ P))
    (fun p => Real.log p < Lam) g
  rw [filter_filter] at hsplit2
  have hneg : ∑ p ∈ (m.primeFactors.filter (· ∉ P)).filter
      (fun p : ℕ => ¬ Real.log (p : ℝ) < Lam), g p ≤ 0 := by
    refine sum_nonpos fun p hp => ?_
    rw [mem_filter] at hp
    have h1 : 1 ≤ Real.log p / Lam := (le_div_iff₀ hLam).2 (by linarith [not_lt.1 hp.2])
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hθ' : Real.log m / Lam < θ := (div_lt_iff₀ hLam).2 hθ
  have : ∑ p ∈ m.primeFactors, g p = cardFactors m - Real.log m / Lam := hid
  linarith

/-- Inequality (9) with the charge counted once per distinct prime: valid when no charge prime
divides m twice. -/
theorem charge_lower (m : ℕ) (hm : m ≠ 0) (P : Finset ℕ) {Lam θ : ℝ} (hLam : 0 < Lam)
    (hθ : Real.log m < θ * Lam)
    (hsq : ∀ p ∈ m.primeFactors, p ∉ P → Real.log p < Lam → ¬ p ^ 2 ∣ m) :
    (cardFactors m : ℝ) - θ -
        ∑ p ∈ m.primeFactors with p ∈ P, (m.factorization p : ℝ) * (1 - Real.log p / Lam) ≤
      charge P Lam m := by
  refine (charge_lower_mult m hm P hLam hθ).trans (le_of_eq ?_)
  unfold charge
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  have hpr := Nat.prime_of_mem_primeFactors hp.1
  have hpos : 0 < m.factorization p :=
    hpr.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp.1)
  have hle : m.factorization p < 2 := by
    by_contra h
    exact hsq p hp.1 hp.2.1 hp.2.2
      ((hpr.pow_dvd_iff_le_factorization hm).2 (by omega))
  have : m.factorization p = 1 := by omega
  simp [this]

/-! ## Weighted averaging -/

theorem exists_lt_of_weighted_sum {ι : Type*} (s : Finset ι) (K L R : ι → ℝ)
    (hK : ∀ i ∈ s, 0 ≤ K i) (h : ∑ i ∈ s, K i * R i < ∑ i ∈ s, K i * L i) :
    ∃ i ∈ s, 0 < K i ∧ R i < L i := by
  by_contra hno
  push Not at hno
  refine (not_le.2 h) (sum_le_sum fun i hi => ?_)
  rcases (hK i hi).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left (hno i hi hpos) hpos.le
  · simp [← hzero]

/-! ## The large range: the smooth weighted sieve (paper, Sections 10.4-10.8) -/

/-- The data and the analytic inequality proved in Sections 10.4-10.8 for one N with log X ≥ 79.75.
Candidates are indexed by integers k with a = |2k+1|; `H k` is the set of (possibly padded) hits
in the sieving prefix `P`; `b` is the weight (1 for no hit, a_r² for one hit, 0 otherwise);
`K` the smooth weight. `θ = m₀/y` and `Lam = y w`. The left side is summed over the candidates
not excluded for a repeated factor at a hit or at a charge prime. -/
structure LargeCertificate (N : ℕ) where
  s : Finset ℤ
  P : Finset ℕ
  H : ℤ → Finset ℕ
  K : ℤ → ℝ
  b : ℤ → ℝ
  Lam : ℝ
  θ : ℝ
  hLam : 0 < Lam
  hsq : ∀ k ∈ s, (2 * k + 1).natAbs ^ 2 < N
  hlog : ∀ k ∈ s, Real.log (mOf N (2 * k + 1).natAbs) < θ * Lam
  hP : ∀ r ∈ P, Real.log r ≤ Lam
  hH : ∀ k ∈ s, H k ⊆ P
  hdiv : ∀ k ∈ s, ∀ p ∈ P, p.Prime → p ∣ mOf N (2 * k + 1).natAbs → p ∈ H k
  hK : ∀ k ∈ s, 0 ≤ K k
  hb : ∀ k ∈ s, 0 ≤ b k
  hb2 : ∀ k ∈ s, 2 ≤ (H k).card → b k = 0
  /-- The left-hand allowance of (9): W₀ = 5 - θ with no hit, W_r = 4 - θ + log r / Lam with
  the single hit r. -/
  main :
    ∑ k ∈ s, K k * (b k * charge P Lam (mOf N (2 * k + 1).natAbs)) <
      ∑ k ∈ s with ¬ ((∃ r ∈ H k, r ^ 2 ∣ mOf N (2 * k + 1).natAbs) ∨
          ∃ p ∈ (mOf N (2 * k + 1).natAbs).primeFactors,
            p ∉ P ∧ Real.log p < Lam ∧ p ^ 2 ∣ mOf N (2 * k + 1).natAbs),
        K k * (b k * (if H k = ∅ then 5 - θ else
          if h : (H k).card = 1 then 4 - θ + Real.log ((H k).min' (card_pos.1 (by omega))) / Lam
          else 0))

/-- The prefix weight is at most the hit allowance: 0 with no hit, 1 - log r / Lam at a single hit
r with r² ∤ m. -/
lemma prefix_weight_le (m : ℕ) (P H : Finset ℕ) {Lam : ℝ} (hP : ∀ r ∈ P, Real.log r ≤ Lam)
    (hLam : 0 < Lam) (hH : H ⊆ P) (hdiv : ∀ p ∈ P, p.Prime → p ∣ m → p ∈ H) (hm : m ≠ 0)
    (hsq : ¬ ∃ r ∈ H, r ^ 2 ∣ m) (r : ℕ) (hHr : H ⊆ {r}) :
    ∑ p ∈ m.primeFactors with p ∈ P, (m.factorization p : ℝ) * (1 - Real.log p / Lam) ≤
      if r ∈ H then 1 - Real.log r / Lam else 0 := by
  have hsub : m.primeFactors.filter (· ∈ P) ⊆ H := by
    intro p hp
    rw [mem_filter] at hp
    exact hdiv p hp.2 (Nat.prime_of_mem_primeFactors hp.1) (Nat.dvd_of_mem_primeFactors hp.1)
  by_cases hr : r ∈ H
  · rw [if_pos hr]
    have hsub' : m.primeFactors.filter (· ∈ P) ⊆ {r} := hsub.trans hHr
    rcases subset_singleton_iff.1 hsub' with he | he
    · rw [he, sum_empty]
      have := hP r (hH hr)
      have : Real.log r / Lam ≤ 1 := (div_le_one hLam).2 this
      linarith
    · rw [he, sum_singleton]
      have hrm : r ∈ m.primeFactors := by
        have : r ∈ m.primeFactors.filter (· ∈ P) := by rw [he]; exact mem_singleton_self r
        exact (mem_filter.1 this).1
      have hpr := Nat.prime_of_mem_primeFactors hrm
      have hpos : 0 < m.factorization r :=
        hpr.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hrm)
      have hle : m.factorization r < 2 := by
        by_contra h
        exact hsq ⟨r, hr, (hpr.pow_dvd_iff_le_factorization hm).2 (by omega)⟩
      have : m.factorization r = 1 := by omega
      simp [this]
  · rw [if_neg hr]
    have : H = ∅ := by
      rcases subset_singleton_iff.1 hHr with h | h
      · exact h
      · exact absurd (h ▸ mem_singleton_self r) hr
    have he : m.primeFactors.filter (· ∈ P) = ∅ := subset_empty.1 (this ▸ hsub)
    rw [he, sum_empty]

/-- From the analytic certificate of Section 10.8 to a candidate with Ω(m) ≤ 4. -/
theorem exists_good_of_large {N : ℕ} (hN : N % 8 = 3) (C : LargeCertificate N) :
    EulerForm 4 N := by
  classical
  set A : ℤ → ℕ := fun k => (2 * k + 1).natAbs
  set Ex : ℤ → Prop := fun k => (∃ r ∈ C.H k, r ^ 2 ∣ mOf N (A k)) ∨
    ∃ p ∈ (mOf N (A k)).primeFactors, p ∉ C.P ∧ Real.log p < C.Lam ∧ p ^ 2 ∣ mOf N (A k)
  set Lw : ℤ → ℝ := fun k => if C.H k = ∅ then 5 - C.θ else
    if h : (C.H k).card = 1 then 4 - C.θ + Real.log ((C.H k).min' (card_pos.1 (by omega))) / C.Lam
    else 0
  have hodd : ∀ k : ℤ, Odd (A k) := fun k => by
    simp only [A]; exact Int.natAbs_odd.2 (odd_two_mul_add_one k)
  have hmain := C.main
  have hle : ∑ k ∈ C.s with ¬ Ex k, C.K k * (C.b k * charge C.P C.Lam (mOf N (A k))) ≤
      ∑ k ∈ C.s, C.K k * (C.b k * charge C.P C.Lam (mOf N (A k))) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro k hk _
    exact mul_nonneg (C.hK k hk) (mul_nonneg (C.hb k hk) (charge_nonneg _ C.hLam _))
  obtain ⟨k, hk, hKpos, hlt⟩ := exists_lt_of_weighted_sum (C.s.filter (¬ Ex ·)) C.K
    (fun k => C.b k * Lw k) (fun k => C.b k * charge C.P C.Lam (mOf N (A k)))
    (fun k hk => C.hK k (mem_filter.1 hk).1) (lt_of_le_of_lt hle hmain)
  rw [mem_filter] at hk
  obtain ⟨hks, hnex⟩ := hk
  simp only [Ex, not_or] at hnex
  obtain ⟨hnex1, hnex2⟩ := hnex
  have hbpos : 0 < C.b k := by
    rcases (C.hb k hks).lt_or_eq with h | h
    · exact h
    · simp [← h] at hlt
  have hlt' : charge C.P C.Lam (mOf N (A k)) < Lw k := lt_of_mul_lt_mul_left hlt hbpos.le
  have hsqk := C.hsq k hks
  have hm0 := mOf_ne_zero hN (hodd k) hsqk
  refine ⟨A k, mOf N (A k), hodd k, hsqk, two_mul_half hN (hodd k) hsqk, ?_⟩
  by_contra hbad
  have hΩ : (5 : ℝ) ≤ cardFactors (mOf N (A k)) := by exact_mod_cast (by omega : 5 ≤ _)
  have hcl := charge_lower (mOf N (A k)) hm0 C.P C.hLam (C.hlog k hks)
    (fun p hp hpP hpl hp2 => hnex2 ⟨p, hp, hpP, hpl, hp2⟩)
  have hcard : (C.H k).card ≤ 1 := by
    by_contra h
    exact hbpos.ne' (C.hb2 k hks (by omega))
  rcases Nat.lt_or_ge (C.H k).card 1 with h0 | h1
  · -- no hit
    have hHe : C.H k = ∅ := card_eq_zero.1 (by omega)
    have hpw := prefix_weight_le (mOf N (A k)) C.P (C.H k) C.hP C.hLam (C.hH k hks)
      (C.hdiv k hks) hm0 (fun ⟨r, hr, _⟩ => by simp [hHe] at hr) 0 (by simp [hHe])
    simp only [hHe, notMem_empty, ite_false] at hpw
    have : Lw k = 5 - C.θ := by simp [Lw, hHe]
    linarith
  · -- one hit r
    have h1' : (C.H k).card = 1 := by omega
    obtain ⟨r, hr⟩ := card_eq_one.1 h1'
    have hpw := prefix_weight_le (mOf N (A k)) C.P (C.H k) C.hP C.hLam (C.hH k hks)
      (C.hdiv k hks) hm0 hnex1 r (by simp [hr])
    rw [if_pos (by simp [hr])] at hpw
    have hne : C.H k ≠ ∅ := by simp [hr]
    have : Lw k = 4 - C.θ + Real.log r / C.Lam := by
      simp only [Lw, if_neg hne, dif_pos h1']
      congr 3
      simp [hr]
    linarith

/-! ## The middle range: the interval sieve (paper, Section 10.3) -/

/-- The data and bounds of Section 10.3 for one N in a block q^i ≤ X ≤ q^(i+20). `S` is the set of
survivors (odd a with a² < N and no hit at the sieving primes `P`); `c` is the charge, at least the
distinct-prime charge for survivors with no repeated charge prime and at least 5 - θ otherwise
(normalised by b log q, so Lam = b log q and θ = A/b). -/
structure MiddleCertificate (N : ℕ) where
  S : Finset ℕ
  P : Finset ℕ
  c : ℕ → ℝ
  Lam : ℝ
  θ : ℝ
  X : ℝ
  G : ℝ
  T : ℝ
  hLam : 0 < Lam
  hX : 0 < X
  /-- the test `G > 0` of `prior.py` -/
  hG0 : 0 < G
  hodd : ∀ a ∈ S, Odd a
  hsq : ∀ a ∈ S, a ^ 2 < N
  hlog : ∀ a ∈ S, Real.log (mOf N a) < θ * Lam
  hsurv : ∀ a ∈ S, ∀ p ∈ P, p.Prime → ¬ p ∣ mOf N a
  hc1 : ∀ a ∈ S, charge P Lam (mOf N a) ≤ c a
  hc2 : ∀ a ∈ S, (∃ p ∈ (mOf N a).primeFactors, p ∉ P ∧ Real.log p < Lam ∧ p ^ 2 ∣ mOf N a) →
    5 - θ ≤ c a
  /-- survivor lower bound S ≥ G X (`G = V - D_i`) -/
  hG : G * X ≤ S.card
  /-- total charge upper bound -/
  hT : ∑ a ∈ S, c a ≤ T * X
  /-- the test of `prior.py`: T < W G -/
  htest : T < (5 - θ) * G

theorem exists_good_of_middle {N : ℕ} (hN : N % 8 = 3) (C : MiddleCertificate N) :
    EulerForm 4 N := by
  classical
  by_contra hno
  have hbad : ∀ a ∈ C.S, 5 - C.θ ≤ C.c a := by
    intro a ha
    by_cases hrep : ∃ p ∈ (mOf N a).primeFactors, p ∉ C.P ∧ Real.log p < C.Lam ∧ p ^ 2 ∣ mOf N a
    · exact C.hc2 a ha hrep
    · have hm0 := mOf_ne_zero hN (C.hodd a ha) (C.hsq a ha)
      have hcl := charge_lower (mOf N a) hm0 C.P C.hLam (C.hlog a ha)
        (fun p hp hpP hpl hp2 => hrep ⟨p, hp, hpP, hpl, hp2⟩)
      have hzero : ∑ p ∈ (mOf N a).primeFactors with p ∈ C.P,
          ((mOf N a).factorization p : ℝ) * (1 - Real.log p / C.Lam) = 0 := by
        apply sum_eq_zero
        intro p hp
        rw [mem_filter] at hp
        exact absurd (Nat.dvd_of_mem_primeFactors hp.1)
          (C.hsurv a ha p hp.2 (Nat.prime_of_mem_primeFactors hp.1))
      have hΩ : (5 : ℝ) ≤ cardFactors (mOf N a) := by
        have : ¬ cardFactors (mOf N a) ≤ 4 := fun h4 =>
          hno ⟨a, mOf N a, C.hodd a ha, C.hsq a ha, two_mul_half hN (C.hodd a ha) (C.hsq a ha), h4⟩
        exact_mod_cast (by omega : 5 ≤ cardFactors (mOf N a))
      linarith [C.hc1 a ha]
  -- 0 ≤ c, so T ≥ 0, so 5 - θ > 0
  have hsum : (5 - C.θ) * C.S.card ≤ ∑ a ∈ C.S, C.c a := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hbad
  have hc0 : ∀ a ∈ C.S, 0 ≤ C.c a := fun a ha => (charge_nonneg _ C.hLam _).trans (C.hc1 a ha)
  have hT0 : 0 ≤ C.T := nonneg_of_mul_nonneg_left ((sum_nonneg hc0).trans C.hT) C.hX
  have hW : 0 < 5 - C.θ := pos_of_mul_pos_left (lt_of_le_of_lt hT0 C.htest) C.hG0.le
  have h1 : (5 - C.θ) * (C.G * C.X) ≤ (5 - C.θ) * C.S.card :=
    mul_le_mul_of_nonneg_left C.hG hW.le
  have h2 : C.T * C.X < (5 - C.θ) * C.G * C.X := mul_lt_mul_of_pos_right C.htest C.hX
  have h3 := C.hT
  nlinarith

/-! ## Covering the ranges -/

/-- q = 101/100. -/
noncomputable def q : ℝ := 101 / 100

/-- The 347 blocks q^(1100+20n) ≤ X ≤ q^(1120+20n), n < 347, cover [q^1100, q^8040]. -/
theorem block_cover {X : ℝ} (hlo : q ^ 1100 ≤ X) (hhi : X ≤ q ^ 8040) :
    ∃ n < 347, q ^ (1100 + 20 * n) ≤ X ∧ X ≤ q ^ (1120 + 20 * n) := by
  classical
  have hq : 1 ≤ q := by norm_num [q]
  have h346 : X ≤ q ^ (1120 + 20 * 346) := by rw [show 1120 + 20 * 346 = 8040 by norm_num]; exact hhi
  have hex : ∃ n, X ≤ q ^ (1120 + 20 * n) := ⟨346, h346⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · exact lt_of_le_of_lt (Nat.find_min' hex h346) (by norm_num)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · simpa [h0] using hlo
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have : 1120 + 20 * (Nat.find hex - 1) = 1100 + 20 * Nat.find hex := by omega
      rw [this] at hmin
      exact hmin.le

set_option exponentiation.threshold 9000 in
set_option maxRecDepth 100000 in
/-- Closed fact: 4 q^2200 < 13·10⁹ (q^2200 ≈ 3.21·10⁹). -/
lemma q2200_bound : q ^ 2200 * 4 < 13 * 10 ^ 9 := by
  have hn : (101 : ℕ) ^ 2200 * 4 < 13 * 10 ^ 9 * 100 ^ 2200 := by norm_num
  have hn' : ((101 : ℝ) ^ 2200 * 4) < 13 * 10 ^ 9 * 100 ^ 2200 := by exact_mod_cast hn
  rw [q, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact hn'

set_option maxRecDepth 100000 in
/-- The direct range reaches the middle range: N > 13·10⁹ gives X ≥ q^1100. -/
theorem small_to_middle {N : ℕ} (hN : 13 * 10 ^ 9 < N) : q ^ 1100 ≤ Real.sqrt N / 2 := by
  have hq0 : 0 ≤ q ^ 1100 := by unfold q; positivity
  rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by positivity) (by positivity)]
  have hbig : (q ^ 1100 * 2) ^ 2 < 13 * 10 ^ 9 := by
    rw [mul_pow, ← pow_mul]; norm_num; linarith [q2200_bound]
  have : (13 * 10 ^ 9 : ℝ) < N := by exact_mod_cast hN
  linarith

set_option exponentiation.threshold 9000 in
set_option maxRecDepth 100000 in
/-- Closed fact: (2.7182818286)^80 ≤ q^8040 (80.0000000042 against 80.00066 in logarithms). -/
lemma e80_bound : (2.7182818286 : ℝ) ^ 80 ≤ q ^ 8040 := by
  have hn : (27182818286 : ℕ) ^ 80 * 100 ^ 8040 ≤ 101 ^ 8040 * (10 ^ 10) ^ 80 := by norm_num
  have hn' : ((27182818286 : ℝ) ^ 80 * 100 ^ 8040) ≤ 101 ^ 8040 * (10 ^ 10) ^ 80 := by
    exact_mod_cast hn
  rw [show (2.7182818286 : ℝ) = 27182818286 / 10 ^ 10 by norm_num, q, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact hn'

set_option maxRecDepth 100000 in
/-- The middle range reaches the large range: log X < 79.75 gives X ≤ q^8040. -/
theorem middle_to_large {X : ℝ} (hX : 0 < X) (h : Real.log X < 79.75) : X ≤ q ^ 8040 := by
  have h1 : X < Real.exp 80 := by
    rw [← Real.exp_log hX]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp 80 < (2.7182818286 : ℝ) ^ 80 := by
    have : Real.exp 80 = Real.exp 1 ^ 80 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h3 := e80_bound
  linarith

/-! ## The theorem -/

/-- The finite check of Section 10.3 (`three.c` / `check.c`), not formalised. -/
def DirectCheck : Prop :=
  ∀ N : ℕ, N % 8 = 3 → 11 ≤ N → N ≤ 13 * 10 ^ 9 → EulerForm 4 N

/-- **Four prime factors.** Every N ≡ 3 (mod 8), N ≥ 11, is a² + 2m with a odd and Ω(m) ≤ 4,
given the direct check, the 347 middle-range certificates and the large-range certificate. -/
theorem euler_four (direct : DirectCheck)
    (middle : ∀ N : ℕ, N % 8 = 3 → ∀ n < 347,
      q ^ (1100 + 20 * n) ≤ Real.sqrt N / 2 → Real.sqrt N / 2 ≤ q ^ (1120 + 20 * n) →
      Nonempty (MiddleCertificate N))
    (large : ∀ N : ℕ, N % 8 = 3 → 79.75 ≤ Real.log (Real.sqrt N / 2) →
      Nonempty (LargeCertificate N))
    (N : ℕ) (hN : N % 8 = 3) (h11 : 11 ≤ N) : EulerForm 4 N := by
  rcases le_or_gt N (13 * 10 ^ 9) with hs | hs
  · exact direct N hN h11 hs
  rcases le_or_gt 79.75 (Real.log (Real.sqrt N / 2)) with hl | hl
  · exact exists_good_of_large hN (large N hN hl).some
  · have hX : 0 < Real.sqrt N / 2 := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      positivity
    obtain ⟨n, hn, hlo, hhi⟩ := block_cover (small_to_middle hs) (middle_to_large hX hl)
    exact exists_good_of_middle hN (middle N hN n hn hlo hhi).some

end EulerAlmostPrime
