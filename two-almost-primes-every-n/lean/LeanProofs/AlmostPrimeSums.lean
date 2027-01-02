import LeanProofs.EulerAlmostPrime

/-!
# Sums of two almost primes: every N ≥ 2 is a + b with ab squarefree, Ω(ab) ≤ 4 (N even), 5 (N odd)

Logical skeleton of the computer-assisted proof in
`~/writing/sources/two-almost-primes-all-N/codex-r2/proof.md` (Codex route r2, 1 January 2027), the
case H = N, αβ = h, d = 1 of its Theorem 2 (paper: `paper/sums.tex`, Theorem 1 without the count,
the size conditions and the pairwise-coprime selection). Put h = 1 for even N and h = 2 for odd N
(`par N`), and F = m (N - h m) for odd m with h m < N. Then a = N - h m, b = h m give ab = h F.
It adapts the explicit sieve of the Euler 8n+3 paper (Zenodo 10.5281/zenodo.25863911, Theorem 4;
Lean skeleton `LeanProofs.EulerAlmostPrime`). It supersedes `LeanProofs.OddAlmostPrimeSums`, the
odd-only skeleton of the earlier route r1.

Proved here, with no hypotheses:
* `four_five_of_good`: a squarefree F = m (N - h m) with Ω(F) ≤ 4 and m odd gives a + b = N with ab
  squarefree and Ω(ab) ≤ 4 (N even) or 5 (N odd).
* `card_classes_le_two`, `card_classes_le_one`: for an odd prime p and a unit h mod p, at most two
  classes k mod p (m = 2k + 1) have p ∣ m (N - h m), and at most one if p ∣ N (Section 1).
* `exists_good_of_middle`: from the interval-sieve bounds of Section 3 (`MiddleCertificate`).
* `exists_good_of_large`: from the smooth weighted inequality (9) of Section 8, after removing every
  non-squarefree product (`LargeCertificate`).
* `block_cover`, `small_to_middle`, `middle_to_large`: the three ranges cover every N ≥ 2.

Hypotheses of `four_five` (not formalised):
* `DirectCheck`: every N with 2 ≤ N ≤ 5 000 000 has a good m. Certified by `direct.c` (Section 2,
  the uniform check, with an assertion per input). A finite search, kept out of the kernel.
* `MiddleCertificate N` for the 376 blocks q^i ≤ N/(2h) ≤ q^(i+20), i = 1320, ..., 8820,
  q = 101/100: survivor lower bound G·X, charge upper bound T·X and the test T < (5 - θ) G, proved
  by the recursion of `prior.py` (maximum test value 49972/10000 < 5).
* `LargeCertificate N` for log (N/(4h)) ≥ 87: inequality (9) summed against the smooth weights,
  proved in Sections 4-8 by the Fourier estimate (3), the Poisson law, the deficit tables and
  `large.cpp` (full-interval minimum margin 3100154906/10^12 over 245 blocks). Its one external
  estimate is Dudek-Johnston, arXiv:2501.18048v3, Lemma A.1.

The certificates are stated with Lean-defined objects (the candidates m and F = m (N - h m) and its
factorisation), so the deduction from the numbers to the theorem is checked here, not assumed.
-/

namespace AlmostPrimeSums

open ArithmeticFunction Real Finset
open EulerAlmostPrime
  (charge charge_nonneg charge_lower exists_lt_of_weighted_sum prefix_weight_le q)

/-- h = 1 for even N, h = 2 for odd N. -/
def par (N : ℕ) : ℕ := if Even N then 1 else 2

/-- The product attached to the odd number m: F = m (N - h m). -/
def F (N m : ℕ) : ℕ := m * (N - par N * m)

/-- A good m: odd, h m < N, and F = m (N - h m) squarefree with Ω(F) ≤ 4. -/
def Good (N : ℕ) : Prop :=
  ∃ m : ℕ, Odd m ∧ par N * m < N ∧ Squarefree (F N m) ∧ cardFactors (F N m) ≤ 4

lemma par_pos (N : ℕ) : 0 < par N := by unfold par; split_ifs <;> norm_num

lemma F_ne_zero {N m : ℕ} (hm : Odd m) (h : par N * m < N) : F N m ≠ 0 :=
  mul_ne_zero hm.pos.ne' (by omega)

/-! ## From a good m to the theorem -/

/-- **The statement for one N.** A good m gives a = N - h m, b = h m with ab squarefree and
Ω(ab) ≤ 4 for even N, Ω(ab) ≤ 5 for odd N. -/
theorem four_five_of_good {N : ℕ} (h : Good N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ Squarefree (a * b) ∧
      cardFactors (a * b) ≤ if Even N then 4 else 5 := by
  obtain ⟨m, hm, hlt, hsf, hΩ⟩ := h
  by_cases hN : Even N
  · have hp : par N = 1 := by simp [par, hN]
    rw [hp, one_mul] at hlt
    have heq : (N - m) * m = F N m := by unfold F; rw [hp, one_mul, mul_comm]
    refine ⟨N - m, m, by omega, hm.pos, by omega, ?_, ?_⟩
    · rw [heq]; exact hsf
    · rw [heq]; simpa [hN] using hΩ
  · have hN' : Odd N := Nat.not_even_iff_odd.1 hN
    have hp : par N = 2 := by simp [par, hN]
    rw [hp] at hlt
    have hodd : Odd (F N m) := by
      unfold F; rw [hp]
      exact hm.mul (Nat.Odd.sub_even (by omega) hN' (even_two_mul m))
    have heq : (N - 2 * m) * (2 * m) = 2 * F N m := by unfold F; rw [hp]; ring
    have hcop : Nat.Coprime 2 (F N m) := Nat.coprime_two_left.2 hodd
    refine ⟨N - 2 * m, 2 * m, by omega, by have := hm.pos; omega, by omega, ?_, ?_⟩
    · rw [heq]
      exact (Nat.squarefree_mul hcop).2 ⟨Nat.prime_two.squarefree, hsf⟩
    · rw [heq, cardFactors_mul two_ne_zero hodd.pos.ne', cardFactors_apply_prime Nat.prime_two]
      simp only [hN, ↓reduceIte]
      omega

/-! ## Local facts (Section 1) -/

lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

/-- For an odd prime p and a unit h, at most two classes k mod p have
p ∣ (2k+1)(N - h(2k+1)). -/
theorem card_classes_le_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (N h : ZMod p) (hh : h ≠ 0) :
    (univ.filter (fun k : ZMod p => (2 * k + 1) * (N - h * (2 * k + 1)) = 0)).card ≤ 2 := by
  classical
  have h2 := two_ne_zero_zmod p hp
  have hsub : univ.filter (fun k : ZMod p => (2 * k + 1) * (N - h * (2 * k + 1)) = 0) ⊆
      {-(2 : ZMod p)⁻¹, (N * h⁻¹ - 1) * (2 : ZMod p)⁻¹} := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, mul_eq_zero] at hk
    simp only [mem_insert, mem_singleton]
    rcases hk with hk | hk
    · left
      apply mul_left_cancel₀ h2
      rw [mul_neg, mul_inv_cancel₀ h2]
      linear_combination hk
    · right
      apply mul_left_cancel₀ (mul_ne_zero h2 hh)
      have e1 : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
      have e2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (-1 : ZMod p) * hk + (-N * (2 * 2⁻¹)) * e1 + (h - N) * e2
  exact (card_le_card hsub).trans card_le_two

/-- If p ∣ N there is only one class. -/
theorem card_classes_le_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h : ZMod p) (hh : h ≠ 0) :
    (univ.filter (fun k : ZMod p => (2 * k + 1) * (0 - h * (2 * k + 1)) = 0)).card ≤ 1 := by
  classical
  have h2 := two_ne_zero_zmod p hp
  apply card_le_one.2
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have root : ∀ k : ZMod p, (2 * k + 1) * (0 - h * (2 * k + 1)) = 0 → 2 * k + 1 = 0 := by
    intro k hk
    have hsq : h * (2 * k + 1) ^ 2 = 0 := by linear_combination -hk
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 hsq).resolve_left hh)
  exact mul_left_cancel₀ h2 (by linear_combination (root x hx) - (root y hy))

/-! ## Squarefree numbers have no repeated charge prime -/

lemma not_sq_dvd_of_squarefree {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) : ¬ p ^ 2 ∣ n := by
  intro h
  have := hn p (by rwa [← pow_two])
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)

/-! ## The middle range: the interval sieve (r2 proof.md, Section 3) -/

/-- The data and bounds of r2 proof.md Section 3 for one N in a block q^i ≤ N/(2h) ≤ q^(i+20).
`S` is the set of survivors (odd m with hm < N and no prime of `P` dividing F); `c` is the charge,
at least the distinct-prime charge and at least 5 - θ when F is not squarefree (normalised by
b log q, so Lam = b log q and θ = A/b). -/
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
  /-- G > 0, checked by `prior.py` -/
  hG0 : 0 < G
  hodd : ∀ m ∈ S, Odd m
  hlt : ∀ m ∈ S, par N * m < N
  hlog : ∀ m ∈ S, Real.log (F N m) < θ * Lam
  hsurv : ∀ m ∈ S, ∀ p ∈ P, p.Prime → ¬ p ∣ F N m
  hc1 : ∀ m ∈ S, charge P Lam (F N m) ≤ c m
  hc2 : ∀ m ∈ S, ¬ Squarefree (F N m) → 5 - θ ≤ c m
  /-- survivor lower bound S ≥ G X -/
  hG : G * X ≤ S.card
  /-- total charge upper bound -/
  hT : ∑ m ∈ S, c m ≤ T * X
  /-- the test of `prior.py`: T < W G -/
  htest : T < (5 - θ) * G

theorem exists_good_of_middle {N : ℕ} (C : MiddleCertificate N) : Good N := by
  classical
  by_contra hno
  have hbad : ∀ m ∈ C.S, 5 - C.θ ≤ C.c m := by
    intro m hm
    by_cases hsf : Squarefree (F N m)
    · have hF0 := F_ne_zero (C.hodd m hm) (C.hlt m hm)
      have hcl := charge_lower (F N m) hF0 C.P C.hLam (C.hlog m hm)
        (fun p hp _ _ hp2 => not_sq_dvd_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp) hp2)
      have hzero : ∑ p ∈ (F N m).primeFactors with p ∈ C.P,
          ((F N m).factorization p : ℝ) * (1 - Real.log p / C.Lam) = 0 := by
        apply sum_eq_zero
        intro p hp
        rw [mem_filter] at hp
        exact absurd (Nat.dvd_of_mem_primeFactors hp.1)
          (C.hsurv m hm p hp.2 (Nat.prime_of_mem_primeFactors hp.1))
      have hΩ : (5 : ℝ) ≤ cardFactors (F N m) := by
        have : ¬ cardFactors (F N m) ≤ 4 := fun h4 =>
          hno ⟨m, C.hodd m hm, C.hlt m hm, hsf, h4⟩
        exact_mod_cast (by omega : 5 ≤ cardFactors (F N m))
      linarith [C.hc1 m hm]
    · exact C.hc2 m hm hsf
  have hsum : (5 - C.θ) * C.S.card ≤ ∑ m ∈ C.S, C.c m := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hbad
  have hc0 : ∀ m ∈ C.S, 0 ≤ C.c m := fun m hm => (charge_nonneg _ C.hLam _).trans (C.hc1 m hm)
  have hT0 : 0 ≤ C.T := nonneg_of_mul_nonneg_left ((sum_nonneg hc0).trans C.hT) C.hX
  have hW : 0 < 5 - C.θ := pos_of_mul_pos_left (lt_of_le_of_lt hT0 C.htest) C.hG0.le
  have h1 : (5 - C.θ) * (C.G * C.X) ≤ (5 - C.θ) * C.S.card :=
    mul_le_mul_of_nonneg_left C.hG hW.le
  have h2 : C.T * C.X < (5 - C.θ) * C.G * C.X := mul_lt_mul_of_pos_right C.htest C.hX
  have h3 := C.hT
  nlinarith

/-! ## The large range: the smooth weighted sieve (r2 proof.md, Sections 4-8) -/

/-- The left-hand allowance of (9): W₀ = 5 - θ with no hit, W_r = 4 - θ + log r / Lam with the
single hit r (then r = ∑ H), 0 with two or more hits. -/
noncomputable def allowance (H : Finset ℕ) (θ Lam : ℝ) : ℝ :=
  if H = ∅ then 5 - θ else if H.card = 1 then 4 - θ + Real.log ((H.sum id : ℕ) : ℝ) / Lam else 0

/-- The data and the summed inequality (9) of r2 proof.md Section 8 for one N with
log (N/(4h)) ≥ 87. `H m` is the set of (possibly padded) hits of m in the prefix `P`; `b` is the
weight (1 for no hit, a_r² for one hit, 0 otherwise); `K` the smooth weight; θ = m₀/y and
Lam = y w. The left side is summed over the candidates with F squarefree ("removing nonsquarefree
products"). -/
structure LargeCertificate (N : ℕ) where
  s : Finset ℕ
  P : Finset ℕ
  H : ℕ → Finset ℕ
  K : ℕ → ℝ
  b : ℕ → ℝ
  Lam : ℝ
  θ : ℝ
  hLam : 0 < Lam
  hodd : ∀ m ∈ s, Odd m
  hlt : ∀ m ∈ s, par N * m < N
  hlog : ∀ m ∈ s, Real.log (F N m) < θ * Lam
  hP : ∀ r ∈ P, Real.log r ≤ Lam
  /-- the prefix consists of (odd) primes -/
  hPp : ∀ r ∈ P, r.Prime
  hH : ∀ m ∈ s, H m ⊆ P
  hdiv : ∀ m ∈ s, ∀ p ∈ P, p.Prime → p ∣ F N m → p ∈ H m
  hK : ∀ m ∈ s, 0 ≤ K m
  hb : ∀ m ∈ s, 0 ≤ b m
  hb2 : ∀ m ∈ s, 2 ≤ (H m).card → b m = 0
  main :
    ∑ m ∈ s, K m * (b m * charge P Lam (F N m)) <
      ∑ m ∈ s with Squarefree (F N m), K m * (b m * allowance (H m) θ Lam)

/-- From the summed inequality (9) to a good m. -/
theorem exists_good_of_large {N : ℕ} (C : LargeCertificate N) : Good N := by
  classical
  have hle : ∑ m ∈ C.s with Squarefree (F N m), C.K m * (C.b m * charge C.P C.Lam (F N m)) ≤
      ∑ m ∈ C.s, C.K m * (C.b m * charge C.P C.Lam (F N m)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro m hm _
    exact mul_nonneg (C.hK m hm) (mul_nonneg (C.hb m hm) (charge_nonneg _ C.hLam _))
  obtain ⟨m, hm, hKpos, hlt⟩ := exists_lt_of_weighted_sum (C.s.filter (Squarefree <| F N ·)) C.K
    (fun m => C.b m * allowance (C.H m) C.θ C.Lam)
    (fun m => C.b m * charge C.P C.Lam (F N m))
    (fun m hm => C.hK m (mem_filter.1 hm).1) (lt_of_le_of_lt hle C.main)
  rw [mem_filter] at hm
  obtain ⟨hms, hsf⟩ := hm
  have hbpos : 0 < C.b m := by
    rcases (C.hb m hms).lt_or_eq with h | h
    · exact h
    · simp [← h] at hlt
  have hlt' : charge C.P C.Lam (F N m) < allowance (C.H m) C.θ C.Lam :=
    lt_of_mul_lt_mul_left hlt hbpos.le
  have hF0 := F_ne_zero (C.hodd m hms) (C.hlt m hms)
  refine ⟨m, C.hodd m hms, C.hlt m hms, hsf, ?_⟩
  by_contra hbad
  have hΩ : (5 : ℝ) ≤ cardFactors (F N m) := by exact_mod_cast (by omega : 5 ≤ _)
  have hcl := charge_lower (F N m) hF0 C.P C.hLam (C.hlog m hms)
    (fun p hp _ _ hp2 => not_sq_dvd_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp) hp2)
  have hnsq : ¬ ∃ r ∈ C.H m, r ^ 2 ∣ F N m := fun ⟨r, hr, h2⟩ =>
    not_sq_dvd_of_squarefree hsf (C.hPp r (C.hH m hms hr)) h2
  have hcard : (C.H m).card ≤ 1 := by
    by_contra h
    exact hbpos.ne' (C.hb2 m hms (by omega))
  rcases Nat.lt_or_ge (C.H m).card 1 with h0 | h1
  · have hHe : C.H m = ∅ := card_eq_zero.1 (by omega)
    have hpw := prefix_weight_le (F N m) C.P (C.H m) C.hP C.hLam (C.hH m hms)
      (C.hdiv m hms) hF0 (fun ⟨r, hr, _⟩ => by simp [hHe] at hr) 0 (by simp [hHe])
    simp only [hHe, notMem_empty, ite_false] at hpw
    have : allowance (C.H m) C.θ C.Lam = 5 - C.θ := by simp [allowance, hHe]
    linarith
  · have h1' : (C.H m).card = 1 := by omega
    obtain ⟨r, hr⟩ := card_eq_one.1 h1'
    have hpw := prefix_weight_le (F N m) C.P (C.H m) C.hP C.hLam (C.hH m hms)
      (C.hdiv m hms) hF0 hnsq r (by simp [hr])
    rw [if_pos (by simp [hr])] at hpw
    have : allowance (C.H m) C.θ C.Lam = 4 - C.θ + Real.log r / C.Lam := by
      simp [allowance, hr]
    linarith

/-! ## Covering the ranges -/

/-- The 376 blocks q^(1320+20n) ≤ X ≤ q^(1340+20n), n < 376, cover [q^1320, q^8840]. -/
theorem block_cover {X : ℝ} (hlo : q ^ 1320 ≤ X) (hhi : X ≤ q ^ 8840) :
    ∃ n < 376, q ^ (1320 + 20 * n) ≤ X ∧ X ≤ q ^ (1340 + 20 * n) := by
  classical
  have h375 : X ≤ q ^ (1340 + 20 * 375) := by
    rw [show 1340 + 20 * 375 = 8840 by norm_num]; exact hhi
  have hex : ∃ n, X ≤ q ^ (1340 + 20 * n) := ⟨375, h375⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · exact lt_of_le_of_lt (Nat.find_min' hex h375) (by norm_num)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · simpa [h0] using hlo
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have : 1340 + 20 * (Nat.find hex - 1) = 1320 + 20 * Nat.find hex := by omega
      rw [this] at hmin
      exact hmin.le

set_option exponentiation.threshold 9000 in
set_option maxRecDepth 100000 in
/-- Closed fact: 4 q^1320 < 5 000 000 (q^1320 ≈ 5.06·10⁵). -/
lemma q1320_bound : q ^ 1320 * 4 < 5000000 := by
  have hn : (101 : ℕ) ^ 1320 * 4 < 5000000 * 100 ^ 1320 := by norm_num
  have hn' : ((101 : ℝ) ^ 1320 * 4) < 5000000 * 100 ^ 1320 := by exact_mod_cast hn
  rw [q, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact hn'

lemma par_le_two (N : ℕ) : par N ≤ 2 := by unfold par; split_ifs <;> norm_num

set_option maxRecDepth 100000 in
/-- The direct range reaches the middle range: N > 5 000 000 gives N/(2h) ≥ q^1320. -/
theorem small_to_middle {N : ℕ} (hN : 5000000 < N) :
    q ^ 1320 ≤ (N : ℝ) / (2 * par N) := by
  have hp0 : (0 : ℝ) < par N := by exact_mod_cast par_pos N
  have hp2 : (par N : ℝ) ≤ 2 := by exact_mod_cast par_le_two N
  rw [le_div_iff₀ (by positivity)]
  have : (5000000 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ q ^ 1320 := by unfold q; positivity
  nlinarith [q1320_bound]

set_option exponentiation.threshold 9000 in
set_option maxRecDepth 100000 in
/-- Closed fact: 2.1 · (2.7182818286)^87 ≤ q^8840 (87.742 against 87.960 in logarithms). -/
lemma e87_bound : 21 / 10 * (2.7182818286 : ℝ) ^ 87 ≤ q ^ 8840 := by
  have hn : 21 * (27182818286 : ℕ) ^ 87 * 100 ^ 8840 ≤ 10 * 101 ^ 8840 * (10 ^ 10) ^ 87 := by
    norm_num
  have hn' : (21 * (27182818286 : ℝ) ^ 87 * 100 ^ 8840) ≤ 10 * 101 ^ 8840 * (10 ^ 10) ^ 87 := by
    exact_mod_cast hn
  rw [show (2.7182818286 : ℝ) = 27182818286 / 10 ^ 10 by norm_num, q, div_pow, div_pow]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

set_option maxRecDepth 100000 in
/-- The middle range reaches the large range: log (N/(4h)) < 87 gives N/(2h) ≤ q^8840. -/
theorem middle_to_large {N : ℕ} (hN : 0 < N) (h : Real.log ((N : ℝ) / (4 * par N)) < 87) :
    (N : ℝ) / (2 * par N) ≤ q ^ 8840 := by
  have hp0 : (0 : ℝ) < par N := by exact_mod_cast par_pos N
  have hX : (0 : ℝ) < (N : ℝ) / (4 * par N) := by positivity
  have h1 : (N : ℝ) / (4 * par N) < Real.exp 87 := by
    rw [← Real.exp_log hX]; exact Real.exp_lt_exp.2 h
  have h3 : Real.exp 87 < (2.7182818286 : ℝ) ^ 87 := by
    have : Real.exp 87 = Real.exp 1 ^ 87 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h4 := e87_bound
  have : (N : ℝ) / (2 * par N) = 2 * ((N : ℝ) / (4 * par N)) := by field_simp; ring
  rw [this]
  nlinarith

/-! ## The theorem -/

/-- The finite check of Section 2 (`direct.c`), not formalised. -/
def DirectCheck : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 5000000 → Good N

set_option maxRecDepth 100000 in
/-- **Four or five prime factors.** Every N ≥ 2 is a + b with a, b ≥ 1, ab squarefree and
Ω(ab) ≤ 4 for even N, Ω(ab) ≤ 5 for odd N, given the direct check, the 376 middle-range
certificates and the large-range certificate. -/
theorem four_five (direct : DirectCheck)
    (middle : ∀ N : ℕ, ∀ n < 376,
      q ^ (1320 + 20 * n) ≤ (N : ℝ) / (2 * par N) →
      (N : ℝ) / (2 * par N) ≤ q ^ (1340 + 20 * n) → Nonempty (MiddleCertificate N))
    (large : ∀ N : ℕ, 87 ≤ Real.log ((N : ℝ) / (4 * par N)) → Nonempty (LargeCertificate N))
    (N : ℕ) (h2 : 2 ≤ N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ Squarefree (a * b) ∧
      cardFactors (a * b) ≤ if Even N then 4 else 5 := by
  apply four_five_of_good
  rcases le_or_gt N 5000000 with hs | hs
  · exact direct N h2 hs
  rcases le_or_gt 87 (Real.log ((N : ℝ) / (4 * par N))) with hl | hl
  · exact exists_good_of_large (large N hl).some
  · obtain ⟨n, hn, hlo, hhi⟩ :=
      block_cover (small_to_middle hs) (middle_to_large (by omega) hl)
    exact exists_good_of_middle (middle N n hn hlo hhi).some

end AlmostPrimeSums
