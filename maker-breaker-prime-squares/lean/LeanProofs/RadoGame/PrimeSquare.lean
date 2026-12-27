import Mathlib

/-! # Maker-Breaker Rado game for `1/x₁ + ⋯ + 1/x_k = 1/y`: Gaiser-Horn Conjecture 2 is false -/

namespace RadoGame

/-- `S` contains a solution of `1/x₁ + ⋯ + 1/x_k = 1/y` (repeats allowed). -/
def HasSol (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card = k ∧ (∀ x ∈ s, x ∈ S) ∧
    ∃ y ∈ S, (s.map fun x : ℕ => (1 : ℚ) / (x : ℚ)).sum = 1 / (y : ℚ)

/-- Maker, to move and owning `M` against Breaker's `B`, can force a solution inside `[1, n]`. -/
inductive MakerWins (n k : ℕ) : Finset ℕ → Finset ℕ → Prop
  | now {M B} (x : ℕ) (hx : x ∈ Finset.Icc 1 n) (hM : x ∉ M) (hB : x ∉ B)
      (h : HasSol k (insert x M)) : MakerWins n k M B
  | later {M B} (x : ℕ) (hx : x ∈ Finset.Icc 1 n) (hM : x ∉ M) (hB : x ∉ B)
      (hfree : ∃ y ∈ Finset.Icc 1 n, y ∉ insert x M ∧ y ∉ B)
      (h : ∀ y ∈ Finset.Icc 1 n, y ∉ insert x M → y ∉ B →
        MakerWins n k (insert x M) (insert y B)) : MakerWins n k M B

/-- Three multiplicities summing to `k` whose reciprocals sum to `1` give a solution with `y = 1`. -/
lemma hasSol_of {k : ℕ} {S : Finset ℕ} (u v w a b c : ℕ) (h1 : 1 ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hk : a + b + c = k) (h : (a : ℚ) / u + b / v + c / w = 1) : HasSol k S := by
  refine ⟨Multiset.replicate a u + Multiset.replicate b v + Multiset.replicate c w,
    by simp [hk], ?_, 1, h1, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rcases Multiset.mem_add.mp hx with hx | hx <;> rwa [Multiset.eq_of_mem_replicate hx]
    · rwa [Multiset.eq_of_mem_replicate hx]
  · rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.map_replicate, Multiset.map_replicate,
      Multiset.sum_replicate, Multiset.sum_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one, div_one]
    linear_combination h

/-- The forced line: `1`, `N`, `a`, then `b₁` or `b₂`; Breaker's forced replies are `k` and `q`. -/
theorem forced {n k N q a b₁ b₂ : ℕ}
    (r : ∀ x ∈ [1, k, N, q, a, b₁, b₂], x ∈ Finset.Icc 1 n)
    (d : [1, k, N, q, a, b₁, b₂].Nodup)
    (s1 : ∀ S : Finset ℕ, 1 ∈ S → k ∈ S → HasSol k S)
    (s2 : ∀ S : Finset ℕ, 1 ∈ S → N ∈ S → q ∈ S → HasSol k S)
    (s3 : ∀ S : Finset ℕ, 1 ∈ S → N ∈ S → a ∈ S → b₁ ∈ S → HasSol k S)
    (s4 : ∀ S : Finset ℕ, 1 ∈ S → N ∈ S → a ∈ S → b₂ ∈ S → HasSol k S) :
    MakerWins n k ∅ ∅ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at d
  obtain ⟨r1, rk, rN, rq, ra, rb, rc⟩ := r
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨e2, e3, e4, e5, e6⟩, ⟨f3, f4, f5, f6⟩, ⟨g4, g5, g6⟩,
    ⟨i5, i6⟩, j6⟩ := d
  refine .later 1 r1 (by simp) (by simp) ⟨k, rk, by simp [Ne.symm d1], by simp⟩ fun y _ hy _ => ?_
  by_cases hyk : y = k
  swap
  · exact .now k rk (by simp [Ne.symm d1]) (by simp [Ne.symm hyk]) (s1 _ (by simp) (by simp))
  subst hyk
  refine .later N rN (by simp [Ne.symm d2]) (by simp [Ne.symm e2])
    ⟨q, rq, by simp [Ne.symm d3, Ne.symm f3], by simp [Ne.symm e3]⟩ fun z _ hz _ => ?_
  by_cases hzq : z = q
  swap
  · exact .now q rq (by simp [Ne.symm d3, Ne.symm f3]) (by simp [Ne.symm e3, Ne.symm hzq])
      (s2 _ (by simp) (by simp) (by simp))
  subst hzq
  refine .later a ra (by simp [Ne.symm d4, Ne.symm f4]) (by simp [Ne.symm e4, Ne.symm g4])
    ⟨b₁, rb, by simp [Ne.symm d5, Ne.symm f5, Ne.symm i5],
      by simp [Ne.symm e5, Ne.symm g5]⟩ fun w _ hw _ => ?_
  by_cases hwb : w = b₁
  · subst hwb
    exact .now b₂ rc (by simp [Ne.symm d6, Ne.symm f6, Ne.symm i6])
      (by simp [Ne.symm e6, Ne.symm g6, Ne.symm j6]) (s4 _ (by simp) (by simp) (by simp) (by simp))
  · exact .now b₁ rb (by simp [Ne.symm d5, Ne.symm f5, Ne.symm i5])
      (by simp [Ne.symm e5, Ne.symm g5, Ne.symm hwb]) (s3 _ (by simp) (by simp) (by simp) (by simp))

/-- `p = 43`, `k = 43² - 1 = 1848`: Maker already wins on `[k + 1]`, so `f(k, -1) ≠ k + 2`. -/
theorem makerWins_43 : MakerWins (43 ^ 2) (43 ^ 2 - 1) ∅ ∅ := by
  refine forced (N := 1849) (q := 1806) (a := 1846) (b₁ := 1118) (b₂ := 1677)
    (by simp) (by simp) ?_ ?_ ?_ ?_
  · exact fun S h1 hk => hasSol_of 1848 1848 1848 1848 0 0 h1 hk hk hk (by norm_num) (by norm_num)
  · exact fun S h1 hN hq => hasSol_of 1806 1849 1849 42 1806 0 h1 hq hN hN (by norm_num) (by norm_num)
  · exact fun S h1 hN ha hb =>
      hasSol_of 1118 1846 1849 1 213 1634 h1 hb ha hN (by norm_num) (by norm_num)
  · exact fun S h1 hN ha hb =>
      hasSol_of 1677 1846 1849 3 426 1419 h1 hb ha hN (by norm_num) (by norm_num)

/-- Every `p ≡ 82 (mod 143)`, prime or not. -/
theorem makerWins_family (m : ℕ) :
    MakerWins ((143 * m + 82) ^ 2) ((143 * m + 82) ^ 2 - 1) ∅ ∅ := by
  obtain ⟨k, hk⟩ : ∃ k, (143 * m + 82) ^ 2 = k + 1 := ⟨(143 * m + 82) ^ 2 - 1, by
    have : 0 < (143 * m + 82) ^ 2 := by positivity
    omega⟩
  have hk' : k = 20449 * m ^ 2 + 23452 * m + 6723 := by nlinarith
  rw [hk, Nat.add_sub_cancel]
  refine forced (N := k + 1) (q := (143 * m + 82) * (143 * m + 81)) (a := k - 2)
    (b₁ := (143 * m + 82) * (143 * m + 78)) (b₂ := (143 * m + 82) * (143 * m + 77)) ?_ ?_ ?_ ?_ ?_ ?_
  · have h : k - 2 = 20449 * m ^ 2 + 23452 * m + 6721 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Finset.mem_Icc, h]
    subst hk'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> nlinarith
  · have h : k - 2 = 20449 * m ^ 2 + 23452 * m + 6721 := by omega
    have e1 : (143 * m + 82) * (143 * m + 81) = 20449 * m ^ 2 + 23309 * m + 6642 := by ring
    have e2 : (143 * m + 82) * (143 * m + 78) = 20449 * m ^ 2 + 22880 * m + 6396 := by ring
    have e3 : (143 * m + 82) * (143 * m + 77) = 20449 * m ^ 2 + 22737 * m + 6314 := by ring
    rw [h, e1, e2, e3, hk']
    generalize m ^ 2 = s
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · intro S h1 h
    have : (k : ℚ) ≠ 0 := by rw [hk']; positivity
    exact hasSol_of k k k k 0 0 h1 h h h (by simp) (by simp [this])
  · intro S h1 hN hq
    refine hasSol_of _ _ _ (143 * m + 81) (20449 * m ^ 2 + 23309 * m + 6642) 0 h1 hq hN hN
      (by rw [hk']; ring) ?_
    have : ((k + 1 : ℕ) : ℚ) = (143 * m + 82) ^ 2 := by rw [← hk]; push_cast; ring
    rw [this]; push_cast; field_simp; ring
  · intro S h1 hN ha hb
    refine hasSol_of _ _ _ (11 * m + 6) (3 * (1573 * m ^ 2 + 1804 * m + 517))
      (15730 * m ^ 2 + 18029 * m + 5166) h1 hb ha hN (by rw [hk']; ring) ?_
    have h2 : ((k + 1 : ℕ) : ℚ) = (143 * m + 82) ^ 2 := by rw [← hk]; push_cast; ring
    have h3 : ((k - 2 : ℕ) : ℚ) = 13 * (1573 * m ^ 2 + 1804 * m + 517) := by
      rw [show k - 2 = 13 * (1573 * m ^ 2 + 1804 * m + 517) by omega]; push_cast; ring
    have h4 : (1573 * (m : ℚ) ^ 2 + 1804 * m + 517) ≠ 0 := by positivity
    rw [h2, h3]; push_cast; field_simp; ring
  · intro S h1 hN ha hb
    refine hasSol_of _ _ _ (13 * m + 7) (2 * (1859 * m ^ 2 + 2132 * m + 611))
      (16731 * m ^ 2 + 19175 * m + 5494) h1 hb ha hN (by rw [hk']; ring) ?_
    have h2 : ((k + 1 : ℕ) : ℚ) = (143 * m + 82) ^ 2 := by rw [← hk]; push_cast; ring
    have h3 : ((k - 2 : ℕ) : ℚ) = 11 * (1859 * m ^ 2 + 2132 * m + 611) := by
      rw [show k - 2 = 11 * (1859 * m ^ 2 + 2132 * m + 611) by omega]; push_cast; ring
    have h4 : (1859 * (m : ℚ) ^ 2 + 2132 * m + 611) ≠ 0 := by positivity
    rw [h2, h3]; push_cast; field_simp; ring

/-- The conjectured value fails for infinitely many primes. -/
theorem infinite_counterexamples :
    {p : ℕ | p.Prime ∧ MakerWins (p ^ 2) (p ^ 2 - 1) ∅ ∅}.Infinite := by
  have h : {p : ℕ | p.Prime ∧ (p : ZMod 143) = (82 : ℕ)}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod ((ZMod.isUnit_iff_coprime 82 143).mpr (by norm_num))
  refine (h.sdiff (Set.finite_lt_nat 82)).mono ?_
  rintro p ⟨⟨hp, hm⟩, h82⟩
  refine ⟨hp, ?_⟩
  have h1 : p % 143 = 82 := by
    have := (ZMod.natCast_eq_natCast_iff' p 82 143).mp hm
    simpa using this
  obtain ⟨m, rfl⟩ : ∃ m, p = 143 * m + 82 := ⟨p / 143, by omega⟩
  exact makerWins_family m

end RadoGame
#print axioms RadoGame.makerWins_43
#print axioms RadoGame.infinite_counterexamples
