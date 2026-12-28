/-
# Finite k-delicate overlap-free binary words

Przybocki (EJC 29(3) (2022) P3.7, Question 21) asks whether for every `k` there is a finite
overlap-free binary word such that changing between 1 and `k` of its letters always creates an
overlap. We prove that the Thue-Morse block of length `2 ^ r`, `r ≥ 3`, is one exactly when
`k < 2 ^ (r-2)`: its nearest other overlap-free word is at Hamming distance `2 ^ (r-2)`.

The proof is a descent. Words are functions on an interval `[lo, hi)` of `ℕ` in absolute
coordinates, so trimming an end letter needs no reindexing. The structure theorem of Restivo and
Salemi is not used: `mixed_of_anchor` proves directly the alignment that is needed.
-/
import Mathlib

namespace Delicate

/-- `z` has no overlap (a factor of length `2p+1` with period `p ≥ 1`) inside `[lo, hi)`. -/
def OF (z : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i p, lo ≤ i → 1 ≤ p → i + 2 * p < hi → ¬ ∀ j ≤ p, z (i + j) = z (i + j + p)

/-- The Thue-Morse word. -/
def tm (n : ℕ) : Bool := if h : n = 0 then false else xor (tm (n / 2)) (n % 2 == 1)
termination_by n
decreasing_by omega

theorem tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · rw [tm, dite_eq_right (by omega), show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]; simp

theorem tm_odd (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm, dite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 = 1 by omega]; simp

theorem tm4 (n : ℕ) : tm (4 * n) = tm n ∧ tm (4 * n + 1) = (!tm n) ∧ tm (4 * n + 2) = (!tm n) ∧
    tm (4 * n + 3) = tm n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 4 * n = 2 * (2 * n) by ring, tm_even, tm_even]
  · rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, tm_odd, tm_even]
  · rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, tm_even, tm_odd]
  · rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, tm_odd, tm_odd]; simp

/-- Thue: the Thue-Morse word is overlap-free. -/
theorem tm_overlapFree (p : ℕ) : ∀ i, 1 ≤ p → ¬ ∀ j ≤ p, tm (i + j) = tm (i + j + p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro i hp h
  rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
  · -- even period: halve
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · refine ih q (by omega) k (by omega) fun j hj => ?_
      have := h (2 * j) (by omega)
      rwa [show 2 * k + 2 * j = 2 * (k + j) by ring,
        show 2 * (k + j) + 2 * q = 2 * (k + j + q) by ring, tm_even, tm_even] at this
    · refine ih q (by omega) k (by omega) fun j hj => ?_
      have := h (2 * j) (by omega)
      rw [show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by ring,
        show 2 * (k + j) + 1 + 2 * q = 2 * (k + j + q) + 1 by ring, tm_odd, tm_odd] at this
      simpa using this
  · -- odd period: the factor alternates, but `4m+1, 4m+2` carry equal letters
    have ev : ∀ m, tm (2 * m) ≠ tm (2 * m + 1) := fun m => by rw [tm_even, tm_odd]; simp
    have alt : ∀ n, i ≤ n → n + 1 ≤ i + 2 * (2 * q + 1) → tm n ≠ tm (n + 1) := by
      intro n h1 h2
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ev m
      · by_cases h3 : 2 * m + 1 + 1 ≤ i + (2 * q + 1)
        · have a := h (2 * m + 1 - i) (by omega)
          have b := h (2 * m + 2 - i) (by omega)
          rw [show i + (2 * m + 1 - i) = 2 * m + 1 by omega] at a
          rw [show i + (2 * m + 2 - i) = 2 * m + 1 + 1 by omega] at b
          rw [a, b]
          have := ev (m + q + 1)
          rwa [show 2 * m + 1 + (2 * q + 1) = 2 * (m + q + 1) by ring,
            show 2 * m + 1 + 1 + (2 * q + 1) = 2 * (m + q + 1) + 1 by ring]
        · have a := h (2 * m + 1 - (2 * q + 1) - i) (by omega)
          have b := h (2 * m + 2 - (2 * q + 1) - i) (by omega)
          rw [show i + (2 * m + 1 - (2 * q + 1) - i) + (2 * q + 1) = 2 * m + 1 by omega,
            show i + (2 * m + 1 - (2 * q + 1) - i) = 2 * (m - q) by omega] at a
          rw [show i + (2 * m + 2 - (2 * q + 1) - i) + (2 * q + 1) = 2 * m + 1 + 1 by omega,
            show i + (2 * m + 2 - (2 * q + 1) - i) = 2 * (m - q) + 1 by omega] at b
          rw [← a, ← b]; exact ev _
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have a := alt i (by omega) (by omega)
      exact a (by simpa using h 0 (by omega))
    · obtain ⟨m, h1, h2⟩ : ∃ m, i ≤ 4 * m + 1 ∧ 4 * m + 1 ≤ i + 3 := ⟨(i + 2) / 4, by omega, by omega⟩
      obtain ⟨-, a, b, -⟩ := tm4 m
      exact alt (4 * m + 1) h1 (by omega) (a.trans b.symm)

theorem OF.no_aaa {z : ℕ → Bool} {lo hi : ℕ} (hz : OF z lo hi) (i : ℕ) (h1 : lo ≤ i) (h2 : i + 2 < hi)
    (a : z i = z (i + 1)) (b : z (i + 1) = z (i + 2)) : False :=
  hz i 1 h1 le_rfl (by omega) fun j hj => by
    interval_cases j
    · exact a
    · exact b

theorem OF.no_ababa {z : ℕ → Bool} {lo hi : ℕ} (hz : OF z lo hi) (i : ℕ) (h1 : lo ≤ i)
    (h2 : i + 4 < hi) (a : z i = z (i + 2)) (b : z (i + 1) = z (i + 3))
    (c : z (i + 2) = z (i + 4)) : False :=
  hz i 2 h1 (by omega) (by omega) fun j hj => by
    interval_cases j
    · exact a
    · exact b
    · exact c

/-- Two equal pairs an odd distance `d` apart: impossible unless `d = 3` at an end. -/
theorem no_parity_change {z : ℕ → Bool} {lo hi : ℕ} (hz : OF z lo hi) (d : ℕ) :
    ∀ a b, b = a + d → d % 2 = 1 → lo < a → b + 2 < hi → z a = z (a + 1) → z b = z (b + 1) →
      False := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a b hb hd ha hbh ea eb
  by_cases hc : ∃ c, a < c ∧ c < b ∧ z c = z (c + 1)
  · obtain ⟨c, h1, h2, h3⟩ := hc
    by_cases h4 : (c - a) % 2 = 1
    · exact ih (c - a) (by omega) a c (by omega) h4 ha (by omega) ea h3
    · exact ih (b - c) (by omega) c b (by omega) (by omega) (by omega) hbh h3 eb
  · push Not at hc
    subst hb
    by_cases h1 : d = 1
    · subst h1
      exact hz a 1 (by omega) le_rfl (by omega) fun j hj => by
        interval_cases j
        · simpa using ea
        · simpa using eb
    by_cases h3 : d = 3
    · subst h3
      have c1 := hc (a + 1) (by omega) (by omega)
      have c2 := hc (a + 2) (by omega) (by omega)
      obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
      simp only [add_assoc, Nat.reduceAdd] at *
      by_cases h0 : z e = z (e + 1)
      · exact hz e 1 (by omega) le_rfl (by omega) fun j hj => by
          interval_cases j <;> simp_all [add_assoc]
      by_cases h6 : z (e + 5) = z (e + 6)
      · exact hz (e + 4) 1 (by omega) le_rfl (by omega) fun j hj => by
          interval_cases j <;> simp_all [add_assoc]
      · exact hz e 3 (by omega) (by omega) (by omega) fun j hj => by
          interval_cases j <;> simp only [add_assoc, Nat.reduceAdd, add_zero] <;>
          revert ea eb c1 c2 h0 h6 <;>
          cases z e <;> cases z (e + 1) <;> cases z (e + 2) <;> cases z (e + 3) <;>
          cases z (e + 4) <;> cases z (e + 5) <;> cases z (e + 6) <;> simp
    · have c1 := hc (a + 1) (by omega) (by omega)
      have c2 := hc (a + 2) (by omega) (by omega)
      have c3 := hc (a + 3) (by omega) (by omega)
      have c4 := hc (a + 4) (by omega) (by omega)
      simp only [add_assoc, Nat.reduceAdd] at *
      exact hz (a + 1) 2 (by omega) (by omega) (by omega) fun j hj => by
        interval_cases j <;> simp only [add_assoc, Nat.reduceAdd, add_zero] <;>
        revert c1 c2 c3 c4 <;>
        cases z (a + 1) <;> cases z (a + 2) <;> cases z (a + 3) <;>
        cases z (a + 4) <;> cases z (a + 5) <;> simp

/-- An equal pair at an odd interior place makes every interior pair `2j, 2j+1` unequal. -/
theorem mixed_of_anchor {z : ℕ → Bool} {lo hi : ℕ} (hz : OF z lo hi) {m : ℕ} (hm : lo < 2 * m + 1)
    (hm' : 2 * m + 3 < hi) (e : z (2 * m + 1) = z (2 * m + 2)) {j : ℕ} (hj : lo < 2 * j)
    (hj' : 2 * j + 2 < hi) : z (2 * j) ≠ z (2 * j + 1) := by
  intro h
  rcases Nat.lt_or_ge (2 * j) (2 * m + 1) with h1 | h1
  · exact no_parity_change hz (2 * m + 1 - 2 * j) _ _ (by omega) (by omega) hj (by omega) h e
  · exact no_parity_change hz (2 * j - (2 * m + 1)) _ _ (by omega) (by omega) hm hj' e h

/-- The places of `[lo, hi)` where `z` differs from the Thue-Morse word. -/
def diff (z : ℕ → Bool) (lo hi : ℕ) : Finset ℕ := (Finset.Ico lo hi).filter fun i => z i ≠ tm i

/-- The first 16 letters of the Thue-Morse word, as the binary digits of a number. -/
theorem tm_bits : ∀ n < 16, tm n = Nat.testBit 27030 n := by
  intro n hn
  interval_cases n <;> simp [tm] <;> decide

/-- The word of length 16 with its letters at `i`, `j`, `k` changed. -/
def flip3 (i j k n : ℕ) : Bool := xor (Nat.testBit 27030 n) (n == i || n == j || n == k)

/-- Is there an overlap in the letters `lo, ..., hi - 1` of `flip3 i j k`? -/
def hasOverlap (lo hi i j k : ℕ) : Bool :=
  (List.range 16).any fun s => (List.range 8).any fun p =>
    decide (lo ≤ s) && decide (1 ≤ p) && decide (s + 2 * p < hi) &&
      (List.range (p + 1)).all fun l => flip3 i j k (s + l) == flip3 i j k (s + l + p)

theorem hasOverlap_spec {lo hi i j k : ℕ} (h : hasOverlap lo hi i j k = true) :
    ¬ OF (flip3 i j k) lo hi := by
  simp only [hasOverlap, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨s, -, p, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact fun hz => hz s p h1 h2 h3 fun l hl => h4 l (by omega)

theorem of_all {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true) : ∀ i < n, f i = true :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- `n` is a place of the trimmed block, or stands for no change. -/
def okPlace (a b n : ℕ) : Bool := decide (16 ≤ n) || (decide (a ≤ n) && decide (n < 16 - b))

def test16 (a b i j k : ℕ) : Bool :=
  i == j || i == k || j == k || !decide (i < 16) || !okPlace a b i || !okPlace a b j ||
    !okPlace a b k || hasOverlap a (16 - b) i j k

theorem test16_all : ((List.range 2).all fun a => (List.range 2).all fun b =>
    (List.range 16).all fun i => (List.range 19).all fun j => (List.range 19).all fun k =>
      test16 a b i j k) = true := by decide +kernel

/-- The check at length 16: changing one, two or three letters of the block of length 16, possibly
trimmed by one letter at either end, creates an overlap. Places from 16 on stand for no change. -/
theorem check16 {a b i j k : ℕ} (ha : a < 2) (hb : b < 2) (hi : i < 16) (hj : j < 19) (hk : k < 19)
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (h4 : a ≤ i) (h5 : i < 16 - b)
    (h6 : j < 16 → a ≤ j ∧ j < 16 - b) (h7 : k < 16 → a ≤ k ∧ k < 16 - b) :
    hasOverlap a (16 - b) i j k = true := by
  have key : test16 a b i j k = true :=
    of_all (of_all (of_all (of_all (of_all test16_all a ha) b hb) i hi) j hj) k hk
  have pl : ∀ n, (n < 16 → a ≤ n ∧ n < 16 - b) → okPlace a b n = true := fun n h => by
    simp only [okPlace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h' : n < 16
    · exact Or.inr (h h')
    · exact Or.inl (by omega)
  rw [test16, pl i fun _ => ⟨h4, h5⟩, pl j h6, pl k h7, beq_eq_false_iff_ne.mpr h1,
    beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, decide_eq_true hi] at key
  simpa only [Bool.not_true, Bool.false_or] using key

/-- The check at length 8: changing one letter of the block of length 8 creates an overlap. -/
theorem check8 : ∀ i < 8, hasOverlap 0 8 i 16 16 = true := by decide +kernel

theorem OF.congr {z w : ℕ → Bool} {lo hi : ℕ} (hz : OF z lo hi)
    (h : ∀ i, lo ≤ i → i < hi → z i = w i) : OF w lo hi := by
  intro i p h1 h2 h3 h4
  refine hz i p h1 h2 h3 fun j hj => ?_
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
  exact h4 j hj

theorem rigid16 {z : ℕ → Bool} {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hz : OF z a (16 - b))
    (hd : (diff z a (16 - b)).card < 4) : diff z a (16 - b) = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have mem : ∀ n ∈ diff z a (16 - b), a ≤ n ∧ n < 16 - b ∧ z n ≠ tm n := by
    intro n hn; simpa [diff, and_assoc] using hn
  obtain ⟨i1, i2, -⟩ := mem i hi
  -- pad the set of changed places to three elements
  obtain ⟨u, hu1, hu2, hu3⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁ := (diff z a (16 - b)).erase i) (s₂ := {16, 17}))
    (n := 2) (by rw [Finset.card_erase_of_mem hi]; omega)
    (le_trans (by simp) (Finset.card_le_card Finset.subset_union_right))
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hu3
  have hu : ∀ n ∈ ({j, k} : Finset ℕ), (n ∈ diff z a (16 - b) ∧ n ≠ i) ∨ n = 16 ∨ n = 17 := by
    intro n hn
    have := hu2 hn
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hj := hu j (by simp)
  have hk := hu k (by simp)
  have bd : ∀ n, ((n ∈ diff z a (16 - b) ∧ n ≠ i) ∨ n = 16 ∨ n = 17) →
      n < 19 ∧ i ≠ n ∧ (n < 16 → a ≤ n ∧ n < 16 - b) := by
    rintro n (⟨h1, h2⟩ | h | h)
    · have := mem n h1
      exact ⟨by omega, h2.symm, fun _ => ⟨this.1, this.2.1⟩⟩
    · omega
    · omega
  obtain ⟨j1, j2, j3⟩ := bd j hj
  obtain ⟨k1, k2, k3⟩ := bd k hk
  refine hasOverlap_spec (check16 (by omega) (by omega) (by omega) j1 k1 j2 k2 hjk i1 i2
    j3 k3) (hz.congr fun n h1 h2 => ?_)
  rw [flip3, ← tm_bits n (by omega)]
  by_cases h : n ∈ diff z a (16 - b)
  · have h3 := (mem n h).2.2
    have h4 : n = i ∨ n = j ∨ n = k := by
      by_cases h5 : n = i
      · exact Or.inl h5
      · have := hu1 (Finset.mem_erase.mpr ⟨h5, h⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    have h5 : (n == i || n == j || n == k) = true := by simpa [or_assoc] using h4
    rw [h5]
    revert h3; cases z n <;> cases tm n <;> simp
  · have h5 : (n == i || n == j || n == k) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro rfl
      · exact h hi
      · rcases hj with hj | hj | hj
        · exact h hj.1
        · omega
        · omega
      · rcases hk with hk | hk | hk
        · exact h hk.1
        · omega
        · omega
    rw [h5, Bool.xor_false]
    by_contra h3
    exact h (by simp only [diff, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩)

theorem rigid8 {z : ℕ → Bool} (hz : OF z 0 8) (hd : (diff z 0 8).card < 2) : diff z 0 8 = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
    (show (diff z 0 8).card = 1 by have := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega)
  have mem : ∀ n, n ∈ diff z 0 8 ↔ n < 8 ∧ z n ≠ tm n := by intro n; simp [diff]
  have i1 := (mem i).mp (by simp [hi])
  refine hasOverlap_spec (check8 i i1.1) (hz.congr fun n _ h2 => ?_)
  rw [flip3, ← tm_bits n (by omega)]
  have := mem n
  rw [hi, Finset.mem_singleton] at this
  have h16 : (n == 16) = false := by simp; omega
  by_cases h : n = i
  · have h3 := (this.mp h).2
    simp only [h, beq_self_eq_true, Bool.true_or, Bool.xor_true] at *
    revert h3; cases z i <;> cases tm i <;> simp
  · have h3 : z n = tm n := by by_contra h4; exact h (this.mpr ⟨h2, h4⟩)
    have h5 : (n == i) = false := by simpa using h
    simp [h3, h5, h16]

/-- **Rigidity.** An overlap-free word that differs from a Thue-Morse block of length `2 ^ (s+4)`,
possibly trimmed by one letter at either end, in fewer than `2 ^ (s+2)` places is equal to it. -/
theorem rigid (s : ℕ) : ∀ (z : ℕ → Bool) (a b : ℕ), a ≤ 1 → b ≤ 1 → OF z a (2 ^ (s + 4) - b) →
    (diff z a (2 ^ (s + 4) - b)).card < 2 ^ (s + 2) →
    ∀ i, a ≤ i → i < 2 ^ (s + 4) - b → z i = tm i := by
  induction s with
  | zero =>
    intro z a b ha hb hz hd i h1 h2
    have e := rigid16 ha hb (by simpa using hz) (by simpa using hd)
    by_contra h
    have : i ∈ diff z a (16 - b) := by
      simp only [diff, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨h1, by simpa using h2⟩, h⟩
    simp [e] at this
  | succ s ih =>
    intro z a b ha hb hz hd
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (s + 1) := ⟨_, rfl⟩
    have hM1 : 2 ≤ M := by
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [hM, pow_succ]; omega
    have e4 : 2 ^ (s + 1 + 4) = 16 * M := by rw [hM]; ring
    have e3 : 2 ^ (s + 4) = 8 * M := by rw [hM]; ring
    have e1 : 2 ^ (s + 1 + 2) = 4 * M := by rw [hM]; ring
    have e2 : 2 ^ (s + 2) = 2 * M := by rw [hM]; ring
    rw [e4] at hz hd ⊢
    rw [e1] at hd
    rw [e3, e2] at ih
    -- an equal pair at an odd interior place
    obtain ⟨m, hm1, hm2, anchor⟩ : ∃ m, a < 2 * m + 1 ∧ 2 * m + 3 < 16 * M - b ∧
        z (2 * m + 1) = z (2 * m + 2) := by
      by_contra hcon
      push Not at hcon
      -- the equal pairs of the Thue-Morse word at odd places: too many of them
      let f : ℕ → ℕ := fun q => if q = 0 then 3 else if q = 4 * M - 1 then 11 else 2 * q
      have hf : ∀ q < 4 * M, a < 2 * f q + 1 ∧ 2 * f q + 3 < 16 * M - b ∧
          tm (2 * f q + 1) = tm (2 * f q + 2) := by
        intro q hq
        simp only [f]
        split_ifs with h1 h2
        · exact ⟨by omega, by omega, by simp [tm]⟩
        · exact ⟨by omega, by omega, by simp [tm]⟩
        · refine ⟨by omega, by omega, ?_⟩
          obtain ⟨-, h3, h4, -⟩ := tm4 q
          rw [show 2 * (2 * q) = 4 * q by ring, h3, h4]
      have hg : ∀ q < 4 * M, ∃ i ∈ diff z a (16 * M - b), i = 2 * f q + 1 ∨ i = 2 * f q + 2 := by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := hf q hq
        have h4 := hcon (f q) h1 h2
        by_cases h5 : z (2 * f q + 1) = tm (2 * f q + 1)
        · refine ⟨2 * f q + 2, ?_, Or.inr rfl⟩
          simp only [diff, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨by omega, fun h => h4 (by rw [h5, h, h3])⟩
        · refine ⟨2 * f q + 1, ?_, Or.inl rfl⟩
          simp only [diff, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨by omega, h5⟩
      choose! g g1 g2 using hg
      have : (Finset.range (4 * M)).card ≤ (diff z a (16 * M - b)).card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro q hq
          exact g1 q (by simpa using hq)
        · intro q hq q' hq' h
          simp only [Finset.coe_range, Set.mem_Iio] at hq hq'
          have h1 := g2 q hq; have h2 := g2 q' hq'
          have h3 : f q = f q' := by omega
          simp only [f] at h3
          split_ifs at h3 <;> omega
      rw [Finset.card_range] at this
      omega
    have mixed : ∀ j, a < 2 * j → 2 * j + 2 < 16 * M - b → z (2 * j) ≠ z (2 * j + 1) :=
      fun j h1 h2 => mixed_of_anchor hz hm1 hm2 anchor h1 h2
    -- the trims one level down
    obtain ⟨a', ha', ha1, ha2⟩ : ∃ a', a' ≤ 1 ∧ a ≤ a' ∧ (a' = 0 → z 0 ≠ z 1) ∧
        (a' = 1 → a = 0 → z 0 = z 1) := by
      by_cases h : a = 0 ∧ z 0 ≠ z 1
      · exact ⟨0, by omega, by omega, fun _ => h.2, by omega⟩
      · refine ⟨1, le_rfl, ha, by omega, fun _ h0 => ?_⟩
        by_contra h'; exact h ⟨h0, h'⟩
    obtain ⟨b', hb', hb1, hb2⟩ : ∃ b', b' ≤ 1 ∧ b ≤ b' ∧
        (b' = 0 → z (16 * M - 2) ≠ z (16 * M - 1)) ∧
        (b' = 1 → b = 0 → z (16 * M - 2) = z (16 * M - 1)) := by
      by_cases h : b = 0 ∧ z (16 * M - 2) ≠ z (16 * M - 1)
      · exact ⟨0, by omega, by omega, fun _ => h.2, by omega⟩
      · refine ⟨1, le_rfl, hb, by omega, fun _ h0 => ?_⟩
        by_contra h'; exact h ⟨h0, h'⟩
    have mixed' : ∀ j, a' ≤ j → j < 8 * M - b' → z (2 * j + 1) = !z (2 * j) := by
      intro j h1 h2
      have : z (2 * j) ≠ z (2 * j + 1) := by
        by_cases h3 : a < 2 * j
        · by_cases h4 : 2 * j + 2 < 16 * M - b
          · exact mixed j h3 h4
          · have := hb2.1 (by omega)
            rwa [show 2 * j = 16 * M - 2 by omega, show 16 * M - 2 + 1 = 16 * M - 1 by omega]
        · have := ha2.1 (by omega)
          rwa [show j = 0 by omega]
      revert this; cases z (2 * j) <;> cases z (2 * j + 1) <;> simp
    -- descent
    have hy : ∀ j, a' ≤ j → j < 8 * M - b' → z (2 * j) = tm j := by
      refine ih (fun j => z (2 * j)) a' b' ha' hb' ?_ ?_
      · intro i p h1 h2 h3 h
        refine hz (2 * i) (2 * p) (by omega) (by omega) (by omega) fun j hj => ?_
        rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
        · have := h k (by omega)
          simpa [mul_add, add_assoc] using this
        · have := h k (by omega)
          rw [show 2 * i + (2 * k + 1) + 2 * p = 2 * (i + k + p) + 1 by ring,
            show 2 * i + (2 * k + 1) = 2 * (i + k) + 1 by ring,
            mixed' _ (by omega) (by omega), mixed' _ (by omega) (by omega)]
          simpa using this
      · set Y := diff (fun j => z (2 * j)) a' (8 * M - b') with hY
        have mem : ∀ j ∈ Y, a' ≤ j ∧ j < 8 * M - b' ∧ z (2 * j) ≠ tm j := by
          intro j hj; simpa [hY, diff, and_assoc] using hj
        have key : (Y.image (fun j => 2 * j) ∪ Y.image (fun j => 2 * j + 1)).card ≤
            (diff z a (16 * M - b)).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_union, Finset.mem_image] at hi
          simp only [diff, Finset.mem_filter, Finset.mem_Ico]
          rcases hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> obtain ⟨h1, h2, h3⟩ := mem j hj
          · exact ⟨by omega, by rwa [tm_even]⟩
          · exact ⟨by omega, by rw [tm_odd, mixed' j h1 h2]; simpa using h3⟩
        rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective,
          Finset.card_image_of_injective] at key
        · omega
        · intro x y h; simpa using h
        · intro x y h; simpa using h
        · rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨u, -, hu⟩ := h1; obtain ⟨v, -, hv⟩ := h2; omega
    have inner : ∀ i, 2 * a' ≤ i → i < 16 * M - 2 * b' → z i = tm i := by
      intro i h1 h2
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [tm_even]; exact hy j (by omega) (by omega)
      · rw [tm_odd, mixed' j (by omega) (by omega), hy j (by omega) (by omega)]
    -- the two ends
    have T : tm 0 = false ∧ tm 1 = true ∧ tm 2 = true ∧ tm 3 = false ∧ tm 4 = true ∧ tm 5 = false := by
      simp [tm]
    obtain ⟨T0, T1, T2, T3, T4, T5⟩ := T
    have left : ∀ i, a ≤ i → i < 2 * a' → z i = tm i := by
      intro i h1 h2
      have h12 := inner 2 (by omega) (by omega)
      have h13 := inner 3 (by omega) (by omega)
      have h14 := inner 4 (by omega) (by omega)
      have h15 := inner 5 (by omega) (by omega)
      rw [T2] at h12; rw [T3] at h13; rw [T4] at h14; rw [T5] at h15
      have one : z 1 = true := by
        by_contra h
        rw [Bool.not_eq_true] at h
        exact hz.no_ababa 1 ha (by omega) (h.trans h13.symm) (h12.trans h14.symm)
          (h13.trans h15.symm)
      by_cases h0 : a = 0
      · exact (hz.no_aaa 0 (by omega) (by omega) (ha2.2 (by omega) h0) (one.trans h12.symm)).elim
      · rw [show i = 1 by omega, one, T1]
    have right : ∀ i, 16 * M - 2 * b' ≤ i → i < 16 * M - b → z i = tm i := by
      intro i h1 h2
      obtain ⟨n, hn⟩ : ∃ n, 16 * M = 8 * n + 8 := ⟨2 * M - 1, by omega⟩
      obtain ⟨-, -, t2, t3⟩ := tm4 (2 * n)
      obtain ⟨t4, t5, t6, t7⟩ := tm4 (2 * n + 1)
      rw [tm_even] at t2 t3
      rw [tm_odd] at t4 t5 t6 t7
      simp only [← mul_assoc, mul_add, Nat.reduceMul, mul_one, add_assoc, Nat.reduceAdd,
        Bool.not_not] at t2 t3 t4 t5 t6 t7
      have h2' := inner (8 * n + 2) (by omega) (by omega)
      have h3' := inner (8 * n + 3) (by omega) (by omega)
      have h4' := inner (8 * n + 4) (by omega) (by omega)
      have h5' := inner (8 * n + 5) (by omega) (by omega)
      rw [t2] at h2'; rw [t3] at h3'; rw [t4] at h4'; rw [t5] at h5'
      have six : z (8 * n + 6) = tm n := by
        by_contra h
        have h : z (8 * n + 6) = !tm n := by
          exact Bool.eq_not_of_ne h
        exact hz.no_ababa (8 * n + 2) (by omega) (by omega) (h2'.trans h4'.symm)
          (h3'.trans h5'.symm) (h4'.trans h.symm)
      by_cases h0 : b = 0
      · have e := hb2.2 (by omega) h0
        rw [show 16 * M - 2 = 8 * n + 6 by omega, show 16 * M - 1 = 8 * n + 7 by omega] at e
        exact (hz.no_aaa (8 * n + 5) (by omega) (by omega) (h5'.trans six.symm) e).elim
      · rw [show i = 8 * n + 6 by omega, six, t6]
    intro i h1 h2
    by_cases h3 : i < 2 * a'
    · exact left i h1 h3
    by_cases h4 : i < 16 * M - 2 * b'
    · exact inner i (by omega) h4
    · exact right i (by omega) h2

/-- A finite binary word is overlap-free: no factor of length `2p+1` with period `p ≥ 1`. -/
def OverlapFree {n : ℕ} (w : Fin n → Bool) : Prop :=
  ¬ ∃ i p : ℕ, 1 ≤ p ∧ ∃ h : i + 2 * p < n,
    ∀ j, (hj : j ≤ p) → w ⟨i + j, by omega⟩ = w ⟨i + j + p, by omega⟩

/-- `w` is `k`-delicate overlap-free: it is nonempty and overlap-free, and changing between
1 and `k` of its letters always creates an overlap. -/
def IsDelicate (k : ℕ) {n : ℕ} (w : Fin n → Bool) : Prop :=
  0 < n ∧ OverlapFree w ∧
    ∀ w' : Fin n → Bool, 1 ≤ hammingDist w w' → hammingDist w w' ≤ k → ¬ OverlapFree w'

/-- **The lower bound**: another overlap-free word differs from the block of length `2 ^ r` in at
least `2 ^ (r-2)` places. -/
theorem le_hammingDist {r : ℕ} (hr : 3 ≤ r) {w : Fin (2 ^ r) → Bool} (hw : OverlapFree w)
    (hne : w ≠ fun i : Fin (2 ^ r) => tm i) : 2 ^ (r - 2) ≤ hammingDist (fun i : Fin (2 ^ r) => tm i) w := by
  by_contra hlt
  push Not at hlt
  let z : ℕ → Bool := fun i => if h : i < 2 ^ r then w ⟨i, h⟩ else false
  have hzv : ∀ i (h : i < 2 ^ r), z i = w ⟨i, h⟩ := fun i h => dite_eq_left h
  have hz : OF z 0 (2 ^ r) := by
    intro i p _ hp hi h
    refine hw ⟨i, p, hp, hi, fun j hj => ?_⟩
    have := h j hj
    rwa [hzv _ (by omega), hzv _ (by omega)] at this
  have hd : (diff z 0 (2 ^ r)).card ≤ hammingDist (fun i : Fin (2 ^ r) => tm i) w := by
    unfold hammingDist
    rw [← Finset.card_map Fin.valEmbedding]
    refine Finset.card_le_card fun i hi => ?_
    simp only [diff, Finset.mem_filter, Finset.mem_Ico] at hi
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨i, hi.1.2⟩, ?_, rfl⟩
    have := hi.2; rw [hzv i hi.1.2] at this; exact fun h => this h.symm
  have eq : ∀ i, i < 2 ^ r → z i = tm i := by
    rcases Nat.lt_or_ge r 4 with h | h
    · obtain rfl : r = 3 := by omega
      have e := rigid8 hz (lt_of_le_of_lt hd hlt)
      intro i hi
      by_contra h'
      have : i ∈ diff z 0 8 := by simp only [diff, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hi⟩, h'⟩
      simp [e] at this
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
      intro i hi
      exact rigid s z 0 0 (by omega) (by omega) (by simpa using hz)
        (by simpa using lt_of_le_of_lt hd hlt) i (by omega) (by simpa using hi)
  exact hne (funext fun i => by rw [← hzv i i.2]; exact eq i i.2)

/-- The factor of the Thue-Morse word of length `2 ^ (m+3)` that starts at `9 * 2 ^ m`. -/
def shifted (m : ℕ) (i : Fin (2 ^ (m + 3))) : Bool := tm (i + 9 * 2 ^ m)

/-- The block of length `8 * 2 ^ m` and the factor starting at `9 * 2 ^ m` differ in `2 * 2 ^ m`
places. -/
theorem shifted_card (m : ℕ) :
    ((Finset.range (8 * 2 ^ m)).filter fun i => tm i ≠ tm (i + 9 * 2 ^ m)).card = 2 * 2 ^ m := by
  induction m with
  | zero => 
    have : (Finset.range (8 * 2 ^ 0)).filter (fun i => tm i ≠ tm (i + 9 * 2 ^ 0)) = {1, 5} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        interval_cases i <;> simp [tm] at h2 ⊢
      · rintro (rfl | rfl) <;> simp [tm]
    rw [this]; rfl
  | succ m ih =>
    set Y := (Finset.range (8 * 2 ^ m)).filter fun i => tm i ≠ tm (i + 9 * 2 ^ m) with hY
    have : (Finset.range (8 * 2 ^ (m + 1))).filter (fun i => tm i ≠ tm (i + 9 * 2 ^ (m + 1))) =
        Y.image (fun j => 2 * j) ∪ Y.image (fun j => 2 * j + 1) := by
      ext i
      have e : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      simp only [hY, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, e]
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [show 2 * j + 9 * (2 * 2 ^ m) = 2 * (j + 9 * 2 ^ m) by ring, tm_even, tm_even]
        constructor
        · rintro ⟨h1, h2⟩; exact Or.inl ⟨j, ⟨by omega, h2⟩, rfl⟩
        · rintro (⟨k, ⟨h1, h2⟩, h3⟩ | ⟨k, -, h3⟩)
          · obtain rfl : k = j := by omega
            exact ⟨by omega, h2⟩
          · omega
      · rw [show 2 * j + 1 + 9 * (2 * 2 ^ m) = 2 * (j + 9 * 2 ^ m) + 1 by ring, tm_odd, tm_odd]
        constructor
        · rintro ⟨h1, h2⟩; exact Or.inr ⟨j, ⟨by omega, by simpa using h2⟩, rfl⟩
        · rintro (⟨k, -, h3⟩ | ⟨k, ⟨h1, h2⟩, h3⟩)
          · omega
          · obtain rfl : k = j := by omega
            exact ⟨by omega, by simpa using h2⟩
    rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective, ih]
    · ring
    · intro x y h; simpa using h
    · intro x y h; simpa using h
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨u, -, hu⟩ := h1; obtain ⟨v, -, hv⟩ := h2; omega

theorem shifted_overlapFree (m : ℕ) : OverlapFree (shifted m) := by
  rintro ⟨i, p, hp, _, h⟩
  refine tm_overlapFree p (i + 9 * 2 ^ m) hp fun j hj => ?_
  have := h j hj
  simp only [shifted] at this
  rwa [show i + j + 9 * 2 ^ m = i + 9 * 2 ^ m + j by ring,
    show i + j + p + 9 * 2 ^ m = i + 9 * 2 ^ m + j + p by ring] at this

/-- **The bound is attained.** -/
theorem shifted_dist (m : ℕ) :
    hammingDist (fun i : Fin (2 ^ (m + 3)) => tm i) (shifted m) = 2 ^ (m + 1) := by
  have e : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, ← shifted_card m]
  unfold hammingDist
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by have := x.2; simp; omega, hx.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨i, by omega⟩, ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- **Theorem.** For `r ≥ 3` the Thue-Morse block of length `2 ^ r` is `k`-delicate exactly when
`k < 2 ^ (r-2)`. -/
theorem thueMorse_isDelicate_iff {k r : ℕ} (hr : 3 ≤ r) :
    IsDelicate k (fun i : Fin (2 ^ r) => tm i) ↔ k < 2 ^ (r - 2) := by
  constructor
  · rintro ⟨-, -, h⟩
    by_contra hk
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
    have hd := shifted_dist m
    refine h (shifted m) ?_ ?_ (shifted_overlapFree m)
    · rw [hd]; exact Nat.one_le_two_pow
    · rw [hd]; rw [show m + 3 - 2 = m + 1 by omega] at hk; omega
  · intro hk
    refine ⟨by positivity, ?_, fun w h1 h2 hw => ?_⟩
    · rintro ⟨i, p, hp, _, h⟩
      exact tm_overlapFree p i hp h
    · have := le_hammingDist hr hw (by rintro rfl; rw [hammingDist_self] at h1; omega)
      omega

/-- **Przybocki's Question 21, overlap-free case: yes.** For every `k` there is a finite
`k`-delicate overlap-free binary word. -/
theorem exists_delicate_overlapFree (k : ℕ) : ∃ (n : ℕ) (w : Fin n → Bool), IsDelicate k w :=
  ⟨_, _, (thueMorse_isDelicate_iff (r := k + 3) (by omega)).mpr
    (lt_of_lt_of_le (Nat.lt_two_pow_self (n := k)) (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

end Delicate
