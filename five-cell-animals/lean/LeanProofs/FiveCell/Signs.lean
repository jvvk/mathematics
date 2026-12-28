import LeanProofs.FiveCell.Line

/-!
# The sign arrays of Case 3 of Theorem 2(b)

Signs are written in `ZMod 2`: `0` for `+1` and `1` for `-1`. The arrays are given by formulas
instead of the recurrence of the paper.
-/

namespace FiveCell

/-- Exactly one of the four possible copies has its centre at `(i, n)`. -/
def OneCentre (E F : ℤ → ℤ → ZMod 2) (i n : ℤ) : Prop :=
  (decide (E (i + 1) n = 0 ∧ E (i + 1) (n + 1) = 0)).toNat +
    (decide (E i n = 0 ∧ E i (n + 1) = 1)).toNat +
    ((decide (F (i - 1) n = 0 ∧ F (i - 1) (n - 1) = 0)).toNat +
    (decide (F i n = 0 ∧ F i (n - 1) = 1)).toNat) = 1

/-- Both arrays change sign after `L` steps in `i` and after `R` steps in `n`. -/
def SignArrays (L R : ℤ) : Prop :=
  ∃ E F : ℤ → ℤ → ZMod 2, (∀ i n, E (i + L) n = E i n + 1) ∧ (∀ i n, E i (n + R) = E i n + 1) ∧
    (∀ i n, F (i + L) n = F i n + 1) ∧ (∀ i n, F i (n + R) = F i n + 1) ∧ ∀ i n, OneCentre E F i n

theorem div_step {L : ℤ} (hL : 0 < L) (i : ℤ) :
    ((i + 1) % L = i % L + 1 ∧ (i + 1) / L = i / L) ∨
      (i % L + 1 = L ∧ (i + 1) % L = 0 ∧ (i + 1) / L = i / L + 1) := by
  have h1 := Int.emod_add_mul_ediv i L
  have h2 := Int.emod_nonneg i hL.ne'
  have h3 := Int.emod_lt_of_pos i hL
  by_cases h : i % L + 1 < L
  · left
    have : i + 1 = (i % L + 1) + L * (i / L) := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hL.ne',
      Int.emod_eq_of_lt (by omega) h, Int.ediv_eq_zero_of_lt (by omega) h]
    exact ⟨rfl, by ring⟩
  · right
    have e : i % L + 1 = L := by omega
    have : i + 1 = 0 + L * (i / L + 1) := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hL.ne']
    simp [e]

theorem div_shift {L : ℤ} (hL : 0 < L) (i : ℤ) : (i + L) % L = i % L ∧ (i + L) / L = i / L + 1 := by
  constructor
  · simp
  · rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hL.ne']

/-- `q` constant in time. `β` is any function that changes sign after `R` steps, and `m` of the
signs `q` are `-1`; the condition `hm` says that the array closes up after `L` steps. -/
theorem signArrays_time {L R m : ℤ} (hL : 0 < L) (hm1 : 1 ≤ m) (hmL : m < L) (β : ℤ → ZMod 2)
    (hβ : ∀ n, β (n + R) = β n + 1)
    (hm : ∀ n, ((L - m : ℤ) : ZMod 2) + β (n + 2 * m - L) = β n + 1) : SignArrays L R := by
  let q : ℤ → ZMod 2 := fun k ↦ if 1 ≤ k ∧ k ≤ m then 1 else 0
  let e : ℤ → ℤ → ZMod 2 := fun k n ↦
    if k ≤ 0 then β n else if k ≤ m then 1 + β (n + (k - 1)) else ((k - m : ℤ) : ZMod 2) + β (n + 2 * m - k)
  have two : (2 : ZMod 2) = 0 := by decide
  -- the recurrence (5) on `0 ≤ k < L`
  have step : ∀ k, 0 ≤ k → ∀ n, (q (k + 1) = 0 ∧
      e (k + 1) (n + 1) = 1 + q k + if q k = 1 then e k (n + 1) else e k n) ∨
      (q (k + 1) = 1 ∧ e (k + 1) n = 1 + q k + if q k = 1 then e k (n + 1) else e k n) := by
    intro k hk n
    rcases hk.eq_or_lt with rfl | hk
    · right; simp [q, e, hm1]
    rcases lt_trichotomy k m with h | rfl | h
    · right
      have a1 : q k = 1 := ite_eq_left ⟨by omega, by omega⟩
      have a2 : q (k + 1) = 1 := ite_eq_left ⟨by omega, by omega⟩
      simp only [a1, a2, e, ite_eq_right (show ¬k ≤ 0 by omega), ite_eq_right (show ¬k + 1 ≤ 0 by omega),
        ite_eq_left h.le, ite_eq_left (show k + 1 ≤ m by omega), ite_true, true_and]
      rw [show n + 1 + (k - 1) = n + (k + 1 - 1) by ring]
      linear_combination -two
    · left
      have a1 : q k = 1 := ite_eq_left ⟨by omega, le_rfl⟩
      have a2 : q (k + 1) = 0 := ite_eq_right (by omega)
      simp only [a1, a2, e, ite_eq_right (show ¬k ≤ 0 by omega), ite_eq_right (show ¬k + 1 ≤ 0 by omega),
        le_refl, ite_eq_right (show ¬k + 1 ≤ k by omega), ite_true, true_and]
      rw [show n + 1 + (k - 1) = n + 1 + 2 * k - (k + 1) by ring]
      push_cast; linear_combination -two
    · left
      have a1 : q k = 0 := ite_eq_right (by omega)
      have a2 : q (k + 1) = 0 := ite_eq_right (by omega)
      simp only [a1, a2, e, ite_eq_right (show ¬k ≤ 0 by omega), ite_eq_right (show ¬k + 1 ≤ 0 by omega),
        ite_eq_right (show ¬k ≤ m by omega), ite_eq_right (show ¬k + 1 ≤ m by omega), true_and]
      rw [show n + 1 + 2 * m - (k + 1) = n + 2 * m - k by ring]
      push_cast; simp; ring
  have qL : q L = q 0 := by simp [q]; omega
  have eL : ∀ n, e L n = e 0 n + 1 := fun n ↦ by
    simp only [e, ite_eq_right (show ¬L ≤ 0 by omega), ite_eq_right (show ¬L ≤ m by omega), le_refl, ite_true]
    exact hm n
  let Q : ℤ → ZMod 2 := fun i ↦ q (i % L)
  let E : ℤ → ℤ → ZMod 2 := fun i n ↦ ((i / L : ℤ) : ZMod 2) + e (i % L) n
  -- the recurrence for all `i`
  have rec' : ∀ i n, (Q (i + 1) = 0 ∧
      E (i + 1) (n + 1) = 1 + Q i + if Q i = 1 then E i (n + 1) else E i n) ∨
      (Q (i + 1) = 1 ∧ E (i + 1) n = 1 + Q i + if Q i = 1 then E i (n + 1) else E i n) := by
    intro i n
    have key := step (i % L) (Int.emod_nonneg i hL.ne') n
    rcases div_step hL i with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp only [Q, E, h1, h2]
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact .inl ⟨k1, by rw [k2]; split_ifs <;> ring⟩
      · exact .inr ⟨k1, by rw [k2]; split_ifs <;> ring⟩
    · rw [h0, qL] at key
      simp only [eL] at key
      simp only [Q, E, h1, h2]
      push_cast
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact .inl ⟨k1, by rw [show ∀ a b : ZMod 2, a + 1 + b = a + (b + 1) by intros; ring, k2]
                           split_ifs <;> ring⟩
      · exact .inr ⟨k1, by rw [show ∀ a b : ZMod 2, a + 1 + b = a + (b + 1) by intros; ring, k2]
                           split_ifs <;> ring⟩
  have eR : ∀ k n, e k (n + R) = e k n + 1 := fun k n ↦ by
    simp only [e]
    split_ifs
    · exact hβ n
    · rw [show n + R + (k - 1) = n + (k - 1) + R by ring, hβ]; ring
    · rw [show n + R + 2 * m - k = n + 2 * m - k + R by ring, hβ]; ring
  have EL : ∀ i n, E (i + L) n = E i n + 1 := fun i n ↦ by
    simp only [E, div_shift hL i]; push_cast; ring
  have ER : ∀ i n, E i (n + R) = E i n + 1 := fun i n ↦ by simp only [E, eR]; ring
  have QL : ∀ i, Q (i + L) = Q i := fun i ↦ by simp only [Q, div_shift hL i]
  refine ⟨E, fun i n ↦ Q (i + 1) + E (i + 1) (n + 1), EL, ER, fun i n ↦ ?_, fun i n ↦ ?_,
    fun i n ↦ ?_⟩
  · beta_reduce; rw [show i + L + 1 = i + 1 + L by ring, QL, EL]; ring
  · beta_reduce; rw [show n + R + 1 = n + 1 + R by ring, ER]; ring
  · have := rec' i n
    simp only [OneCentre, sub_add_cancel]
    revert this
    generalize Q i = a; generalize Q (i + 1) = b
    generalize E i n = p; generalize E i (n + 1) = p'
    generalize E (i + 1) n = r; generalize E (i + 1) (n + 1) = r'
    revert a b p p' r r'; decide

/-- `q` constant in space, given one period in time: `e 0, ..., e R` with `e R = -e 0`, and at each
time one of the three kinds of step. -/
theorem signArrays_space {L R : ℤ} (hR : 0 < R) (q : ℤ → ZMod 2) (e : ℤ → ℤ → ZMod 2)
    (hL : ∀ i n, e (i + L) n = e i n + 1) (hq : q R = q 0) (he : ∀ i, e i R = e i 0 + 1)
    (step : ∀ n, 0 ≤ n → n < R → (q n = 0 ∧ q (n + 1) = 0 ∧ ∀ i, e (i + 1) (n + 1) = e i n + 1) ∨
      (q n = 0 ∧ q (n + 1) = 1 ∧ ∀ i, e i (n + 1) = e i n) ∨
      (q n = 1 ∧ q (n + 1) = 0 ∧ ∀ i, e i (n + 1) = e i n + 1)) : SignArrays L R := by
  let Q : ℤ → ZMod 2 := fun n ↦ q (n % R)
  let E : ℤ → ℤ → ZMod 2 := fun i n ↦ ((n / R : ℤ) : ZMod 2) + e i (n % R)
  have rec' : ∀ n, (Q n = 0 ∧ Q (n + 1) = 0 ∧ ∀ i, E (i + 1) (n + 1) = E i n + 1) ∨
      (Q n = 0 ∧ Q (n + 1) = 1 ∧ ∀ i, E i (n + 1) = E i n) ∨
      (Q n = 1 ∧ Q (n + 1) = 0 ∧ ∀ i, E i (n + 1) = E i n + 1) := by
    intro n
    have key := step (n % R) (Int.emod_nonneg n hR.ne') (Int.emod_lt_of_pos n hR)
    have next : Q (n + 1) = q (n % R + 1) ∧
        ∀ i, E i (n + 1) = ((n / R : ℤ) : ZMod 2) + e i (n % R + 1) := by
      rcases div_step hR n with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨by simp only [Q, h1], fun i ↦ by simp only [E, h1, h2]⟩
      · refine ⟨by simp only [Q, h1, h0, hq], fun i ↦ ?_⟩
        simp only [E, h1, h2, h0, he]; push_cast; ring
    rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact .inl ⟨k1, by rw [next.1, k2], fun i ↦ by rw [next.2, k3]; simp only [E]; ring⟩
    · exact .inr (.inl ⟨k1, by rw [next.1, k2], fun i ↦ by rw [next.2, k3]⟩)
    · exact .inr (.inr ⟨k1, by rw [next.1, k2], fun i ↦ by rw [next.2, k3]; simp only [E]; ring⟩)
  have EL : ∀ i n, E (i + L) n = E i n + 1 := fun i n ↦ by simp only [E, hL]; ring
  have ER : ∀ i n, E i (n + R) = E i n + 1 := fun i n ↦ by
    simp only [E, div_shift hR n]; push_cast; ring
  have QR : ∀ n, Q (n + R) = Q n := fun n ↦ by simp only [Q, div_shift hR n]
  refine ⟨E, fun i n ↦ Q (n + 1) + E (i + 1) (n + 1), EL, ER, fun i n ↦ ?_, fun i n ↦ ?_,
    fun i n ↦ ?_⟩
  · beta_reduce; rw [show i + L + 1 = i + 1 + L by ring, EL]; ring
  · beta_reduce; rw [show n + R + 1 = n + 1 + R by ring, QR, ER]; ring
  · have h0 := rec' n
    simp only [OneCentre, sub_add_cancel]
    rcases h0 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · rw [k1, k2, k3 i]
      generalize E i n = p; generalize E i (n + 1) = p'; generalize E (i + 1) n = r
      revert p p' r; decide
    · rw [k1, k2, k3 i, k3 (i + 1)]
      generalize E i n = p; generalize E (i + 1) n = r
      revert p r; decide
    · rw [k1, k2, k3 i, k3 (i + 1)]
      generalize E i n = p; generalize E (i + 1) n = r
      revert p r; decide

theorem dig_one_step (n : ℤ) : (n % 2 = 0 ∧ dig 1 (n + 1) = dig 1 n) ∨
    (n % 2 = 1 ∧ dig 1 (n + 1) = dig 1 n + 1) := by
  unfold dig
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact .inl ⟨h, by rw [show (n + 1) / 2 ^ 1 = n / 2 ^ 1 by omega]⟩
  · refine .inr ⟨h, ?_⟩
    rw [show (n + 1) / 2 ^ 1 = n / 2 ^ 1 + 1 by omega]; push_cast; rfl

/-- The arrays exist for all powers of two. -/
theorem signArrays (s r : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) : SignArrays (2 ^ s) (2 ^ r) := by
  have flip : ∀ (j : ℕ) n, dig j (n + 2 ^ j) = dig j n + 1 := fun j n ↦
    dig_flip odd_one (by ring) n
  have big : ∀ j : ℕ, 2 ≤ j → ∃ k : ℤ, 1 ≤ k ∧ (2 : ℤ) ^ j = 4 * k := fun j hj ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨2 ^ i, one_le_pow₀ (by norm_num), by ring⟩
  have four : (4 : ZMod 2) = 0 := by decide
  rcases hs.eq_or_lt with rfl | hs2
  · -- `L = 2`
    refine signArrays_time (m := 1) (by norm_num) le_rfl (by norm_num) (dig r) (flip r) fun n ↦ ?_
    norm_num; ring
  obtain ⟨k, hk1, hk⟩ := big s hs2
  rcases hr.eq_or_lt with rfl | hr2
  · -- `R = 2`
    refine signArrays_space (by norm_num) (fun n ↦ (n : ZMod 2)) (fun i n ↦ dig s i + dig 1 n)
      (fun i n ↦ by rw [flip]; ring) (by decide) (fun i ↦ ?_) fun n h0 h1 ↦ ?_
    · have := flip 1 0
      rw [zero_add] at this; rw [this]; ring
    · have h2 : n = 0 ∨ n = 1 := by norm_num at h1; omega
      rcases h2 with rfl | rfl
      · exact .inr (.inl ⟨by simp, by simp, fun i ↦ by simp [dig]⟩)
      · exact .inr (.inr ⟨by simp, by decide, fun i ↦ by simp [dig, add_assoc]⟩)
  obtain ⟨l, hl1, hl⟩ := big r hr2
  by_cases hlt : r < s
  · -- `4 ≤ R < L`
    have hRL : (2 : ℤ) ^ r < 2 ^ s := pow_lt_pow_right₀ (by norm_num) hlt
    refine signArrays_time (m := 2 * (k - l)) (by positivity) (by omega) (by omega) (dig r) (flip r)
      fun n ↦ ?_
    have h1 := flip r (n - 2 ^ r)
    rw [sub_add_cancel] at h1
    rw [show n + 2 * (2 * (k - l)) - 2 ^ s = n - 2 ^ r by rw [hk, hl]; ring, h1, hk,
      show (4 * k - 2 * (k - l) : ℤ) = 2 * (k + l) by ring, even_cast (even_two_mul _)]
    generalize dig r (n - 2 ^ r) = x; revert x; decide
  · -- `R ≥ L ≥ 4`
    have hRL : (2 : ℤ) ^ s ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    have back : ∀ i, dig s (i - 2 ^ s) = dig s i + 1 := fun i ↦ by
      have := flip s (i - 2 ^ s)
      rw [sub_add_cancel] at this
      rw [this]; generalize dig s (i - 2 ^ s) = x; revert x; decide
    refine signArrays_space (by positivity) (fun n ↦ if n ≤ 2 ^ s then 0 else (n : ZMod 2))
      (fun i n ↦ if n ≤ 2 ^ s then (n : ZMod 2) + dig s (i - n) else
        dig s i + 1 + dig 1 (n - 2 ^ s)) (fun i n ↦ ?_) ?_ (fun i ↦ ?_) fun n h0 h1 ↦ ?_
    · split_ifs
      · rw [show i + 2 ^ s - n = i - n + 2 ^ s by ring, flip]; ring
      · rw [flip]; ring
    · simp only [show (0 : ℤ) ≤ 2 ^ s by positivity, ite_true]
      split_ifs
      · rfl
      · rw [hl]; push_cast; rw [four, zero_mul]
    · simp only [show (0 : ℤ) ≤ 2 ^ s by positivity, ite_true]
      split_ifs with h
      · have e : (2 : ℤ) ^ r = 2 ^ s := le_antisymm h hRL
        rw [e, back, hk]; push_cast; rw [four]; simp
      · have : dig 1 (2 ^ r - 2 ^ s) = 0 := by
          unfold dig
          rw [hl, hk, show (4 * l - 4 * k) / 2 ^ 1 = 2 * (l - k) by omega]
          exact even_cast (even_two_mul _)
        rw [this]; simp
    · have par : ((2 ^ s : ℤ) : ZMod 2) = 0 := by rw [hk]; push_cast; rw [four, zero_mul]
      rcases lt_trichotomy n (2 ^ s) with h | rfl | h
      · refine .inl ⟨ite_eq_left h.le, ite_eq_left (by omega), fun i ↦ ?_⟩
        simp only [ite_eq_left h.le, ite_eq_left (show n + 1 ≤ 2 ^ s by omega)]
        rw [show i + 1 - (n + 1) = i - n by ring]; push_cast; ring
      · refine .inr (.inl ⟨ite_eq_left le_rfl, ?_, fun i ↦ ?_⟩)
        · simp only [ite_eq_right (show ¬(2 : ℤ) ^ s + 1 ≤ 2 ^ s by omega)]
          rw [Int.cast_add, par]; simp
        · simp only [ite_eq_right (show ¬(2 : ℤ) ^ s + 1 ≤ 2 ^ s by omega), le_refl, ite_true]
          rw [par, back, show (2 : ℤ) ^ s + 1 - 2 ^ s = 1 by ring]; simp [dig]
      · have e1 : ¬n ≤ 2 ^ s := by omega
        have e2 : ¬n + 1 ≤ 2 ^ s := by omega
        simp only [ite_eq_right e1, ite_eq_right e2]
        rw [show n + 1 - 2 ^ s = n - 2 ^ s + 1 by ring]
        rcases dig_one_step (n - 2 ^ s) with ⟨p, hp⟩ | ⟨p, hp⟩
        · have hn : Even n := Int.even_iff.2 (by omega)
          refine .inr (.inl ⟨even_cast hn, odd_cast hn.add_one, fun i ↦ by rw [hp]⟩)
        · have hn : Odd n := Int.odd_iff.2 (by omega)
          exact .inr (.inr ⟨odd_cast hn, even_cast hn.add_one, fun i ↦ by rw [hp]; ring⟩)

end FiveCell
