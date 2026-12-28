import LeanProofs.FiveCell.Defs

/-!
# Five cells in a line: placement rules (Theorem 2 of the paper)

A copy is placed at a centre `(x, y)`. Its orientation is `0, 1, 2, 3` quarter-turns: horizontal
positive, vertical positive, horizontal negative, vertical negative. The placement rules are
`Bool`-valued functions of the centre. In each row (a class of `x + y` or `x + 2y` modulo 5) only
four candidate copies can cover a given cell, and the rules say that exactly one of them is there.
-/

namespace FiveCell

/-! ### Binary digits -/

/-- Binary digit `j` of an integer, read in `ZMod 2`. -/
def dig (j : ℕ) (n : ℤ) : ZMod 2 := ((n / 2 ^ j : ℤ) : ZMod 2)

theorem dig_add_mul (j : ℕ) (n m : ℤ) : dig j (n + 2 ^ j * m) = dig j n + (m : ZMod 2) := by
  unfold dig
  rw [Int.add_mul_ediv_left _ _ (by positivity)]
  push_cast; rfl

theorem odd_cast {m : ℤ} (h : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  have : (2 : ZMod 2) = 0 := by decide
  push_cast; rw [this]; ring

theorem even_cast {m : ℤ} (h : Even m) : (m : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := h
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  push_cast; exact this _

/-- Adding a number of valuation `j` changes digit `j`. -/
theorem dig_flip {j : ℕ} {d m : ℤ} (hm : Odd m) (hd : d = 2 ^ j * m) (n : ℤ) :
    dig j (n + d) = dig j n + 1 := by
  rw [hd, dig_add_mul, odd_cast hm]

/-- Adding a number of larger valuation does not change digit `j`. -/
theorem dig_keep {j s : ℕ} (hj : j < s) {d m : ℤ} (hd : d = 2 ^ s * m) (n : ℤ) :
    dig j (n + d) = dig j n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [hd, show (2 : ℤ) ^ (j + k + 1) * m = 2 ^ j * (2 * (2 ^ k * m)) by ring, dig_add_mul,
    even_cast (even_two_mul _), add_zero]

theorem exists_two_pow_mul_odd {d : ℤ} (hd : d ≠ 0) : ∃ (j : ℕ) (m : ℤ), Odd m ∧ d = 2 ^ j * m := by
  obtain ⟨j, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd)
  rcases Int.natAbs_eq d with e | e
  · exact ⟨j, m, by exact_mod_cast hm, by rw [e, h]; push_cast; ring⟩
  · exact ⟨j, -m, by simpa using (by exact_mod_cast hm : Odd (m : ℤ)), by rw [e, h]; push_cast; ring⟩

/-! ### From placement rules to tilings -/

/-- The centre of a copy with orientation `k` whose cell `a` lies at `(x, y)`. -/
def centre (k : Fin 4) (a x y : ℤ) : ℤ × ℤ :=
  match k with
  | 0 => (x - a, y)
  | 1 => (x, y - a)
  | 2 => (x + a, y)
  | 3 => (x, y + a)

/-- The line animal with parameters `c`. -/
def lineSet (P : Finset ℤ) : Finset (ℤ × ℤ) := P.image fun a ↦ (a, 0)

theorem tilesPlane_of_count (c : Fin 5 → ℤ)
    (S : Fin 4 → ℤ × ℤ → Bool)
    (h : ∀ x y, ∑ k, ∑ i, (S k (centre k (c i) x y)).toNat = 1) :
    TilesPlane (lineSet (Finset.univ.image c)) := by
  refine ⟨fun k ↦ {p | S k p = true}, fun ⟨x, y⟩ ↦ ?_⟩
  have hcen : ∀ k a, (x, y) - rot k (a, 0) = centre k a x y := by
    intro k a; fin_cases k <;> simp [rot, centre]
  have h1 : (Finset.univ.filter fun t : Fin 4 × Fin 5 ↦ S t.1 (centre t.1 (c t.2) x y) = true).card
      = 1 := by
    refine Eq.trans ?_ (h x y)
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    cases S k (centre k (c i) x y) <;> rfl
  obtain ⟨⟨k, i⟩, ht⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ t : Fin 4 × Fin 5, S t.1 (centre t.1 (c t.2) x y) = true ↔ t = (k, i) := fun t ↦ by
    simpa using Finset.ext_iff.1 ht t
  refine ⟨(k, rot k (c i, 0)), ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (by simp))
  · simpa [hcen] using (hmem (k, i)).2 rfl
  · rintro ⟨k', b⟩ ⟨hb, hS⟩
    simp only [lineSet, Finset.mem_image, Finset.mem_univ, true_and] at hb hS
    obtain ⟨_, ⟨_, ⟨i', rfl⟩, rfl⟩, rfl⟩ := hb
    have h2 := (hmem (k', i')).1 (by simpa [hcen] using hS)
    simp only [Prod.mk.injEq] at h2
    rw [h2.1, h2.2]

theorem mem_five' {a b c d e : ZMod 5} (h : [a, b, c, d, e].Nodup) (r : ZMod 5) :
    r = a ∨ r = b ∨ r = c ∨ r = d ∨ r = e := by
  have : [a, b, c, d, e].toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h]; rfl)
  have h1 : r ∈ [a, b, c, d, e].toFinset := by rw [this]; exact Finset.mem_univ r
  simpa using h1

/-- `x + y` modulo 5. -/
def row (p : ℤ × ℤ) : ZMod 5 := ((p.1 + p.2 : ℤ) : ZMod 5)

theorem row_centre (k : Fin 4) (a x y : ℤ) :
    row (centre k a x y) = row (x, y) - (if k = 0 ∨ k = 1 then (a : ZMod 5) else -a) := by
  fin_cases k <;> simp [row, centre] <;> ring_nf

/-- The number of positive copies whose cell `a` may cover `(x, y)`. -/
def pos (S : Fin 4 → ℤ × ℤ → Bool) (a x y : ℤ) : ℕ :=
  (S 0 (x - a, y)).toNat + (S 1 (x, y - a)).toNat

/-- The number of negative copies whose cell `a` may cover `(x, y)`. -/
def neg (S : Fin 4 → ℤ × ℤ → Bool) (a x y : ℤ) : ℕ :=
  (S 2 (x + a, y)).toNat + (S 3 (x, y + a)).toNat

/-- Counting by rows, when positive copies have their centres in row `0` and negative ones in row
`h`. -/
theorem count_rows (S : Fin 4 → ℤ × ℤ → Bool) (h : ZMod 5) (c : Fin 5 → ℤ) (x y : ℤ) :
    ∑ k, ∑ i, ((decide (row (centre k (c i) x y) = if k = 0 ∨ k = 1 then 0 else h) &&
      S k (centre k (c i) x y))).toNat =
    ∑ i, ((if row (x, y) = c i then pos S (c i) x y else 0) +
      (if row (x, y) = h - c i then neg S (c i) x y else 0)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_four, row_centre]
  have e1 : (row (x, y) - (c i : ZMod 5) = 0) = (row (x, y) = c i) := by rw [sub_eq_zero]
  have e2 : (row (x, y) - -(c i : ZMod 5) = h) = (row (x, y) = h - c i) := by
    rw [sub_neg_eq_add, eq_sub_iff_add_eq]
  simp only [Fin.isValue, true_or, or_true, ite_true, e1, e2, pos, neg, centre,
    show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
    show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide, ite_false]
  have d1 : ∀ (P : Prop) [Decidable P] (m : Bool), (decide P && m).toNat = if P then m.toNat else 0 :=
    fun P _ m ↦ by by_cases hP : P <;> simp [hP]
  simp only [d1]
  split_ifs <;> ring

/-- Type `2,1,1,1`: positive copies in row `0`, negative copies in row `h`. -/
theorem tiles_one_pair {d u v w : ℤ} {h : ZMod 5} (hd : (d : ZMod 5) = 0)
    (hn : [0, (u : ZMod 5), (v : ZMod 5), (w : ZMod 5), h].Nodup)
    (huv : (u : ZMod 5) + v = h) (hw : (w : ZMod 5) + w = h) (S : Fin 4 → ℤ × ℤ → Bool)
    (h0 : ∀ x y, pos S 0 x y + pos S d x y = 1) (hh : ∀ x y, neg S 0 x y + neg S d x y = 1)
    (hu : ∀ x y, pos S u x y + neg S v x y = 1) (hv : ∀ x y, pos S v x y + neg S u x y = 1)
    (hw' : ∀ x y, pos S w x y + neg S w x y = 1) : TilesPlane (lineSet {0, d, u, v, w}) := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn'
  have := tilesPlane_of_count ![0, d, u, v, w]
    (fun k p ↦ decide (row p = if k = 0 ∨ k = 1 then 0 else h) && S k p) fun x y ↦ by
      rw [count_rows]
      have m1 : h - (u : ZMod 5) = v := by rw [← huv]; ring
      have m2 : h - (v : ZMod 5) = u := by rw [← huv]; ring
      have m3 : h - (w : ZMod 5) = w := by rw [← hw]; ring
      simp only [Fin.sum_univ_five, Matrix.cons_val, Int.cast_zero, hd, sub_zero, m1, m2, m3]
      rcases mem_five' hn (row (x, y)) with e | e | e | e | e <;> rw [e]
      · simpa [n1, n2, n3, n4] using h0 x y
      · simpa [Ne.symm n1, n5, n6, n7] using hu x y
      · have := hv x y
        simp [Ne.symm n2, Ne.symm n5, n8, n9]; omega
      · simpa [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10] using hw' x y
      · simpa [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10] using hh x y
  convert this using 2
  ext z; simp [Fin.exists_fin_succ, eq_comm]

/-- Type `2,2,1` with nonzero label sum: one copy at each centre in row `0`. -/
theorem tiles_two_pairs {a b c d : ℤ}
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0)
    (S : Fin 4 → ℤ × ℤ → Bool) (h0 : ∀ x y, pos S 0 x y + neg S 0 x y = 1)
    (h1 : ∀ x y, pos S a x y + pos S b x y = 1) (h2 : ∀ x y, neg S a x y + neg S b x y = 1)
    (h3 : ∀ x y, pos S c x y + pos S d x y = 1) (h4 : ∀ x y, neg S c x y + neg S d x y = 1) :
    TilesPlane (lineSet {0, a, b, c, d}) := by
  have labels : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x ≠ y → x + y ≠ 0 →
      [0, x, y, -x, -y].Nodup := by decide
  have hn := labels _ _ hr hs hrs hsum
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn'
  have := tilesPlane_of_count ![0, a, b, c, d]
    (fun k p ↦ decide (row p = if k = 0 ∨ k = 1 then 0 else 0) && S k p) fun x y ↦ by
      rw [count_rows]
      simp only [Fin.sum_univ_five, Matrix.cons_val, Int.cast_zero, zero_sub, neg_zero, ← eab,
        ← ecd]
      rcases mem_five' hn (row (x, y)) with e | e | e | e | e <;> rw [e]
      · simpa only [n1, n2, n3, n4, ite_true, ite_false, add_zero] using h0 x y
      · simpa only [Ne.symm n1, n5, n6, n7, ite_true, ite_false, add_zero, zero_add] using h1 x y
      · simpa only [Ne.symm n2, Ne.symm n5, n8, n9, ite_true, ite_false, add_zero, zero_add]
          using h3 x y
      · simpa only [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10, ite_true, ite_false, add_zero,
          zero_add] using h2 x y
      · simpa only [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10, ite_true, ite_false, add_zero,
          zero_add] using h4 x y
  convert this using 2
  ext z; simp [Fin.exists_fin_succ, eq_comm]

/-! ### Theorem 2(a), type `2,1,1,1` -/

theorem line_a {d u v w : ℤ} {h : ZMod 5} (hd0 : d ≠ 0) (hd : (d : ZMod 5) = 0)
    (hn : [0, (u : ZMod 5), (v : ZMod 5), (w : ZMod 5), h].Nodup)
    (huv : (u : ZMod 5) + v = h) (hw : (w : ZMod 5) + w = h)
    (hodd : Odd d ∨ Odd u ∨ Odd v ∨ Odd w) : TilesPlane (lineSet {0, d, u, v, w}) := by
  have h2 : ∀ a b : ℤ, ((a - b : ℤ) : ZMod 2) = a + b := fun a b ↦ by
    have : ∀ x y : ZMod 2, x - y = x + y := by decide
    push_cast; exact this _ _
  have two : (2 : ZMod 2) = 0 := by decide
  by_cases hp : Odd (u - v)
  · -- Case 1: four orientations, heights `x - y`
    have hS : ((u : ZMod 2)) + v = 1 := by rw [← h2]; exact odd_cast hp
    have hSd : u + v - d ≠ 0 := fun e ↦ by
      have : ((u + v - d : ℤ) : ZMod 5) = 0 := by rw [e]; rfl
      push_cast at this
      rw [huv, hd, sub_zero] at this
      simp [this] at hn
    -- `j ≥ 1` is the valuation of the even one of `d` and `S - d`
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ((∀ n, dig j (n + d) = dig j n + 1) ∧ (d : ZMod 2) = 0) ∨
        ((∀ n, dig j (n + (u + v - d)) = dig j n + 1) ∧ (d : ZMod 2) = 1) := by
      rcases Int.even_or_odd d with e | e
      · obtain ⟨j, m, hm, hj⟩ := exists_two_pow_mul_odd hd0
        exact ⟨j, .inl ⟨dig_flip hm hj, even_cast e⟩⟩
      · obtain ⟨j, m, hm, hj⟩ := exists_two_pow_mul_odd hSd
        exact ⟨j, .inr ⟨dig_flip hm hj, odd_cast e⟩⟩
    let X : ZMod 2 → ℤ → Bool := fun b n ↦ decide ((n : ZMod 2) = 0 ∧ dig j n = b)
    have A : ∀ b n, (X b n).toNat + (X b (n - (u + v))).toNat + (X b (n - d)).toNat +
        (X b (n - (u + v) + d)).toNat = 1 := by
      intro b n
      have c1 : ((n - (u + v) : ℤ) : ZMod 2) = n + 1 := by
        push_cast; linear_combination -hS - two
      rcases hj with ⟨f, hd2⟩ | ⟨f, hd2⟩
      · have f1 := f (n - d)
        rw [sub_add_cancel] at f1
        have f2 := f (n - (u + v))
        simp only [X, f1, f2]
        rw [Int.cast_sub n d, Int.cast_add _ d, c1, hd2]
        generalize dig j (n - d) = α
        generalize dig j (n - (u + v)) = β
        generalize (n : ZMod 2) = n'
        revert b α β n'; decide
      · have f1 := f (n - (u + v))
        rw [show n - (u + v) + (u + v - d) = n - d by ring] at f1
        have f2 := f (n - (u + v) + d)
        rw [show n - (u + v) + d + (u + v - d) = n by ring] at f2
        simp only [X, f1, f2]
        rw [Int.cast_sub n d, Int.cast_add _ d, c1, hd2]
        generalize dig j (n - (u + v) + d) = α
        generalize dig j (n - (u + v)) = β
        generalize (n : ZMod 2) = n'
        revert b α β n'; decide
    have B : ∀ n m : ℤ, (n : ZMod 2) = m + 1 →
        (X 0 n).toNat + (X 1 n).toNat + (X 0 m).toNat + (X 1 m).toNat = 1 := by
      intro n m hnm
      simp only [X, hnm]
      generalize dig j n = α
      generalize dig j m = β
      generalize (m : ZMod 2) = m'
      revert α β m'; decide
    refine tiles_one_pair hd hn huv hw
      ![fun p ↦ X 0 (p.1 - p.2), fun p ↦ X 0 (p.1 - p.2 - (u + v)),
        fun p ↦ X 1 (p.1 - p.2 - (u + v)), fun p ↦ X 1 (p.1 - p.2)] ?_ ?_ ?_ ?_ ?_
    -- the partition used in rows `0` and `h`
    · intro x y; have := A 0 (x - y); simp only [pos, Matrix.cons_val]
      rw [show x - 0 - y = x - y by ring, show x - (y - 0) - (u + v) = x - y - (u + v) by ring,
        show x - d - y = x - y - d by ring, show x - (y - d) - (u + v) = x - y - (u + v) + d by ring]
      omega
    · intro x y; have := A 1 (x - y); simp only [neg, Matrix.cons_val]
      rw [show x + 0 - y - (u + v) = x - y - (u + v) by ring, show x - (y + 0) = x - y by ring,
        show x + d - y - (u + v) = x - y - (u + v) + d by ring, show x - (y + d) = x - y - d by ring]
      omega
    · intro x y
      have := B (x - y - u) (x - y - v) (by push_cast; linear_combination hS - two * u)
      simp only [pos, neg, Matrix.cons_val]
      rw [show x - u - y = x - y - u by ring, show x - (y - u) - (u + v) = x - y - v by ring,
        show x + v - y - (u + v) = x - y - u by ring, show x - (y + v) = x - y - v by ring]
      omega
    · intro x y
      have := B (x - y - u) (x - y - v) (by push_cast; linear_combination hS - two * u)
      simp only [pos, neg, Matrix.cons_val]
      rw [show x - v - y = x - y - v by ring, show x - (y - v) - (u + v) = x - y - u by ring,
        show x + u - y - (u + v) = x - y - v by ring, show x - (y + u) = x - y - u by ring]
      omega
    · intro x y
      have := B (x - y - w) (x - y + w - (u + v))
        (by push_cast; linear_combination hS - two * (w - u - v) - two * (u + v))
      simp only [pos, neg, Matrix.cons_val]
      rw [show x - w - y = x - y - w by ring, show x - (y - w) - (u + v) = x - y + w - (u + v) by ring,
        show x + w - y - (u + v) = x - y + w - (u + v) by ring, show x - (y + w) = x - y - w by ring]
      omega
  · have hS : (u : ZMod 2) = v := by
      have := even_cast (Int.not_odd_iff_even.1 hp)
      rw [h2] at this
      linear_combination this - two * v
    rcases Int.even_or_odd d with e | e
    · -- Case 3: the axis depends on the parity of `x`, the digit on `x + y`
      obtain ⟨s, m, hm, hs⟩ := exists_two_pow_mul_odd hd0
      have hd2 : (d : ZMod 2) = 0 := even_cast e
      obtain ⟨c, hcu, hcw⟩ : ∃ c : ℤ, ((u : ZMod 2) = 0 → u + v = c) ∧
          ((w : ZMod 2) = 0 → w + w = c) := by
        by_cases hu0 : (u : ZMod 2) = 0
        · refine ⟨u + v, fun _ ↦ rfl, fun hw0 ↦ ?_⟩
          rcases hodd with h | h | h | h
          · simp [odd_cast h] at hd2
          · simp [odd_cast h] at hu0
          · simp [hS, odd_cast h] at hu0
          · simp [odd_cast h] at hw0
        · exact ⟨w + w, fun h ↦ absurd h hu0, fun _ ↦ rfl⟩
      let S : Fin 4 → ℤ × ℤ → Bool :=
        ![fun p ↦ decide ((p.1 : ZMod 2) = 0 ∧ dig s (p.1 + p.2) = 0),
          fun p ↦ decide ((p.1 : ZMod 2) = 1 ∧ dig s (p.1 + p.2) = 1),
          fun p ↦ decide ((p.1 : ZMod 2) = 1 ∧ dig s (p.1 + p.2 - c) = 0),
          fun p ↦ decide ((p.1 : ZMod 2) = 0 ∧ dig s (p.1 + p.2 - c) = 1)]
      -- a pair of mates `a, b`: equal parity, and `a + b = c` if they are even
      have C : ∀ a b : ℤ, (a : ZMod 2) = b → ((a : ZMod 2) = 0 → a + b = c) → ∀ x y,
          pos S a x y + neg S b x y = 1 := by
        intro a b hab hc x y
        have e1 : (a : ZMod 2) = 0 → dig s (x + y + b - c) = dig s (x + y - a) := fun h ↦ by
          rw [← hc h]; congr 1; ring
        simp only [pos, neg, S, Matrix.cons_val]
        rw [show x - a + y = x + y - a by ring, show x + (y - a) = x + y - a by ring,
          show x + b + y - c = x + y + b - c by ring, show x + (y + b) - c = x + y + b - c by ring]
        push_cast
        rw [← hab]
        revert e1
        generalize dig s (x + y + b - c) = β
        generalize dig s (x + y - a) = α
        generalize (a : ZMod 2) = a'
        generalize (x : ZMod 2) = x'
        revert a' x' α β; decide
      refine tiles_one_pair hd hn huv hw S ?_ ?_ (C u v hS hcu)
        (C v u hS.symm fun h ↦ by rw [add_comm]; exact hcu (hS.trans h)) (C w w rfl hcw)
      · intro x y
        have f := dig_flip hm hs (x + y - d)
        rw [sub_add_cancel] at f
        simp only [pos, S, Matrix.cons_val]
        rw [show x - 0 + y = x + y by ring, show x + (y - 0) = x + y by ring,
          show x - d + y = x + y - d by ring, show x + (y - d) = x + y - d by ring, f]
        push_cast
        rw [hd2]
        generalize dig s (x + y - d) = α
        generalize (x : ZMod 2) = x'
        revert x' α; decide
      · intro x y
        have f := dig_flip hm hs (x + y - c)
        simp only [neg, S, Matrix.cons_val]
        rw [show x + 0 + y - c = x + y - c by ring, show x + (y + 0) - c = x + y - c by ring,
          show x + d + y - c = x + y - c + d by ring, show x + (y + d) - c = x + y - c + d by ring, f]
        push_cast
        rw [hd2]
        generalize dig s (x + y - c) = α
        generalize (x : ZMod 2) = x'
        revert x' α; decide
    · -- Case 2: translations and half-turns, by the parity of `x`
      have hd2 : (d : ZMod 2) = 1 := odd_cast e
      refine tiles_one_pair hd hn huv hw
        ![fun p ↦ decide ((p.1 : ZMod 2) = 0), fun _ ↦ false,
          fun p ↦ decide ((p.1 : ZMod 2) = 1), fun _ ↦ false] ?_ ?_ ?_ ?_ ?_
      all_goals
        intro x y
        simp only [pos, neg, Matrix.cons_val]
        push_cast
        try rw [hd2]
        try rw [hS]
      · generalize (x : ZMod 2) = x'; revert x'; decide
      · generalize (x : ZMod 2) = x'; revert x'; decide
      · generalize (x : ZMod 2) = x'; generalize (v : ZMod 2) = v'; revert x' v'; decide
      · generalize (x : ZMod 2) = x'; generalize (v : ZMod 2) = v'; revert x' v'; decide
      · generalize (x : ZMod 2) = x'; generalize (w : ZMod 2) = w'; revert x' w'; decide

/-! ### Theorem 2(c): equal valuations -/

/-- Two pairs with labels not opposite and pair differences of equal valuation: half-turns. -/
theorem line_c_same {a b c d m m' : ℤ} {s : ℕ} (hm : Odd m) (hm' : Odd m')
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ s * m')
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0) :
    TilesPlane (lineSet {0, a, b, c, d}) := by
  have bit : ∀ α : ZMod 2, (decide (α + 1 = 0)).toNat + (decide (α = 0)).toNat = 1 ∧
      (decide (α = 1)).toNat + (decide (α + 1 = 1)).toNat = 1 ∧
      (decide (α = 0)).toNat + (decide (α = 1)).toNat = 1 := by decide
  have f1 := dig_flip hm hl
  have f2 := dig_flip hm' hg
  refine tiles_two_pairs eab ecd hr hs hrs hsum
    ![fun p ↦ decide (dig s p.1 = 0), fun _ ↦ false, fun p ↦ decide (dig s p.1 = 1),
      fun _ ↦ false] ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x y
    simp only [pos, neg, Matrix.cons_val, sub_zero, add_zero, Bool.toNat_false]
  · exact (bit _).2.2
  · rw [show x - a = x - b + (b - a) by ring, f1]; exact (bit _).1
  · rw [show x + b = x + a + (b - a) by ring, f1]; exact (bit _).2.1
  · rw [show x - c = x - d + (d - c) by ring, f2]; exact (bit _).1
  · rw [show x + d = x + c + (d - c) by ring, f2]; exact (bit _).2.1

/-- `x + 2y` modulo 5: a quarter-turn doubles it. -/
def row₂ (p : ℤ × ℤ) : ZMod 5 := ((p.1 + 2 * p.2 : ℤ) : ZMod 5)

/-- Two pairs with opposite labels and pair differences of equal valuation: quarter-turns, coloured
by the sum of digit `s` of `x` and digit `s` of `y`. -/
theorem line_c_opposite {a b c d m m' : ℤ} {s : ℕ} (hm : Odd m) (hm' : Odd m')
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ s * m')
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hrs : (c : ZMod 5) = -a) : TilesPlane (lineSet {0, a, b, c, d}) := by
  have labels : ∀ x : ZMod 5, x ≠ 0 → [0, x, -x, 2 * x, -(2 * x)].Nodup := by decide
  have hn := labels _ hr
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn'
  have f1 := dig_flip hm hl
  have f2 := dig_flip hm' hg
  let T : Fin 4 → ℤ × ℤ → Bool := ![fun p ↦ decide (dig s p.1 + dig s p.2 = 0),
    fun p ↦ decide (dig s p.1 + dig s p.2 = 1), fun _ ↦ false, fun _ ↦ false]
  have := tilesPlane_of_count ![0, a, b, c, d] (fun k p ↦ decide (row₂ p = 0) && T k p) fun x y ↦ by
    have r0 : ∀ e : ℤ, (row₂ (x - e, y) = 0) = (row₂ (x, y) = e) := fun e ↦ by
      rw [← sub_eq_zero (a := row₂ (x, y))]; simp only [row₂]; push_cast; ring_nf
    have r1 : ∀ e : ℤ, (row₂ (x, y - e) = 0) = (row₂ (x, y) = 2 * e) := fun e ↦ by
      rw [← sub_eq_zero (a := row₂ (x, y))]; simp only [row₂]; push_cast; ring_nf
    have d1 : ∀ (P : Prop) [Decidable P] (m : Bool),
        (decide P && m).toNat = if P then m.toNat else 0 :=
      fun P _ m ↦ by by_cases hP : P <;> simp [hP]
    simp only [Fin.sum_univ_four, Fin.sum_univ_five, Matrix.cons_val, centre, T, d1, r0, r1,
      Int.cast_zero, mul_zero, ← eab, ← ecd, hrs, mul_neg, Bool.and_false, Bool.toNat_false,
      ite_self, add_zero, Finset.sum_const_zero]
    have bit : ∀ α β : ZMod 2,
        (decide (α + β = 0)).toNat + (decide (α + β = 1)).toNat = 1 ∧
        (decide (α + 1 + β = 0)).toNat + (decide (α + β = 0)).toNat = 1 ∧
        (decide (α + (β + 1) = 1)).toNat + (decide (α + β = 1)).toNat = 1 := by decide
    have g1 := f1 (x - b); have g2 := f1 (y - b); have g3 := f2 (x - d); have g4 := f2 (y - d)
    rw [show x - b + (b - a) = x - a by ring] at g1
    rw [show y - b + (b - a) = y - a by ring] at g2
    rw [show x - d + (d - c) = x - c by ring] at g3
    rw [show y - d + (d - c) = y - c by ring] at g4
    rw [g1, g2, g3, g4, sub_zero, sub_zero]
    rcases mem_five' hn (row₂ (x, y)) with e | e | e | e | e <;> rw [e]
    · simpa only [n1, n2, n3, n4, ite_true, ite_false, add_zero, zero_add] using (bit _ _).1
    · simpa only [Ne.symm n1, n5, n6, n7, ite_true, ite_false, add_zero, zero_add]
        using (bit _ _).2.1
    · simpa only [Ne.symm n2, Ne.symm n5, n8, n9, ite_true, ite_false, add_zero, zero_add]
        using (bit _ _).2.1
    · simpa only [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10, ite_true, ite_false, add_zero, zero_add]
        using (bit _ _).2.2
    · simpa only [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10, ite_true, ite_false, add_zero,
        zero_add] using (bit _ _).2.2
  convert this using 2
  ext z; simp [Fin.exists_fin_succ, eq_comm]

/-! ### Theorem 2(b), Cases 1 and 2 -/

/-- Case 1: the smaller valuation is `0`, with `a` even and `b` odd. -/
theorem line_b_one {a b c d m : ℤ} {t : ℕ} (ht : 1 ≤ t) (hm : Odd m) (hg : d - c = 2 ^ t * m)
    (ha : Even a) (hb : Odd b)
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0) :
    TilesPlane (lineSet {0, a, b, c, d}) := by
  have f := dig_flip hm hg
  have ha2 := even_cast ha
  have hb2 := odd_cast hb
  have hcd : (d : ZMod 2) = c := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have : Even (d - c) := by rw [hg, pow_add, pow_one, mul_assoc]; exact even_two_mul _
    have := even_cast this
    push_cast at this; exact sub_eq_zero.1 this
  -- the digit `t` of the level `x + y`, and the same digit one step `b - a` away
  refine tiles_two_pairs eab ecd hr hs hrs hsum
    ![fun p ↦ decide ((p.1 : ZMod 2) = dig t (p.1 + p.2) ∧
        dig t (p.1 + p.2) + dig t (p.1 + p.2 + (b - a)) = 0),
      fun p ↦ decide ((p.1 : ZMod 2) = dig t (p.1 + p.2) ∧
        dig t (p.1 + p.2) + dig t (p.1 + p.2 + (b - a)) = 1),
      fun p ↦ decide ((p.1 : ZMod 2) = dig t (p.1 + p.2) + 1 ∧
        dig t (p.1 + p.2) + dig t (p.1 + p.2 - (b - a)) = 0),
      fun p ↦ decide ((p.1 : ZMod 2) = dig t (p.1 + p.2) + 1 ∧
        dig t (p.1 + p.2) + dig t (p.1 + p.2 - (b - a)) = 1)] ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x y
    simp only [pos, neg, Matrix.cons_val, sub_zero, add_zero]
  · generalize dig t (x + y) = p
    generalize dig t (x + y + (b - a)) = q
    generalize dig t (x + y - (b - a)) = r
    generalize (x : ZMod 2) = x'
    revert p q r x'; decide
  · rw [show x - a + y = x + y - a by ring, show x + (y - a) = x + y - a by ring,
      show x - b + y = x + y - b by ring, show x + (y - b) = x + y - b by ring,
      show x + y - b + (b - a) = x + y - a by ring]
    push_cast; rw [ha2, hb2]
    generalize dig t (x + y - a) = p
    generalize dig t (x + y - b) = q
    generalize dig t (x + y - a + (b - a)) = r
    generalize (x : ZMod 2) = x'
    revert p q r x'; decide
  · rw [show x + a + y = x + y + a by ring, show x + (y + a) = x + y + a by ring,
      show x + b + y = x + y + b by ring, show x + (y + b) = x + y + b by ring,
      show x + y + b - (b - a) = x + y + a by ring]
    push_cast; rw [ha2, hb2]
    generalize dig t (x + y + a) = p
    generalize dig t (x + y + b) = q
    generalize dig t (x + y + a - (b - a)) = r
    generalize (x : ZMod 2) = x'
    revert p q r x'; decide
  · have g1 := f (x + y - d)
    have g2 := f (x + y - d + (b - a))
    rw [show x + y - d + (d - c) = x + y - c by ring] at g1
    rw [show x + y - d + (b - a) + (d - c) = x + y - c + (b - a) by ring] at g2
    rw [show x - c + y = x + y - c by ring, show x + (y - c) = x + y - c by ring,
      show x - d + y = x + y - d by ring, show x + (y - d) = x + y - d by ring, g1, g2]
    push_cast; rw [hcd]
    generalize dig t (x + y - d) = p
    generalize dig t (x + y - d + (b - a)) = q
    generalize (x : ZMod 2) = x'
    generalize (c : ZMod 2) = c'
    revert p q x' c'; decide
  · have g1 := f (x + y + c)
    have g2 := f (x + y + c - (b - a))
    rw [show x + y + c + (d - c) = x + y + d by ring] at g1
    rw [show x + y + c - (b - a) + (d - c) = x + y + d - (b - a) by ring] at g2
    rw [show x + c + y = x + y + c by ring, show x + (y + c) = x + y + c by ring,
      show x + d + y = x + y + d by ring, show x + (y + d) = x + y + d by ring, g1, g2]
    push_cast; rw [hcd]
    generalize dig t (x + y + c) = p
    generalize dig t (x + y + c - (b - a)) = q
    generalize (x : ZMod 2) = x'
    generalize (c : ZMod 2) = c'
    revert p q x' c'; decide

/-- Case 2: `a - c` has smaller valuation `j` than both pair differences. -/
theorem line_b_two {a b c d m m' n : ℤ} {j s t : ℕ} (hjs : j < s) (hjt : j < t)
    (hm : Odd m) (hm' : Odd m') (hn : Odd n)
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ t * m') (hac : a - c = 2 ^ j * n)
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0)
    (hst : s < t) :
    TilesPlane (lineSet {0, a, b, c, d}) := by
  have fs := dig_flip hm hl
  have ft := dig_flip hm' hg
  have kt := dig_keep hst hg
  have jl := dig_keep hjs hl
  have jg := dig_keep hjt hg
  have ja := dig_flip hn hac
  -- `Δ` is the sum of the digits `s` and `t` of the level `x + y`
  refine tiles_two_pairs eab ecd hr hs hrs hsum
    ![fun p ↦ decide (dig s (p.1 + p.2) + dig t (p.1 + p.2) = 1 ∧
        dig j (p.1 + a) = dig s (p.1 + p.2)),
      fun p ↦ decide (dig s (p.1 + p.2) + dig t (p.1 + p.2) = 0 ∧
        dig j p.1 = dig s (p.1 + p.2)),
      fun p ↦ decide (dig s (p.1 + p.2) + dig t (p.1 + p.2) = 0 ∧
        dig j p.1 = dig s (p.1 + p.2) + 1),
      fun p ↦ decide (dig s (p.1 + p.2) + dig t (p.1 + p.2) = 1 ∧
        dig j (p.1 + a) = dig s (p.1 + p.2) + 1)] ?_ ?_ ?_ ?_ ?_
  all_goals
    intro x y
    simp only [pos, neg, Matrix.cons_val, sub_zero, add_zero]
  · generalize dig s (x + y) = p
    generalize dig t (x + y) = q
    generalize dig j x = u
    generalize dig j (x + a) = v
    revert p q u v; decide
  · have g1 := fs (x + y - b)
    rw [show x + y - b + (b - a) = x + y - a by ring] at g1
    have g2 := jl (x - (b - a))
    rw [sub_add_cancel] at g2
    rw [show x - a + y = x + y - a by ring, show x + (y - a) = x + y - a by ring,
      show x - b + y = x + y - b by ring, show x + (y - b) = x + y - b by ring,
      sub_add_cancel, show x - b + a = x - (b - a) by ring, ← g2, g1]
    generalize dig s (x + y - b) = p
    generalize dig t (x + y - a) = q
    generalize dig t (x + y - b) = q'
    generalize dig j x = u
    revert p q q' u; decide
  · have g1 := fs (x + y + a)
    rw [show x + y + a + (b - a) = x + y + b by ring] at g1
    have g2 := jl (x + a)
    rw [show x + a + (b - a) = x + b by ring] at g2
    rw [show x + a + y = x + y + a by ring, show x + (y + a) = x + y + a by ring,
      show x + b + y = x + y + b by ring, show x + (y + b) = x + y + b by ring, g1, g2]
    generalize dig s (x + y + a) = p
    generalize dig t (x + y + a) = q
    generalize dig t (x + y + b) = q'
    generalize dig j (x + a) = u
    revert p q q' u; decide
  · have g1 := ft (x + y - d)
    have g2 := kt (x + y - d)
    rw [show x + y - d + (d - c) = x + y - c by ring] at g1 g2
    have g3 := jg (x - (d - c) + (a - c))
    rw [show x - (d - c) + (a - c) + (d - c) = x + (a - c) by ring, ja] at g3
    rw [show x - c + y = x + y - c by ring, show x + (y - c) = x + y - c by ring,
      show x - d + y = x + y - d by ring, show x + (y - d) = x + y - d by ring,
      show x - c + a = x + (a - c) by ring, show x - d + a = x - (d - c) + (a - c) by ring,
      ← g3, ja, g1, g2]
    generalize dig s (x + y - d) = p
    generalize dig t (x + y - d) = q
    generalize dig j x = u
    revert p q u; decide
  · have g1 := ft (x + y + c)
    have g2 := kt (x + y + c)
    rw [show x + y + c + (d - c) = x + y + d by ring] at g1 g2
    have g3 := jg (x + c)
    rw [show x + c + (d - c) = x + d by ring] at g3
    have g4 := ja (x + c)
    rw [show x + c + (a - c) = x + a by ring] at g4
    rw [show x + c + y = x + y + c by ring, show x + (y + c) = x + y + c by ring,
      show x + d + y = x + y + d by ring, show x + (y + d) = x + y + d by ring, g1, g2, g3, g4]
    generalize dig s (x + y + c) = p
    generalize dig t (x + y + c) = q
    generalize dig j (x + c) = u
    revert p q u; decide

end FiveCell
