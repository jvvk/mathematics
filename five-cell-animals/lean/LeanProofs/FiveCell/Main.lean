import LeanProofs.FiveCell.Signs

/-!
# Theorems 2 and 3 of the paper
-/

namespace FiveCell

/-! ### Theorem 2(b), Case 3 -/

theorem anti_mul {f : ℤ → ZMod 2} {L : ℤ} (h : ∀ i, f (i + L) = f i + 1) (i k : ℤ) :
    f (i + L * k) = f i + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, ← add_assoc, h, ih]; push_cast; ring
  | pred n ih =>
    have := h (i + L * (-n - 1))
    rw [show i + L * (-n - 1) + L = i + L * -n by ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- Case 3: the parameters are odd and `a, c, d` agree modulo `2 ^ (s + 1)`, while `b` does not. -/
theorem line_b_three {a b c d m m' k : ℤ} {s t : ℕ} (hs1 : 1 ≤ s) (hst : s < t) (ha : Odd a)
    (hm : Odd m) (hm' : Odd m')
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ t * m') (hac : c - a = 2 ^ s * (2 * k))
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0) :
    TilesPlane (lineSet {0, a, b, c, d}) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hst
  obtain ⟨E, F, EL, ER, FL, FR, one⟩ := signArrays s (r + 1) hs1 (by omega)
  have cop : ∀ {x : ℤ} (n : ℕ), Odd x → ∃ e u : ℤ, e * x = 1 + 2 ^ n * (2 * u) := by
    intro x n hx
    have h1 : IsCoprime x (2 ^ (n + 1)) := by
      refine IsCoprime.pow_right ?_
      obtain ⟨q, rfl⟩ := hx
      exact ⟨1, -q, by ring⟩
    obtain ⟨e, f, hef⟩ := h1
    exact ⟨e, -f, by linear_combination hef⟩
  -- `e` is the inverse of `a` modulo `2L`, and `w` the inverse of `(b - a) / L` modulo `2R`
  obtain ⟨e, u, he⟩ := cop s ha
  obtain ⟨w, v, hw⟩ := cop (r + 1) hm
  have oe : Odd e := by
    have : Odd (e * a) := by rw [he]; exact ⟨2 ^ s * u, by ring⟩
    exact (Int.odd_mul.1 this).1
  have ow : Odd w := by
    have : Odd (w * m) := by rw [hw]; exact ⟨2 ^ (r + 1) * v, by ring⟩
    exact (Int.odd_mul.1 this).1
  let N : ℤ → ℤ := fun z ↦ w * (z / 2 ^ s)
  have hN : ∀ z q, N (z + 2 ^ s * q) = N z + w * q := fun z q ↦ by
    simp only [N, Int.add_mul_ediv_left _ _ (show (2 : ℤ) ^ s ≠ 0 by positivity)]; ring
  let S : Fin 4 → ℤ × ℤ → Bool :=
    ![fun p ↦ decide (E (e * p.1 + 1) (N (p.1 + p.2)) = 0 ∧ E (e * p.1 + 1) (N (p.1 + p.2) + 1) = 0),
      fun p ↦ decide (E (e * p.1) (N (p.1 + p.2)) = 0 ∧ E (e * p.1) (N (p.1 + p.2) + 1) = 1),
      fun p ↦ decide (F (e * p.1 - 1) (N (p.1 + p.2)) = 0 ∧ F (e * p.1 - 1) (N (p.1 + p.2) - 1) = 0),
      fun p ↦ decide (F (e * p.1) (N (p.1 + p.2)) = 0 ∧ F (e * p.1) (N (p.1 + p.2) - 1) = 1)]
  have EL' : ∀ i n k, E (i + 2 ^ s * k) n = E i n + k := fun i n k ↦
    anti_mul (f := fun i ↦ E i n) (fun i ↦ EL i n) i k
  have FL' : ∀ i n k, F (i + 2 ^ s * k) n = F i n + k := fun i n k ↦
    anti_mul (f := fun i ↦ F i n) (fun i ↦ FL i n) i k
  -- the copies whose cell `p` covers `(x, y)`, in terms of the arrays at index `e * x`
  have hpos : ∀ p q : ℤ, e * p = 1 + 2 ^ s * q → ∀ x y, pos S p x y =
      (decide (E (e * x) (N (x + y - p)) + q = 0 ∧ E (e * x) (N (x + y - p) + 1) + q = 0)).toNat +
      (decide (E (e * x) (N (x + y - p)) = 0 ∧ E (e * x) (N (x + y - p) + 1) = 1)).toNat := by
    intro p q hp x y
    have neg2 : ∀ z : ZMod 2, -z = z := by decide
    simp only [pos, S, Matrix.cons_val]
    rw [show e * (x - p) + 1 = e * x + 2 ^ s * (-q) by linear_combination -hp,
      show x - p + y = x + y - p by ring, show x + (y - p) = x + y - p by ring,
      EL', EL', Int.cast_neg, neg2]
  have hneg : ∀ p q : ℤ, e * p = 1 + 2 ^ s * q → ∀ x y, neg S p x y =
      (decide (F (e * x) (N (x + y + p)) + q = 0 ∧ F (e * x) (N (x + y + p) - 1) + q = 0)).toNat +
      (decide (F (e * x) (N (x + y + p)) = 0 ∧ F (e * x) (N (x + y + p) - 1) = 1)).toNat := by
    intro p q hp x y
    simp only [neg, S, Matrix.cons_val]
    rw [show e * (x + p) - 1 = e * x + 2 ^ s * q by linear_combination hp,
      show x + p + y = x + y + p by ring, show x + (y + p) = x + y + p by ring,
      FL', FL']
  have qa : e * a = 1 + 2 ^ s * (2 * u) := he
  have qb : e * b = 1 + 2 ^ s * (2 * u + e * m) := by linear_combination he + e * hl
  have qc : e * c = 1 + 2 ^ s * (2 * (u + e * k)) := by linear_combination he + e * hac
  have qd : e * d = 1 + 2 ^ s * (2 * (u + e * k + e * 2 ^ r * m')) := by
    linear_combination he + e * hac + e * hg
  have ce : ∀ z : ℤ, ((2 * z : ℤ) : ZMod 2) = 0 := fun z ↦ even_cast (even_two_mul z)
  have cb : ((2 * u + e * m : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_add, ce, odd_cast (oe.mul hm), zero_add]
  -- one step `b - a` in the level is one step in time, up to a period
  have stepE : ∀ i z j, E i (N (z + (b - a)) + j) = E i (N z + 1 + j) := fun i z j ↦ by
    rw [hl, hN, hw, show N z + (1 + 2 ^ (r + 1) * (2 * v)) + j = N z + 1 + j + 2 ^ (r + 1) * (2 * v)
      by ring, anti_mul (ER i), ce, add_zero]
  have stepF : ∀ i z j, F i (N (z + (b - a)) + j) = F i (N z + 1 + j) := fun i z j ↦ by
    rw [hl, hN, hw, show N z + (1 + 2 ^ (r + 1) * (2 * v)) + j = N z + 1 + j + 2 ^ (r + 1) * (2 * v)
      by ring, anti_mul (FR i), ce, add_zero]
  have flipE : ∀ i z j, E i (N (z + (d - c)) + j) = E i (N z + j) + 1 := fun i z j ↦ by
    rw [hg, show (2 : ℤ) ^ (s + r + 1) * m' = 2 ^ s * (2 ^ (r + 1) * m') by ring, hN,
      show N z + w * (2 ^ (r + 1) * m') + j = N z + j + 2 ^ (r + 1) * (w * m') by ring,
      anti_mul (ER i), odd_cast (ow.mul hm')]
  have flipF : ∀ i z j, F i (N (z + (d - c)) + j) = F i (N z + j) + 1 := fun i z j ↦ by
    rw [hg, show (2 : ℤ) ^ (s + r + 1) * m' = 2 ^ s * (2 ^ (r + 1) * m') by ring, hN,
      show N z + w * (2 ^ (r + 1) * m') + j = N z + j + 2 ^ (r + 1) * (w * m') by ring,
      anti_mul (FR i), odd_cast (ow.mul hm')]
  refine tiles_two_pairs eab ecd hr hs hrs hsum S ?_ ?_ ?_ ?_ ?_
  · intro x y
    have := one (e * x) (N (x + y))
    simpa only [OneCentre, pos, neg, S, Matrix.cons_val, sub_zero, add_zero] using this
  · intro x y
    have g0 := stepE (e * x) (x + y - b) 0
    have g1 := stepE (e * x) (x + y - b) 1
    rw [show x + y - b + (b - a) = x + y - a by ring] at g0 g1
    rw [add_zero, add_zero] at g0
    rw [hpos a _ qa, hpos b _ qb, ce, cb, g0, g1]
    generalize E (e * x) (N (x + y - b)) = p
    generalize E (e * x) (N (x + y - b) + 1) = p'
    generalize E (e * x) (N (x + y - b) + 1 + 1) = p''
    revert p p' p''; decide
  · intro x y
    have g0 := stepF (e * x) (x + y + a) 0
    have g1 := stepF (e * x) (x + y + a) (-1)
    rw [show x + y + a + (b - a) = x + y + b by ring] at g0 g1
    rw [add_zero, add_zero] at g0
    rw [← sub_eq_add_neg, add_neg_cancel_right] at g1
    rw [hneg a _ qa, hneg b _ qb, ce, cb, g0, g1]
    generalize F (e * x) (N (x + y + a)) = p
    generalize F (e * x) (N (x + y + a) - 1) = p'
    generalize F (e * x) (N (x + y + a) + 1) = p''
    revert p p' p''; decide
  · intro x y
    have g0 := flipE (e * x) (x + y - d) 0
    have g1 := flipE (e * x) (x + y - d) 1
    rw [show x + y - d + (d - c) = x + y - c by ring] at g0 g1
    rw [add_zero, add_zero] at g0
    rw [hpos c _ qc, hpos d _ qd, ce, ce, g0, g1]
    generalize E (e * x) (N (x + y - d)) = p
    generalize E (e * x) (N (x + y - d) + 1) = p'
    revert p p'; decide
  · intro x y
    have g0 := flipF (e * x) (x + y + c) 0
    have g1 := flipF (e * x) (x + y + c) (-1)
    rw [show x + y + c + (d - c) = x + y + d by ring] at g0 g1
    rw [add_zero, add_zero] at g0
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at g1
    rw [hneg c _ qc, hneg d _ qd, ce, ce, g0, g1]
    generalize F (e * x) (N (x + y + c)) = p
    generalize F (e * x) (N (x + y + c) - 1) = p'
    revert p p'; decide

end FiveCell
