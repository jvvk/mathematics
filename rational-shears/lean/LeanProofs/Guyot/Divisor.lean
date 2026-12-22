/-
Section 3 of the paper: the three- and four-run criteria, the divisor test (Lemma 3),
Proposition 4 (a divisor of `q` whose square is `1` modulo `p ^ 2`) and Corollary 5 (many prime factors).

The criteria are the continuant criterion of Section 2 for `m = 3, 4`, proved here directly as matrix
identities: for the word `A^x B^y A^z` the off-diagonal entries differ by `t (t^2 x y z + x + z - y)`,
and for `A^x B^y A^z B^w` the diagonal entries differ by `t^2 (t^2 x y z w + w x + w z + x y - y z)`.
-/
import LeanProofs.Guyot.Basic

namespace Guyot

open Matrix

/-! ### Three and four runs -/

lemma three_runs_offdiag (t : ℚ) (x y z : ℕ) :
    eval t (runs true [x, y, z]) 0 1 - eval t (runs true [x, y, z]) 1 0 =
      t * (t ^ 2 * x * y * z + x + z - y) := by
  rw [eval_runs]
  simp [shProd, shA, shB, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma four_runs_diag (t : ℚ) (x y z w : ℕ) :
    eval t (runs true [x, y, z, w]) 0 0 - eval t (runs true [x, y, z, w]) 1 1 =
      t ^ 2 * (t ^ 2 * x * y * z * w + w * x + w * z + x * y - y * z) := by
  rw [eval_runs]
  simp [shProd, shA, shB, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma runs_head? {b : Bool} {x : ℕ} {xs : List ℕ} (hx : 0 < x) :
    (runs b (x :: xs)).head? = some b := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_lt hx
  simp [runs, List.replicate_succ]

lemma getLast?_rep {l : List Bool} {h : ℕ} (b : Bool) (hh : 0 < h) :
    (l ++ List.replicate h b).getLast? = some b := by
  rw [List.getLast?_append, List.getLast?_replicate, if_neg (Nat.pos_iff_ne_zero.mp hh)]
  rfl

/-- Three-run criterion: `λ^2 x y z + x + z = y` gives a transpose-type relation. -/
theorem notCode_three {t : ℚ} {x y z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (h : t ^ 2 * x * y * z + x + z = y) : NotCode t := by
  refine notCode_of_offdiag (w := runs true [x, y, z]) (runs_ne_nil hx) ?_ ?_
  · rw [runs_head? hx]
    simp only [runs, Bool.not_true, Bool.not_false, List.append_nil, ← List.append_assoc]
    rw [getLast?_rep true hz]
  · have := three_runs_offdiag t x y z
    rw [h, sub_self, mul_zero] at this
    linarith

/-- Four-run criterion, equation (4) of the paper (Brenner-Charnow (5.1)):
`y z = x y + z w + w x + λ^2 x y z w` gives `A^x B^y A^z B^w = B^w A^z B^y A^x`. -/
theorem notCode_four {t : ℚ} {x y z w : ℕ} (hx : 0 < x) (hw : 0 < w)
    (h : (y : ℚ) * z = x * y + z * w + w * x + t ^ 2 * x * y * z * w) : NotCode t := by
  refine notCode_of_diag (w := runs true [x, y, z, w]) (runs_ne_nil hx) ?_ ?_
  · rw [runs_head? hx]
    simp only [runs, Bool.not_true, Bool.not_false, List.append_nil, ← List.append_assoc]
    rw [getLast?_rep false hw]
    simp
  · have := four_runs_diag t x y z w
    have h0 : t ^ 2 * x * y * z * w + w * x + w * z + x * y - y * z = 0 := by linarith
    rw [h0, mul_zero] at this
    linarith

/-! ### Lemma 3: the divisor test -/

/-- Divisor test (paper, Lemma 3). If `s Q - 1` has a divisor `d > 1` with `d ≡ 1 (mod s P)`, the
four-run relation with runs `x = (d - 1) / (s P)`, `z = s Q`, `w = x (h + z)`, `h = (s Q - 1) / d`
holds at `p / q`. Lean needs `q > 1`, which the paper leaves implicit: at `q = s = 1` every `d` divides
`s Q - 1 = 0` and `h = 0`. -/
theorem divisor_test {p q s d : ℕ} (hq : 1 < q) (hs : 1 ≤ s) (hd : 1 < d)
    (hdvd : d ∣ s * q ^ 2 - 1) (hmod : d ≡ 1 [MOD s * p ^ 2]) : NotCode ((p : ℚ) / q) := by
  set P := p ^ 2
  set Q := q ^ 2
  have hQ1 : 1 < s * Q := by
    have : 4 ≤ Q := by simp only [Q]; nlinarith
    nlinarith
  obtain ⟨x, hx⟩ : s * P ∣ d - 1 := (Nat.modEq_iff_dvd' hd.le).mp hmod.symm
  obtain ⟨h, hh⟩ := hdvd
  have e1 : s * P * x + 1 = d := by omega
  have e2 : d * h + 1 = s * Q := by omega
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · omega
    · exact h0
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · omega
    · exact h0
  set z := s * Q
  set w := x * (h + z)
  have hw0 : 0 < w := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have ht : ((p : ℚ) / q) ^ 2 * (Q : ℕ) = P := by
    simp only [Q, P]; push_cast; field_simp
  apply notCode_four (x := x) (y := z) (z := w) (w := h) hx0 hh0
  have e1' : (s : ℚ) * P * x + 1 = d := by exact_mod_cast e1
  have e2' : (d : ℚ) * h + 1 = s * Q := by exact_mod_cast e2
  have hQ0 : ((Q : ℕ) : ℚ) ≠ 0 := by simp only [Q]; positivity
  apply mul_left_cancel₀ hQ0
  simp only [w, z]; push_cast
  linear_combination (-(x : ℚ) * (s * Q) * (x * (h + s * Q)) * h) * ht +
    (x : ℚ) * (h + s * Q) * Q * (-e2' - h * e1')

/-! ### Proposition 4 and Corollary 5 -/

/-- Proposition 4 at `λ = p / d`: if `d > 1` and `d ^ 2 ≡ 1 (mod p ^ 2)`, the transpose-type relation
with runs `((d^2 - 1) / P, d^2 (d^2 - 1 + P) / P, 1)` holds. -/
theorem prop_sq_base {p d : ℕ} (hd : 1 < d) (hmod : d ^ 2 ≡ 1 [MOD p ^ 2]) :
    NotCode ((p : ℚ) / d) := by
  obtain ⟨x, hx⟩ : p ^ 2 ∣ d ^ 2 - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
    hmod.symm
  have hd2 : 1 < d ^ 2 := Nat.one_lt_pow two_ne_zero hd
  have e : p ^ 2 * x + 1 = d ^ 2 := by omega
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · omega
    · exact h0
  apply notCode_three (x := x) (y := d ^ 2 * (x + 1)) (z := 1) hx0 one_pos
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have e' : (p : ℚ) ^ 2 * x + 1 = d ^ 2 := by exact_mod_cast e
  push_cast
  field_simp
  linear_combination (x + 1 : ℚ) * e'

/-- Proposition 4: if `q` has a divisor `d > 1` with `d ^ 2 ≡ 1 (mod p ^ 2)`, then `S_{p/q}` is not
free (`prop_sq_base` and scaling, Lemma 1). -/
theorem prop_sq {p q d : ℕ} (hq : 0 < q) (hd : 1 < d) (hdq : d ∣ q)
    (hmod : d ^ 2 ≡ 1 [MOD p ^ 2]) : NotCode ((p : ℚ) / q) := by
  obtain ⟨k, rfl⟩ := hdq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have := notCode_scale hk (prop_sq_base hd hmod)
  convert this using 1
  push_cast
  rw [div_div]

/-- Products of primes: a nonempty list of primes has product at least `2`. -/
lemma one_lt_prod_of_primes {l : List ℕ} (hl : l ≠ []) (hp : ∀ a ∈ l, a.Prime) : 1 < l.prod := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.prod_cons]
  have ha := (hp a (by simp)).two_le
  have hpos : 0 < l.prod := List.prod_pos fun b hb ↦ (hp b (by simp [hb])).pos
  nlinarith

/-- Corollary 5: with `g` the number of squares in `(ZMod (p ^ 2))ˣ`, if `q` has at least `g` prime
factors counted with multiplicity, then `S_{p/q}` is not free. Pigeonhole on the squares of the prefix
products of the prime factors, then Proposition 4. -/
theorem cor_many {p q : ℕ} [NeZero p] (hq : 0 < q) (hcop : p.Coprime q)
    (hg : (Finset.univ.image fun u : (ZMod (p ^ 2))ˣ ↦ u ^ 2).card ≤ q.primeFactorsList.length) :
    NotCode ((p : ℚ) / q) := by
  set L := q.primeFactorsList
  have hLq : L.prod = q := Nat.prod_primeFactorsList hq.ne'
  set pre : ℕ → ℕ := fun i ↦ (L.take i).prod
  have pre_dvd : ∀ i, pre i ∣ q := fun i ↦ by
    rw [← hLq, ← List.prod_take_mul_prod_drop L i]
    exact dvd_mul_right _ _
  have cop : ∀ i, (pre i).Coprime (p ^ 2) := fun i ↦
    ((hcop.symm.coprime_dvd_left (pre_dvd i)).pow_right 2)
  let f : ℕ → (ZMod (p ^ 2))ˣ := fun i ↦ ZMod.unitOfCoprime (pre i) (cop i) ^ 2
  obtain ⟨i, hi, j, hj, hij, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (L.length + 1)) (t := Finset.univ.image fun u : (ZMod (p ^ 2))ˣ ↦ u ^ 2)
    (f := f) (by simp; omega) (fun a _ ↦ by simp [f])
  -- for `i < j`, the quotient of the prefixes is the divisor of Proposition 4
  have key : ∀ i j, i < j → j ≤ L.length → f i = f j → NotCode ((p : ℚ) / q) := by
    intro i j hij hjL hf
    set d := ((L.take j).drop i).prod
    have hsplit : pre j = pre i * d := by
      simp only [pre, d]
      rw [← List.prod_take_mul_prod_drop (L.take j) i, List.take_take, min_eq_left hij.le]
    have hdq : d ∣ q := (Dvd.intro_left _ hsplit.symm).trans (pre_dvd j)
    have hne : (L.take j).drop i ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hd : 1 < d := one_lt_prod_of_primes hne fun a ha ↦
      Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take (List.mem_of_mem_drop ha))
    have hsq : pre i ^ 2 ≡ pre j ^ 2 [MOD p ^ 2] := by
      have := congrArg (fun u : (ZMod (p ^ 2))ˣ ↦ (u : ZMod (p ^ 2))) hf
      simp only [f, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at this
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact this)
    rw [hsplit, mul_pow] at hsq
    have hmod : d ^ 2 ≡ 1 [MOD p ^ 2] := by
      refine Nat.ModEq.cancel_left_of_coprime (c := pre i ^ 2) ?_ ?_
      · exact Nat.Coprime.symm ((cop i).pow_left 2) |>.gcd_eq_one
      · rw [mul_one]; exact hsq.symm
    exact prop_sq hq hd hdq hmod
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) hf
  · exact key j i h (by omega) hf.symm

end Guyot
