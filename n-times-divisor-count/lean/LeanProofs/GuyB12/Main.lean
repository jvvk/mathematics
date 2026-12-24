import Mathlib

/-!
# Guy B12 (k = 0): infinitely many primitive solutions of `m d(m) = n d(n)`

Guy, *Unsolved Problems in Number Theory* (3rd ed., 2004), B12, asks whether `m d(m) = n d(n)` has infinitely
many primitive solutions, `d` the number of divisors. Two readings of "primitive" are in use:

* `PrimP1` (Guy): `(m/g, n/g)` is not a solution for any common divisor `g > 1`;
* `PrimP2` (Schott, OEIS A338385): no `g > 1` with `(m/g, n/g)` a solution **and**
  `m d(m) = g d(g) (m/g) d(m/g)`.

`PrimP1` implies `PrimP2` (`PrimP1.toP2`).

Proof (Codex route, 2026-12-24; re-derived by Claude):
1. `classify`: for primes `p < q` and `x ≥ 1`, `p (x+1) y = q x (y+1)` iff `x (q - p) + 1 = p` and `y = q x`.
2. `dvd_of_sol`: every solution `(m', n')` with `q m' = p n'` has `p^x q^(qx-1) ∣ m'`.
3. `explicit_primitive`: hence `(p^x q^(qx-1), p^(x-1) q^(qx))` is a `PrimP1` solution whenever
   `x (q - p) + 1 = p`.
4. `coeffSet`: for every `k` a set `A` of `k` positive integers with `b - a ∣ a` for `a < b` in `A`.
5. `infinite_primP1`: from the hypothesis `MaynardTwo` (Maynard, *Dense clusters of primes in subsets*,
   Compositio Math. 152 (2016) 1517-1554, Theorem 3.4 with `m = 2`, `y = x`), the forms `a t + 1`, `a ∈ A`,
   take two prime values `p < q` for arbitrarily large `t`, and `q - p ∣ p - 1`; step 3 finishes.

Maynard's theorem is cited, not formalised: it enters only as the hypothesis `MaynardTwo`.

Prior work (found by the Codex referee, 2026-12-24): the sets of step 4 are Heath-Brown's (Mathematika 31
(1984)), built by the lcm induction of the standard solution of USAMO 1998 Problem B2 (J. Scholes, 2002), and
steps 4-5 together are the proof of Lemma 2 of Banks, Pollack and Pomerance, *Symmetric primes
revisited*, Integers 19 (2019) A54: infinitely many prime pairs with `gcd(p-1, q-1) = q - p`. For primes `p < q`
that condition is `q - p ∣ p - 1`. The paper cites their lemma; here its consequence that symmetric pairs
with arbitrarily large least element exist is the hypothesis `SymmetricPairsUnbounded`, and `infinite_primP1_of_symmetric` derives the theorem from it.
Also proved: `sol_shape` and `mul_sol` (the solutions of ratio `p : q` are exactly `u` times the explicit pair,
`u` coprime to `pq`), `ratio_exists_iff` (the existence equivalence of Proposition 4) and `unique_primitive` (uniqueness under Schott's reading).
-/

namespace GuyB12

open ArithmeticFunction

/-- The number of divisors. -/
abbrev d (n : ℕ) : ℕ := n.divisors.card

/-- `(m, n)` solves `m d(m) = n d(n)`. -/
def IsSol (m n : ℕ) : Prop := m * d m = n * d n

/-- Guy's primitivity. -/
def PrimP1 (m n : ℕ) : Prop :=
  IsSol m n ∧ 0 < m ∧ m < n ∧ ∀ g, 1 < g → g ∣ m → g ∣ n → ¬ IsSol (m / g) (n / g)

/-- Schott's primitivity (OEIS A338385). -/
def PrimP2 (m n : ℕ) : Prop :=
  IsSol m n ∧ 0 < m ∧ m < n ∧ ∀ g, 1 < g → g ∣ m → g ∣ n →
    ¬ (IsSol (m / g) (n / g) ∧ m * d m = g * d g * ((m / g) * d (m / g)))

theorem PrimP1.toP2 {m n : ℕ} (h : PrimP1 m n) : PrimP2 m n :=
  ⟨h.1, h.2.1, h.2.2.1, fun g hg hm hn hs ↦ h.2.2.2 g hg hm hn hs.1⟩

lemma d_eq_sigma (n : ℕ) : d n = ArithmeticFunction.sigma 0 n := (sigma_zero_apply n).symm

/-- `d(p^a q^b u) = (a+1)(b+1) d(u)` for distinct primes `p, q` not dividing `u`. -/
lemma d_formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {u : ℕ}
    (hpu : ¬ p ∣ u) (hqu : ¬ q ∣ u) (a b : ℕ) :
    d (p ^ a * q ^ b * u) = (a + 1) * (b + 1) * d u := by
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have cpu : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpu
  have cqu : Nat.Coprime q u := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqu
  have c1 : Nat.Coprime (p ^ a) (q ^ b * u) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (cpq.pow_right b) cpu)
  have c2 : Nat.Coprime (q ^ b) u := Nat.Coprime.pow_left b cqu
  rw [d_eq_sigma, d_eq_sigma, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, sigma_zero_apply_prime_pow hp,
    sigma_zero_apply_prime_pow hq]
  ring

/-- Step 1 (classification of prime ratios). -/
theorem classify {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hx : 0 < x)
    (h : p * (x + 1) * y = q * x * (y + 1)) : x * (q - p) + 1 = p ∧ y = q * x := by
  obtain ⟨e, rfl⟩ : ∃ e, q = p + e := ⟨q - p, by omega⟩
  have he : 0 < e := by omega
  simp only [Nat.add_sub_cancel_left]
  -- p y = e x y + (p + e) x
  have h1 : p * y = e * x * y + (p + e) * x := by nlinarith
  have hlt : e * x < p := by
    by_contra hc
    push Not at hc
    have : p * y ≤ e * x * y := Nat.mul_le_mul_right y hc
    have : 0 < (p + e) * x := by positivity
    omega
  set r := p - e * x with hr
  have hrp : r + e * x = p := by omega
  have hry : r * y = (p + e) * x := by
    have : (r + e * x) * y = e * x * y + (p + e) * x := by rw [hrp]; exact h1
    nlinarith
  have hxp : x < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left x he) hlt
  have cpx : Nat.Coprime p x :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd ↦ absurd (Nat.le_of_dvd hx hd) (by omega))
  have crx : Nat.Coprime r x := by
    have : Nat.Coprime (r + e * x) x := by rw [hrp]; exact cpx
    exact (Nat.coprime_add_mul_right_left r x e).mp this
  have hrq : r ∣ p + e := crx.dvd_of_dvd_mul_right ⟨y, hry.symm⟩
  have hr1 : r = 1 := by
    rcases (Nat.dvd_prime hq).mp hrq with h' | h'
    · exact h'
    · omega
  refine ⟨by rw [mul_comm]; omega, ?_⟩
  rw [hr1, one_mul] at hry
  rw [hry]

/-- Converse of step 1. -/
theorem classify_converse {p q x : ℕ} (hpq : p < q) (hx : x * (q - p) + 1 = p) :
    p * (x + 1) * (q * x) = q * x * (q * x + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, q = p + e := ⟨q - p, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hx
  rw [← hx]; ring

/-- Step 2: every solution of ratio `p : q` is a multiple of `p^x q^(qx-1)`. -/
theorem dvd_of_sol {p q x m' n' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x * (q - p) + 1 = p) (hm : 0 < m') (hrat : q * m' = p * n') (hs : IsSol m' n') :
    p ^ x * q ^ (q * x - 1) ∣ m' := by
  have hne : p ≠ q := hpq.ne
  obtain ⟨a, v, hpv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hv0 : v ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨b, u, hqu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 q hq.one_lt.ne'
  have hpu : ¬ p ∣ u := fun h ↦ hpv (h.mul_left _)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hv0)
  -- p divides m' because p ∣ q m' and p ∤ q
  have hpm : p ∣ p ^ a * (q ^ b * u) := by
    have : p ∣ q * (p ^ a * (q ^ b * u)) := ⟨n', hrat⟩
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).dvd_of_dvd_mul_left this
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [pow_zero, one_mul] at hpm
      exact absurd ((Nat.Prime.dvd_mul hp).mp hpm) (by
        rintro (h | h)
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
        · exact hpu h)
    · exact ha
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  -- n' = p^c q^(b+1) u
  have hn' : n' = p ^ c * q ^ (b + 1) * u := by
    have hp0 : 0 < p := hp.pos
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [← hrat]; ring
  subst hn'
  have hd1 : d (p ^ (c + 1) * (q ^ b * u)) = (c + 1 + 1) * (b + 1) * d u := by
    rw [← mul_assoc]; exact d_formula hp hq hne hpu hqu _ _
  have hd2 : d (p ^ c * q ^ (b + 1) * u) = (c + 1) * (b + 1 + 1) * d u :=
    d_formula hp hq hne hpu hqu _ _
  have hdu : 0 < d u := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu0.ne'⟩
  unfold IsSol at hs
  rw [hd1, hd2] at hs
  have hK : 0 < p ^ c * q ^ b * u * d u := by
    have := hp.pos; have := hq.pos; positivity
  have heq : p * (c + 1 + 1) * (b + 1) = q * (c + 1) * (b + 1 + 1) := by
    apply Nat.eq_of_mul_eq_mul_left hK
    calc p ^ c * q ^ b * u * d u * (p * (c + 1 + 1) * (b + 1))
        = p ^ (c + 1) * (q ^ b * u) * ((c + 1 + 1) * (b + 1) * d u) := by ring
      _ = p ^ c * q ^ (b + 1) * u * ((c + 1) * (b + 1 + 1) * d u) := hs
      _ = p ^ c * q ^ b * u * d u * (q * (c + 1) * (b + 1 + 1)) := by ring
  obtain ⟨h1, h2⟩ := classify hp hq hpq (by omega : 0 < c + 1) heq
  have hqp : 0 < q - p := by omega
  have hcx : c + 1 = x := by
    have : (c + 1) * (q - p) = x * (q - p) := by omega
    exact Nat.eq_of_mul_eq_mul_right hqp this
  subst hcx
  have hb : b = q * (c + 1) - 1 := by omega
  subst hb
  exact Dvd.intro u (by ring)
lemma x_pos {p q x : ℕ} (hp : p.Prime) (hx : x * (q - p) + 1 = p) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · have := hp.two_le; omega
  · exact h

/-- The explicit pair of ratio `p : q` is a solution. -/
theorem explicit_sol {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x * (q - p) + 1 = p) : IsSol (p ^ x * q ^ (q * x - 1)) (p ^ (x - 1) * q ^ (q * x)) := by
  have hx0 := x_pos hp hx
  obtain ⟨c, rfl⟩ : ∃ c, x = c + 1 := ⟨x - 1, by omega⟩
  have hqx : 0 < q * (c + 1) := Nat.mul_pos hq.pos hx0
  obtain ⟨w, hw⟩ : ∃ w, q * (c + 1) = w + 1 := ⟨q * (c + 1) - 1, by omega⟩
  have key := classify_converse hpq hx
  rw [hw] at key ⊢
  simp only [Nat.add_sub_cancel]
  have hne : p ≠ q := hpq.ne
  have hpq1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hqq1 : ¬ q ∣ 1 := hq.not_dvd_one
  have e1 := d_formula hp hq hne hpq1 hqq1 (c + 1) w
  have e2 := d_formula hp hq hne hpq1 hqq1 c (w + 1)
  have d1 : d 1 = 1 := by simp [d]
  simp only [mul_one] at e1 e2
  rw [d1, mul_one] at e1 e2
  unfold IsSol
  rw [e1, e2]
  calc p ^ (c + 1) * q ^ w * ((c + 1 + 1) * (w + 1))
      = p ^ c * q ^ w * (p * (c + 1 + 1) * (w + 1)) := by ring
    _ = p ^ c * q ^ w * (q * (c + 1) * (w + 1 + 1)) := by rw [key, ← hw]
    _ = p ^ c * q ^ (w + 1) * ((c + 1) * (w + 1 + 1)) := by ring

/-- Step 3: the explicit pair is primitive in Guy's sense (hence in Schott's). -/
theorem explicit_primitive {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x * (q - p) + 1 = p) : PrimP1 (p ^ x * q ^ (q * x - 1)) (p ^ (x - 1) * q ^ (q * x)) := by
  set m := p ^ x * q ^ (q * x - 1) with hmdef
  set n := p ^ (x - 1) * q ^ (q * x) with hndef
  have hx0 := x_pos hp hx
  have hqx : 0 < q * x := Nat.mul_pos hq.pos hx0
  have hm0 : 0 < m := by have := hp.pos; have := hq.pos; positivity
  have hrat : q * m = p * n := by
    obtain ⟨c, rfl⟩ : ∃ c, x = c + 1 := ⟨x - 1, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, q * (c + 1) = w + 1 := ⟨q * (c + 1) - 1, by omega⟩
    rw [hmdef, hndef, hw]; simp only [Nat.add_sub_cancel]; ring
  have hmn : m < n := by
    by_contra h
    push Not at h
    have hn0 : 0 < n := by have := hp.pos; have := hq.pos; positivity
    have : p * n < q * m := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpq hn0)
      (Nat.mul_le_mul_left q h)
    omega
  refine ⟨explicit_sol hp hq hpq hx, hm0, hmn, fun g hg hgm hgn hs ↦ ?_⟩
  have hrat' : q * (m / g) = p * (n / g) := by
    rw [← Nat.mul_div_assoc q hgm, ← Nat.mul_div_assoc p hgn, hrat]
  have hpos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm0 hgm) (by omega)
  have hdvd := dvd_of_sol hp hq hpq hx hpos hrat' hs
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt : m / g < m := Nat.div_lt_self hm0 hg
  omega

/-- Step 4: `coeffSet 0 = ∅`, `coeffSet (k+1) = {M} ∪ {a + M : a ∈ coeffSet k}` with `M` the lcm. -/
def coeffSet : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => insert ((coeffSet k).lcm id) ((coeffSet k).map (addRightEmbedding ((coeffSet k).lcm id)))

theorem coeffSet_prop (k : ℕ) :
    (∀ a ∈ coeffSet k, 0 < a) ∧ (∀ a ∈ coeffSet k, ∀ b ∈ coeffSet k, a < b → b - a ∣ a) ∧
      (coeffSet k).card = k := by
  induction k with
  | zero => simp [coeffSet]
  | succ k ih =>
    obtain ⟨hpos, hdiv, hcard⟩ := ih
    set A := coeffSet k with hA
    set M := A.lcm id with hM
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · obtain ⟨x, hx, hx0⟩ := Finset.lcm_eq_zero_iff.mp h
        exact absurd (hpos x hx) (by simp_all)
      · exact h
    have hdM : ∀ a ∈ A, a ∣ M := fun a ha ↦ Finset.dvd_lcm (f := id) ha
    have hmem : ∀ y, y ∈ coeffSet (k + 1) ↔ y = M ∨ ∃ a ∈ A, a + M = y := by
      intro y; simp [coeffSet, ← hA, ← hM]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases (hmem y).mp hy with rfl | ⟨a, ha, rfl⟩
      · exact hM0
      · omega
    · intro x hx y hy hxy
      rcases (hmem x).mp hx with hx' | ⟨a, ha, hx'⟩ <;>
        rcases (hmem y).mp hy with hy' | ⟨b, hb, hy'⟩
      · omega
      · rw [hx', ← hy', show b + M - M = b by omega]; exact hdM b hb
      · omega
      · have hab : a < b := by omega
        rw [← hx', ← hy', show b + M - (a + M) = b - a by omega]
        exact Nat.dvd_add (hdiv a ha b hb hab) ((hdiv a ha b hb hab).trans (hdM a ha))
    · have hnot : M ∉ A.map (addRightEmbedding M) := by
        simp only [Finset.mem_map, addRightEmbedding_apply, not_exists, not_and]
        intro a ha h; have := hpos a ha; omega
      simp only [coeffSet, ← hA, ← hM]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]

/-- A finite set of linear forms `t ↦ a t + b` (pairs `(a, b)`) is admissible if no prime divides the
product of its values at every `t`. -/
def Admissible (L : Finset (ℕ × ℕ)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ¬ ℓ ∣ ∏ ab ∈ L, (ab.1 * t + ab.2)

/-- **Cited, not proved.** Maynard, *Dense clusters of primes in subsets*, Compositio Math. 152 (2016)
1517-1554, Theorem 3.4 with `m = 2` and `y = x`: there is `k` such that for every admissible set of `k`
distinct linear forms `a_i t + b_i` with `a_i ≥ 1`, `b_i ≥ 0`, infinitely many `t` make at least two
forms prime. -/
def MaynardTwo : Prop :=
  ∃ k : ℕ, ∀ L : Finset (ℕ × ℕ), L.card = k → (∀ ab ∈ L, 1 ≤ ab.1) → Admissible L →
    {t : ℕ | 2 ≤ (L.filter fun ab ↦ (ab.1 * t + ab.2).Prime).card}.Infinite

/-- Step 5: assuming Maynard's theorem, there are infinitely many primitive solutions
(Guy's sense). -/
theorem infinite_primP1 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP1 mn.1 mn.2}.Infinite := by
  obtain ⟨k, hk⟩ := hM
  obtain ⟨hpos, hdiv, hcard⟩ := coeffSet_prop k
  set A := coeffSet k
  set L : Finset (ℕ × ℕ) := A.image fun a ↦ (a, 1) with hL
  have hinj : Function.Injective fun a : ℕ ↦ (a, 1) := fun a b h ↦ by simpa using h
  have hLcard : L.card = k := by rw [Finset.card_image_of_injective _ hinj, hcard]
  have hL1 : ∀ ab ∈ L, 1 ≤ ab.1 := by
    intro ab hab; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hab; exact hpos a ha
  have hadm : Admissible L := by
    intro ℓ hℓ
    refine ⟨0, ?_⟩
    rw [Finset.prod_eq_one (fun ab hab ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hab; simp)]
    exact hℓ.not_dvd_one
  have hT := hk L hLcard hL1 hadm
  apply Set.Infinite.of_image Prod.fst
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hNt⟩ := hT.exists_gt N
  simp only [Set.mem_ofPred_eq] at ht
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun ab ↦ (ab.1 * t + ab.2).Prime).card)
  simp only [Finset.mem_filter, hL, Finset.mem_image] at hu hv
  obtain ⟨⟨a, ha, rfl⟩, hpa⟩ := hu
  obtain ⟨⟨b, hb, rfl⟩, hpb⟩ := hv
  have hab : a ≠ b := fun h ↦ huv (by rw [h])
  -- order the two coefficients
  obtain ⟨a, b, ha, hb, hlt, hpa, hpb⟩ : ∃ a b, a ∈ A ∧ b ∈ A ∧ a < b ∧
      (a * t + 1).Prime ∧ (b * t + 1).Prime := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ha, hb, h, hpa, hpb⟩
    · exact ⟨b, a, hb, ha, h, hpb, hpa⟩
  have ht1 : 0 < t := by omega
  set p := a * t + 1
  set q := b * t + 1
  have hpq : p < q := by
    have : a * t < b * t := Nat.mul_lt_mul_of_pos_right hlt ht1
    omega
  obtain ⟨x, hxa⟩ := hdiv a ha b hb hlt
  have hx : x * (q - p) + 1 = p := by
    have : q - p = (b - a) * t := by
      simp only [p, q]; rw [Nat.sub_mul]; omega
    rw [this, ← mul_assoc, mul_comm x, ← hxa]
  refine ⟨(p ^ x * q ^ (q * x - 1)), ⟨(p ^ x * q ^ (q * x - 1), p ^ (x - 1) * q ^ (q * x)),
    explicit_primitive hpa hpb hpq hx, rfl⟩, ?_⟩
  have hx0 := x_pos hpa hx
  have h1 : p ≤ p ^ x := Nat.le_self_pow hx0.ne' p
  have h2 : p ^ x ≤ p ^ x * q ^ (q * x - 1) :=
    Nat.le_mul_of_pos_right _ (by have := hpb.pos; positivity)
  have h3 : t < p := by
    have : t ≤ a * t := Nat.le_mul_of_pos_left t (hpos a ha)
    omega
  omega

/-- The same under Schott's reading. -/
theorem infinite_primP2 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP2 mn.1 mn.2}.Infinite :=
  (infinite_primP1 hM).mono fun _ h ↦ PrimP1.toP2 h

/-- `d` is multiplicative. -/
lemma d_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : d (a * b) = d a * d b := by
  rw [d_eq_sigma, d_eq_sigma, d_eq_sigma, isMultiplicative_sigma.map_mul_of_coprime h]

/-- Every solution of ratio `p : q` has the shape `p^x q^(qx-1) u` with `u` coprime to `p q` and
`x (q - p) + 1 = p`. -/
theorem sol_shape {p q m' n' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hm : 0 < m') (hrat : q * m' = p * n') (hs : IsSol m' n') :
    ∃ x u, x * (q - p) + 1 = p ∧ ¬ p ∣ u ∧ ¬ q ∣ u ∧
      m' = p ^ x * q ^ (q * x - 1) * u ∧ n' = p ^ (x - 1) * q ^ (q * x) * u := by
  have hne : p ≠ q := hpq.ne
  obtain ⟨a, v, hpv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hv0 : v ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨b, u, hqu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 q hq.one_lt.ne'
  have hpu : ¬ p ∣ u := fun h ↦ hpv (h.mul_left _)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hv0)
  have hpm : p ∣ p ^ a * (q ^ b * u) := by
    have : p ∣ q * (p ^ a * (q ^ b * u)) := ⟨n', hrat⟩
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).dvd_of_dvd_mul_left this
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [pow_zero, one_mul] at hpm
      exact absurd ((Nat.Prime.dvd_mul hp).mp hpm) (by
        rintro (h | h)
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
        · exact hpu h)
    · exact ha
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have hn' : n' = p ^ c * q ^ (b + 1) * u := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hrat]; ring
  subst hn'
  have hd1 : d (p ^ (c + 1) * (q ^ b * u)) = (c + 1 + 1) * (b + 1) * d u := by
    rw [← mul_assoc]; exact d_formula hp hq hne hpu hqu _ _
  have hd2 : d (p ^ c * q ^ (b + 1) * u) = (c + 1) * (b + 1 + 1) * d u :=
    d_formula hp hq hne hpu hqu _ _
  unfold IsSol at hs
  rw [hd1, hd2] at hs
  have hK : 0 < p ^ c * q ^ b * u * d u := by
    have hdu : 0 < d u := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu0.ne'⟩
    have := hp.pos; have := hq.pos; positivity
  have heq : p * (c + 1 + 1) * (b + 1) = q * (c + 1) * (b + 1 + 1) := by
    apply Nat.eq_of_mul_eq_mul_left hK
    calc p ^ c * q ^ b * u * d u * (p * (c + 1 + 1) * (b + 1))
        = p ^ (c + 1) * (q ^ b * u) * ((c + 1 + 1) * (b + 1) * d u) := by ring
      _ = p ^ c * q ^ (b + 1) * u * ((c + 1) * (b + 1 + 1) * d u) := hs
      _ = p ^ c * q ^ b * u * d u * (q * (c + 1) * (b + 1 + 1)) := by ring
  obtain ⟨h1, h2⟩ := classify hp hq hpq (by omega : 0 < c + 1) heq
  refine ⟨c + 1, u, h1, hpu, hqu, ?_, ?_⟩
  · rw [show q * (c + 1) - 1 = b by omega]; ring
  · rw [show c + 1 - 1 = c by omega, show q * (c + 1) = b + 1 by omega]

/-- Converse of `sol_shape`: `u` times the explicit pair is a solution for every `u` coprime to `p q`. -/
theorem mul_sol {p q x u : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x * (q - p) + 1 = p) (hpu : ¬ p ∣ u) (hqu : ¬ q ∣ u) :
    IsSol (p ^ x * q ^ (q * x - 1) * u) (p ^ (x - 1) * q ^ (q * x) * u) := by
  have cp : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpu
  have cq : Nat.Coprime q u := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqu
  have c1 : Nat.Coprime (p ^ x * q ^ (q * x - 1)) u :=
    Nat.Coprime.mul_left (cp.pow_left _) (cq.pow_left _)
  have c2 : Nat.Coprime (p ^ (x - 1) * q ^ (q * x)) u :=
    Nat.Coprime.mul_left (cp.pow_left _) (cq.pow_left _)
  have h := explicit_sol hp hq hpq hx
  unfold IsSol at h ⊢
  rw [d_mul_coprime c1, d_mul_coprime c2]
  calc p ^ x * q ^ (q * x - 1) * u * (d (p ^ x * q ^ (q * x - 1)) * d u)
      = (p ^ x * q ^ (q * x - 1) * d (p ^ x * q ^ (q * x - 1))) * (u * d u) := by ring
    _ = (p ^ (x - 1) * q ^ (q * x) * d (p ^ (x - 1) * q ^ (q * x))) * (u * d u) := by rw [h]
    _ = _ := by ring

/-- Proposition 4, existence: for primes `p < q`, a solution of ratio `p : q` exists iff
`q - p ∣ p - 1`. -/
theorem ratio_exists_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∃ m' n', 0 < m' ∧ q * m' = p * n' ∧ IsSol m' n') ↔ q - p ∣ p - 1 := by
  constructor
  · rintro ⟨m', n', hm, hrat, hs⟩
    obtain ⟨x, -, hx, -⟩ := sol_shape hp hq hpq hm hrat hs
    exact ⟨x, by rw [mul_comm]; omega⟩
  · rintro ⟨x, hx⟩
    have hx' : x * (q - p) + 1 = p := by have := hp.two_le; rw [mul_comm]; omega
    refine ⟨_, _, by have := hp.pos; have := hq.pos; positivity, ?_, explicit_sol hp hq hpq hx'⟩
    have hx0 := x_pos hp hx'
    obtain ⟨c, rfl⟩ : ∃ c, x = c + 1 := ⟨x - 1, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, q * (c + 1) = w + 1 :=
      ⟨q * (c + 1) - 1, (Nat.sub_add_cancel (Nat.mul_pos hq.pos (Nat.succ_pos c))).symm⟩
    rw [hw]; simp only [Nat.add_sub_cancel]; ring

/-- Uniqueness (Proposition 4): a solution of ratio `p : q` that is primitive in Schott's sense is the
explicit pair (which is primitive in Guy's sense too, by `explicit_primitive`). -/
theorem unique_primitive {p q m' n' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hrat : q * m' = p * n') (hP : PrimP2 m' n') :
    ∃ x, x * (q - p) + 1 = p ∧ m' = p ^ x * q ^ (q * x - 1) ∧ n' = p ^ (x - 1) * q ^ (q * x) := by
  obtain ⟨hs, hm, -, hprim⟩ := hP
  obtain ⟨x, u, hx, hpu, hqu, hm', hn'⟩ := sol_shape hp hq hpq hm hrat hs
  refine ⟨x, hx, ?_⟩
  suffices hu : u = 1 by subst hu; simpa using And.intro hm' hn'
  by_contra hu1
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hm'; omega)
  set m := p ^ x * q ^ (q * x - 1)
  set n := p ^ (x - 1) * q ^ (q * x)
  have hm0 : 0 < m := by have := hp.pos; have := hq.pos; positivity
  have hn0 : 0 < n := by have := hp.pos; have := hq.pos; positivity
  have hdm : m' / u = m := by rw [hm', Nat.mul_div_cancel _ hu0]
  have hdn : n' / u = n := by rw [hn', Nat.mul_div_cancel _ hu0]
  have hcop : Nat.Coprime m u := by
    have cp : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpu
    have cq : Nat.Coprime q u := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqu
    exact Nat.Coprime.mul_left (cp.pow_left _) (cq.pow_left _)
  apply hprim u (by omega) ⟨m, by rw [hm', mul_comm]⟩ ⟨n, by rw [hn', mul_comm]⟩
  rw [hdm, hdn, hm', d_mul_coprime hcop]
  exact ⟨explicit_sol hp hq hpq hx, by ring⟩

/-- **Cited, not proved.** Banks, Pollack and Pomerance, *Symmetric primes revisited*,
Integers 19 (2019) A54, Lemma 2 (via Heath-Brown's sets and Maynard's theorem), which gives arbitrarily large sets of pairwise
symmetric primes; its consequence used here: there are prime pairs `gcd(p - 1, q - 1) = q - p` with
arbitrarily large least element. -/
def SymmetricPairsUnbounded : Prop :=
  ∀ N : ℕ, ∃ p q, N < p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ Nat.gcd (p - 1) (q - 1) = q - p

/-- Theorem 2 of the paper from the symmetric-prime lemma of Banks, Pollack and Pomerance. -/
theorem infinite_primP1_of_symmetric (hS : SymmetricPairsUnbounded) :
    {mn : ℕ × ℕ | PrimP1 mn.1 mn.2}.Infinite := by
  apply Set.Infinite.of_image Prod.fst
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, q, hNp, hp, hq, hpq, hg⟩ := hS N
  have hdvd : q - p ∣ p - 1 := hg ▸ Nat.gcd_dvd_left _ _
  obtain ⟨x, hx⟩ := hdvd
  have hx' : x * (q - p) + 1 = p := by have := hp.two_le; rw [mul_comm]; omega
  refine ⟨p ^ x * q ^ (q * x - 1), ⟨(p ^ x * q ^ (q * x - 1), p ^ (x - 1) * q ^ (q * x)),
    explicit_primitive hp hq hpq hx', rfl⟩, ?_⟩
  have h1 : p ≤ p ^ x := Nat.le_self_pow (x_pos hp hx').ne' p
  have h2 : p ^ x ≤ p ^ x * q ^ (q * x - 1) :=
    Nat.le_mul_of_pos_right _ (by have := hq.pos; positivity)
  omega

theorem infinite_primP2_of_symmetric (hS : SymmetricPairsUnbounded) :
    {mn : ℕ × ℕ | PrimP2 mn.1 mn.2}.Infinite :=
  (infinite_primP1_of_symmetric hS).mono fun _ h ↦ PrimP1.toP2 h

end GuyB12
