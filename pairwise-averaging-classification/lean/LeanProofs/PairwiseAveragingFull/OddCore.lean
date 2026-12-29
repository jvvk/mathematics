import LeanProofs.PairwiseAveragingFull.OddOps

/-!
# Pairwise averaging: odd lengths at least seven

`St x` is the centred integer paired list of length `n = 2k + 1`, `k ≥ 3` (pairs `x`, singleton `-2 ∑ x`).
**Theorem** (report, "Binary Euclidean reduction" and "Reaching zero"): if for every prime `p ∣ n` the pairs are
not all congruent modulo `p`, then `St x` is solvable.

* *Binary reduction* with a fixed base pair `b`: subtracting or adding one difference from another and halving even
  differences strictly lowers `∑ |x i - x b|`, ending with at most one nonzero difference, and that one odd.
* Divide by the gcd. After one reduction, the reflection `R_cb` puts the singleton into a third pair; then for every
  odd prime `q` the pairs are not all congruent modulo `q`, so a second reduction leaves a difference `±1`.
* The unit difference walks a third pair to `0`, a reduction with base `0` leaves one nonzero pair `v` with
  singleton `-2 v`, and three moves finish.

The report tracks the odd part of the gcd of the differences. Here the same information is carried by two
invariants, each kept by every operation: the pairs are not all congruent modulo `q`, and not all divisible by `q`.
The report's bisection ("for a faster construction") is not used; the unit walk it mentions first suffices.
-/

namespace PairwiseAveragingFull

open Finset

variable {k : ℕ}

/-- All pairs congruent modulo `q`. -/
def AllCong (q : ℕ) (x : Fin k → ℤ) : Prop := ∀ i j, (x i : ZMod q) = x j

/-- All pairs divisible by `q`. -/
def AllZero (q : ℕ) (x : Fin k → ℤ) : Prop := ∀ i, (x i : ZMod q) = 0

section Invariants

variable (q : ℕ) (x : Fin k → ℤ) {i j l : Fin k}

theorem allCong_op1 (hij : i ≠ j) (hil : i ≠ l) :
    AllCong q (Function.update x i (x i + x j - x l)) → AllCong q x := by
  intro h
  have key : ∀ a, (x a : ZMod q) = x j := by
    intro a
    have ha := h a j
    by_cases hai : a = i
    · subst hai
      have hl := h l j
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hil),
        Function.update_of_ne (Ne.symm hij)] at ha hl
      push_cast at ha
      linear_combination ha + hl
    · simpa [Function.update_of_ne hai, Function.update_of_ne (Ne.symm hij)] using ha
  intro a b; rw [key a, key b]

theorem allCong_mid (hij : i ≠ j) {m : ℤ} (hm : x i + x j = 2 * m) :
    AllCong q (Function.update x i m) → AllCong q x := by
  intro h
  have hm' : (x i : ZMod q) + x j = 2 * m := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) hm
  have key : ∀ a, (x a : ZMod q) = x j := by
    intro a
    have ha := h a j
    by_cases hai : a = i
    · subst hai
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)] at ha
      linear_combination hm' + 2 * ha
    · simpa [Function.update_of_ne hai, Function.update_of_ne (Ne.symm hij)] using ha
  intro a b; rw [key a, key b]

theorem allZero_op1 (hij : i ≠ j) (hil : i ≠ l) :
    AllZero q (Function.update x i (x i + x j - x l)) → AllZero q x := by
  intro h a
  have ha := h a
  by_cases hai : a = i
  · subst hai
    have hj := h j
    have hl := h l
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hil),
      Function.update_of_ne (Ne.symm hij)] at ha hj hl
    push_cast at ha
    linear_combination ha - hj + hl
  · simpa [Function.update_of_ne hai] using ha

theorem allZero_mid (hij : i ≠ j) {m : ℤ} (hm : x i + x j = 2 * m) :
    AllZero q (Function.update x i m) → AllZero q x := by
  intro h a
  have hm' : (x i : ZMod q) + x j = 2 * m := by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod q)) hm
  have ha := h a
  by_cases hai : a = i
  · subst hai
    have hj := h j
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)] at ha hj
    linear_combination hm' + 2 * ha - hj
  · simpa [Function.update_of_ne hai] using ha

end Invariants

theorem exists_third (hk : 3 ≤ k) (a b : Fin k) : ∃ l, l ≠ a ∧ l ≠ b := by
  have hlt : ({a, b} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_le_two (a := a) (b := b)
    omega
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2⟩

/-! ### Binary reduction -/

/-- `∑ |x i - x b|`. -/
def dist (b : Fin k) (x : Fin k → ℤ) : ℕ := ∑ i, (x i - x b).natAbs

/-- At most one difference from the base is nonzero, and a nonzero difference is odd. -/
def Reduced (b : Fin k) (x : Fin k → ℤ) : Prop :=
  (∀ i, Even (x i - x b) → x i = x b) ∧ (∀ i j, i ≠ b → j ≠ b → i ≠ j → x i = x b ∨ x j = x b)

theorem dist_update {b i : Fin k} (hib : i ≠ b) (x : Fin k → ℤ) (v : ℤ) :
    dist b (Function.update x i v) + (x i - x b).natAbs = dist b x + (v - x b).natAbs := by
  have hb : Function.update x i v b = x b := Function.update_of_ne (Ne.symm hib) _ _
  have e : ∀ l, (Function.update x i v l - Function.update x i v b).natAbs =
      Function.update (fun l => (x l - x b).natAbs) i (v - x b).natAbs l := by
    intro l
    rw [hb]
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  simp only [dist, e]
  rw [Finset.sum_update_of_mem (mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) (fun l => (x l - x b).natAbs)]
  ring

/-- **Binary reduction.** An invariant kept by the reduction steps, which gives solvability for reduced lists,
gives solvability for all lists. -/
theorem binary_reduction (hk : 3 ≤ k) (b : Fin k) (Inv : (Fin k → ℤ) → Prop)
    (hop1 : ∀ x i j l, i ≠ b → i ≠ j → i ≠ l → Inv x → Inv (Function.update x i (x i + x j - x l)))
    (hmid : ∀ x i m, i ≠ b → x i + x b = 2 * m → Inv x → Inv (Function.update x i m))
    (hred : ∀ x, Inv x → Reduced b x → Solvable (St x)) :
    ∀ x, Inv x → Solvable (St x) := by
  suffices H : ∀ N x, dist b x = N → Inv x → Solvable (St x) from fun x hx => H _ x rfl hx
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hx
  by_cases hr : Reduced b x
  · exact hred x hx hr
  simp only [Reduced, not_and_or, not_forall] at hr
  rcases hr with ⟨i, hev, hne⟩ | ⟨i, j, hib, hjb, hij, hne⟩
  · -- halve an even difference
    have hib : i ≠ b := fun h => hne (by rw [h])
    obtain ⟨e, he⟩ := hev
    have hm : x i + x b = 2 * (x b + e) := by linarith
    apply St_mid hk x hib hm
    have hd := dist_update hib x (x b + e)
    refine ih _ ?_ _ rfl (hmid x i _ hib hm hx)
    have : (x b + e - x b).natAbs < (x i - x b).natAbs := by
      have : e ≠ 0 := by intro h0; apply hne; linarith
      rw [he]; omega
    omega
  · -- subtract or add one difference from another
    push Not at hne
    obtain ⟨hi, hj⟩ := hne
    -- `i` has the larger difference
    wlog hle : (x j - x b).natAbs ≤ (x i - x b).natAbs generalizing i j
    · exact this j i hjb hib (Ne.symm hij) hj hi (by omega)
    have hdi : x i - x b ≠ 0 := sub_ne_zero.mpr hi
    have hdj : x j - x b ≠ 0 := sub_ne_zero.mpr hj
    by_cases hsub : (x i - x b - (x j - x b)).natAbs < (x i - x b).natAbs
    · apply St_op1 hk x (j := b) (l := j) hib hij
      have hd := dist_update hib x (x i + x b - x j)
      refine ih _ ?_ _ rfl (hop1 x i b j hib hib hij hx)
      have : (x i + x b - x j - x b).natAbs < (x i - x b).natAbs := by
        have : x i + x b - x j - x b = x i - x b - (x j - x b) := by ring
        rw [this]; exact hsub
      omega
    · apply St_op1 hk x (j := j) (l := b) hij hib
      have hd := dist_update hib x (x i + x j - x b)
      refine ih _ ?_ _ rfl (hop1 x i j b hib hij hib hx)
      have : (x i + x j - x b - x b).natAbs < (x i - x b).natAbs := by
        have : x i + x j - x b - x b = x i - x b + (x j - x b) := by ring
        rw [this]; omega
      omega

/-- A reduced list: one difference `d` at `a`, all others zero. -/
theorem reduced_shape {b : Fin k} {x : Fin k → ℤ} (hr : Reduced b x) (a : Fin k) (ha : x a ≠ x b) :
    ∀ i, i ≠ a → x i = x b := by
  intro i hia
  by_cases hib : i = b
  · rw [hib]
  have hab : a ≠ b := fun h => ha (by rw [h])
  rcases hr.2 i a hib hab hia with h | h
  · exact h
  · exact absurd h ha

/-! ### The stages -/

/-- Base `0`: one nonzero pair remains, and three moves finish. -/
theorem stage_zero (hk : 3 ≤ k) (b : Fin k) : ∀ x : Fin k → ℤ, x b = 0 → Solvable (St x) := by
  apply binary_reduction hk b (fun x => x b = 0)
  · intro x i j l hib _ _ hx
    simp [Function.update_of_ne (Ne.symm hib), hx]
  · intro x i m hib _ hx
    simp [Function.update_of_ne (Ne.symm hib), hx]
  · intro x hx hr
    by_cases hall : ∀ i, x i = x b
    · have : x = Pi.single b 0 := by
        funext i; rw [hall i, hx]; simp
      rw [this]; exact St_single (by omega) b 0
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      have hs := reduced_shape hr a ha
      have : x = Pi.single a (x a) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp
        · rw [hs i hia, hx]; simp [hia]
      rw [this]; exact St_single (by omega) a _

/-- A unit difference between pairs `i` and `j` walks pair `l` to `0`. -/
theorem stage_unit (hk : 3 ≤ k) {i j l : Fin k} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ∀ x : Fin k → ℤ, (x j - x i = 1 ∨ x j - x i = -1) → Solvable (St x) := by
  suffices H : ∀ N (x : Fin k → ℤ), (x l).natAbs = N → (x j - x i = 1 ∨ x j - x i = -1) →
      Solvable (St x) from fun x hx => H _ x rfl hx
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hε
  by_cases h0 : x l = 0
  · exact stage_zero hk l x h0
  have hi' : ∀ v, Function.update x l v i = x i := fun v => Function.update_of_ne (Ne.symm hli) _ _
  have hj' : ∀ v, Function.update x l v j = x j := fun v => Function.update_of_ne (Ne.symm hlj) _ _
  by_cases hdec : (x l + x i - x j).natAbs < (x l).natAbs
  · apply St_op1 hk x hli hlj
    exact ih _ (by rw [Function.update_self]; omega) _ rfl (by rw [hi', hj']; exact hε)
  · apply St_op1 hk x hlj hli
    refine ih _ ?_ _ rfl (by rw [hi', hj']; exact hε)
    simp only [Function.update_self]
    omega

/-- For every odd prime `q` the pairs are not all congruent modulo `q`. -/
theorem stage_two (hk : 3 ≤ k) :
    ∀ x : Fin k → ℤ, (∀ q, q.Prime → q ≠ 2 → ¬ AllCong q x) → Solvable (St x) := by
  set b : Fin k := ⟨0, by omega⟩
  apply binary_reduction hk b
  · intro x i j l _ hij hil hx q hq hq2 hc
    exact hx q hq hq2 (allCong_op1 q x hij hil hc)
  · intro x i m hib hm hx q hq hq2 hc
    exact hx q hq hq2 (allCong_mid q x hib hm hc)
  · intro x hx hr
    by_cases hall : ∀ i, x i = x b
    · exact absurd (fun i j => by rw [hall i, hall j]) (hx 3 Nat.prime_three (by norm_num))
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hs := reduced_shape hr a ha
    have hab : a ≠ b := fun h => ha (by rw [h])
    have hodd : ¬ Even (x a - x b) := fun h => ha (hr.1 a h)
    have hunit : (x a - x b).natAbs = 1 := by
      by_contra h1
      set q := (x a - x b).natAbs.minFac
      have hq : q.Prime := Nat.minFac_prime h1
      have hqd : (q : ℤ) ∣ x a - x b := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
      have hq2 : q ≠ 2 := by
        intro h2
        apply hodd
        rw [h2] at hqd
        exact even_iff_two_dvd.mpr (by exact_mod_cast hqd)
      apply hx q hq hq2
      have key : ∀ i, (x i : ZMod q) = x b := by
        intro i
        by_cases hia : i = a
        · subst hia
          have := (ZMod.intCast_eq_intCast_iff_dvd_sub (x b) (x i) q).mpr hqd
          exact this.symm
        · rw [hs i hia]
      intro i j; rw [key i, key j]
    obtain ⟨l, hla, hlb⟩ := exists_third hk a b
    exact stage_unit hk (Ne.symm hab) hlb hla x (by omega)

/-- First reduction: pairs not all congruent modulo primes dividing `n`, and not all divisible by any odd prime. -/
theorem stage_one (hk : 3 ≤ k) :
    ∀ x : Fin k → ℤ, ((∀ p, p.Prime → p ∣ 2 * k + 1 → ¬ AllCong p x) ∧
      (∀ q, q.Prime → q ≠ 2 → ¬ AllZero q x)) → Solvable (St x) := by
  set b : Fin k := ⟨0, by omega⟩
  apply binary_reduction hk b
  · intro x i j l _ hij hil hx
    exact ⟨fun p hp hpn hc => hx.1 p hp hpn (allCong_op1 p x hij hil hc),
      fun q hq hq2 hc => hx.2 q hq hq2 (allZero_op1 q x hij hil hc)⟩
  · intro x i m hib hm hx
    exact ⟨fun p hp hpn hc => hx.1 p hp hpn (allCong_mid p x hib hm hc),
      fun q hq hq2 hc => hx.2 q hq hq2 (allZero_mid q x hib hm hc)⟩
  · intro x hx hr
    have hn1 : 2 * k + 1 ≠ 1 := by omega
    by_cases hall : ∀ i, x i = x b
    · exact absurd (fun i j => by rw [hall i, hall j])
        (hx.1 _ (Nat.minFac_prime hn1) (Nat.minFac_dvd _))
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hs := reduced_shape hr a ha
    have hab : a ≠ b := fun h => ha (by rw [h])
    obtain ⟨c, hca, hcb⟩ := exists_third hk a b
    -- reflect: pair `c` takes the singleton's value
    apply St_R hk x hcb
    apply stage_two hk
    intro q hq hq2 hc
    have := Fact.mk hq
    set x' := Function.update x c (x c + (S x - x b))
    have hxa : x' a = x a := Function.update_of_ne (Ne.symm hca) _ _
    have hxb : x' b = x b := Function.update_of_ne (Ne.symm hcb) _ _
    have hxc : x' c = x c + (S x - x b) := Function.update_self _ _ _
    have h1 : (x a : ZMod q) = x b := by have := hc a b; rwa [hxa, hxb] at this
    have key : ∀ i, (x i : ZMod q) = x b := by
      intro i
      by_cases hia : i = a
      · rw [hia, h1]
      · rw [hs i hia]
    have hsum : (∑ i, (x i : ZMod q)) = k * x b := by
      rw [Finset.sum_congr rfl (fun i _ => key i)]; simp
    have h2 : ((S x : ℤ) : ZMod q) = x b := by
      have := hc c b
      rw [hxc, hxb, hs c hca] at this
      push_cast at this
      linear_combination this
    have h3 : ((2 * k + 1 : ℕ) : ZMod q) * (x b : ZMod q) = 0 := by
      simp only [S] at h2
      push_cast at h2 ⊢
      rw [hsum] at h2
      linear_combination -h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rw [ZMod.natCast_eq_zero_iff] at h4
      exact hx.1 q hq h4 (fun i j => by rw [key i, key j])
    · exact hx.2 q hq hq2 (fun i => by rw [key i, h4])

/-- **Odd lengths `2k + 1 ≥ 7`.** -/
theorem odd_core (hk : 3 ≤ k) (u : Fin k → ℤ) (hu : ∀ p, p.Prime → p ∣ 2 * k + 1 → ¬ AllCong p u) :
    Solvable (St u) := by
  have hn1 : 2 * k + 1 ≠ 1 := by omega
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨g', hg', hg1⟩ := Finset.extract_gcd u hne
  set g := (univ : Finset (Fin k)).gcd u
  have hg0 : g ≠ 0 := by
    intro h0
    apply hu _ (Nat.minFac_prime hn1) (Nat.minFac_dvd _)
    intro i j
    rw [hg' i (mem_univ _), hg' j (mem_univ _), h0]; simp
  have hS : S u = g * S g' := by
    simp only [S]
    rw [show ∑ i, u i = g * ∑ i, g' i by
      rw [Finset.mul_sum]; exact sum_congr rfl (fun i _ => hg' i (mem_univ _))]
    ring
  have hscale : St u = fun a => (g : ℚ) * St g' a := by
    funext a
    rw [St_eq, St_eq]
    rcases a with ⟨i, b⟩ | v
    · simp [Λ, hg' i (mem_univ _)]
    · simp [Λ, hS]
  rw [hscale, solvable_smul_iff (by exact_mod_cast hg0)]
  apply stage_one hk
  refine ⟨fun p hp hpn hc => hu p hp hpn ?_, fun q hq hq2 hc => ?_⟩
  · intro i j
    rw [hg' i (mem_univ _), hg' j (mem_univ _)]
    push_cast
    rw [hc i j]
  · have : (q : ℤ) ∣ (univ : Finset (Fin k)).gcd g' := by
      apply Finset.dvd_gcd
      intro i _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hc i)
    rw [hg1] at this
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact hq.one_lt.ne' (by exact_mod_cast this)

end PairwiseAveragingFull
