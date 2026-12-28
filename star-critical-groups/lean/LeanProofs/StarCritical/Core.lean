/-
# The arithmetic core

If no prime divides four of the entries and `c · L² = ∏ d i`, where every `d i` divides `L`, then
`c ≤ a (n-2)`.
-/
import LeanProofs.StarCritical.Bounds

namespace StarCritical
open Finset

variable {n : ℕ} {d : ℕ → ℕ}

/-- If exactly one of the entries is divisible by the prime `q`, and it carries the full power of
`q` in `Q`, then `Q - ∑ Q / d i` is not divisible by `q`. -/
theorem mod_lemma {Q N k i q : ℕ} (hq : q.Prime) (hdvd : ∀ j < k, d j ∣ Q)
    (hsum : Q = N + ∑ j ∈ range k, Q / d j) (hQ : q ∣ Q) (hN : q ∣ N) (hi : i < k)
    (ho : ∀ j < k, j ≠ i → ¬ q ∣ d j) (hf : ¬ q ∣ Q / d i) : False := by
  apply hf
  rw [← add_sum_erase _ _ (mem_range.mpr hi)] at hsum
  have h1 : q ∣ ∑ j ∈ (range k).erase i, Q / d j := by
    refine dvd_sum fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    have h := Nat.mul_div_cancel' (hdvd j hj.2)
    rw [← h] at hQ
    exact (hq.dvd_mul.mp hQ).resolve_left (ho j hj.2 hj.1)
  have h2 : q ∣ (N + ∑ j ∈ (range k).erase i, Q / d j) + Q / d i := by
    rw [show N + ∑ j ∈ (range k).erase i, Q / d j + Q / d i =
      N + (Q / d i + ∑ j ∈ (range k).erase i, Q / d j) by ring, ← hsum]; exact hQ
  exact (Nat.dvd_add_right (dvd_add hN h1)).mp h2

theorem not_dvd_prod_div {k i q : ℕ} (hq : q.Prime) (hi : i < k) (hp : 0 < d i)
    (ho : ∀ j < k, j ≠ i → ¬ q ∣ d j) : ¬ q ∣ (∏ j ∈ range k, d j) / d i := by
  rw [← mul_prod_erase _ _ (mem_range.mpr hi), Nat.mul_div_cancel_left _ hp]
  intro h
  obtain ⟨j, hj, h'⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
  simp only [mem_erase, mem_range] at hj
  exact ho j hj.2 hj.1 h'

theorem prod_dvd_of_coprime {k L : ℕ} (h : ∀ i < k, d i ∣ L)
    (hc : ∀ i j, i < j → j < k → (d i).Coprime (d j)) : ∏ i ∈ range k, d i ∣ L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
      (ih (fun i hi => h i (by omega)) fun i j h1 h2 => hc i j h1 (by omega)) (h k (by omega))
    exact Nat.Coprime.prod_left fun i hi => hc i k (mem_range.mp hi) (by omega)

namespace Good

/-- `Q R_k` is a positive integer when the first `k` entries divide `Q`. -/
theorem num_of_dvd (g : Good n d) {k Q : ℕ} (h : k < n) (hQ : 0 < Q) (hd : ∀ i < k, d i ∣ Q) :
    ∃ N : ℕ, 0 < N ∧ (Q : ℝ) * R d k = N ∧ Q = N + ∑ i ∈ range k, Q / d i := by
  have e : (Q : ℝ) * R d k = Q - (∑ i ∈ range k, Q / d i : ℕ) := by
    rw [R, mul_sub, mul_one, mul_sum, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have := g.posR (i := i) (by omega)
    rw [Nat.cast_div (hd i hi') this.ne']; ring
  have p : (0 : ℝ) < Q * R d k := mul_pos (by exact_mod_cast hQ) (g.R_pos h)
  have lt : ∑ i ∈ range k, Q / d i < Q := by
    rw [e] at p; exact_mod_cast sub_pos.mp p
  refine ⟨Q - ∑ i ∈ range k, Q / d i, by omega, ?_, by omega⟩
  rw [e, Nat.cast_sub lt.le]

/-- Remainder bound when the first entry is at least 3. -/
theorem R_ge_odd (g : Good n d) (h0 : 3 ≤ d 0) {m : ℕ} (hm : 3 + m < n) :
    (1 : ℝ) / ext 30 m ≤ R d (3 + m) := by
  refine g.R_ge (l := fun i => if i < 2 then 1 / 3 else 3 / 10) (by norm_num) ?_ ?_ ?_ ?_ hm
  · intro i _; split_ifs <;> norm_num
  · norm_num [sum_range_succ]
  · norm_num [prod_range_succ]
  · have b : ∀ i < n, (1 / d i : ℝ) ≤ 1 / 3 := fun i hi =>
      one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast h0.trans (g.monoLe (Nat.zero_le i) hi))
    have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    intro j hj _
    interval_cases j <;> simp only [sum_range_succ, sum_range_zero, zero_add] <;> norm_num at * <;>
      linarith

/-- Remainder bound when the entries are at least `2, 5, 5`. -/
theorem R_ge_five (g : Good n d) (h0 : 2 ≤ d 0) (h1 : 5 ≤ d 1) {m : ℕ} (hm : 4 + m < n) :
    (1 : ℝ) / ext 510 m ≤ R d (4 + m) := by
  refine g.R_ge (l := fun i => if i = 0 then 1 / 2 else if i < 3 then 1 / 5 else 5 / 51)
    (by norm_num) ?_ ?_ ?_ ?_ hm
  · intro i _; split_ifs <;> norm_num
  · norm_num [sum_range_succ]
  · norm_num [prod_range_succ]
  · have b0 : (1 / d 0 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h0)
    have b : ∀ i, 1 ≤ i → i < n → (1 / d i : ℝ) ≤ 1 / 5 := fun i h hi =>
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1.trans (g.monoLe h hi))
    have b1 := b 1 le_rfl (by omega)
    have b2 := b 2 (by omega) (by omega)
    intro j hj _
    interval_cases j <;> simp only [sum_range_succ, sum_range_zero, zero_add] <;> norm_num at * <;>
      linarith

end Good

theorem ext30_le (m : ℕ) : 2 * ext 30 (m + 2) ≤ a (m + 5) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring, a_succ, ext]
    nlinarith

theorem ext510_le (m : ℕ) : 3 * ext 510 m ≤ a (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by ring, a_succ, ext]
    nlinarith

theorem le_of_div_le {Q A q : ℕ} (hA : 0 < A) (hQ : 0 < Q) {r : ℝ} (h : (1 : ℝ) / A ≤ r)
    (e : (Q : ℝ) * r = q) : Q ≤ q * A := by
  have A' : (0 : ℝ) < A := by exact_mod_cast hA
  have Q' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_le_iff₀ A'] at h
  have : (Q : ℝ) ≤ q * A := by rw [← e]; nlinarith
  exact_mod_cast this

/-- No prime divides four entries. -/
def NoFour (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i j k l, i < n → j < n → k < n → l < n → i ≠ j → i ≠ k → i ≠ l → j ≠ k →
    j ≠ l → k ≠ l → p ∣ d i → p ∣ d j → p ∣ d k → p ∣ d l → False

/-- The case where the two largest entries are both `L`. -/
theorem core_one (g : Good n d) {k L c : ℕ} (hk : k + 2 = n) (hk2 : 2 ≤ k) (F : NoFour n d)
    (hL : ∀ i < n, d i ∣ L) (hx : d k = L) (hy : d (k + 1) = L)
    (hc : c = ∏ i ∈ range k, d i) : c ≤ a k := by
  have L0 : 0 < L := hx ▸ g.pos k (by omega)
  have only : ∀ p : ℕ, p.Prime → ∀ i j, i < k → j < k → i ≠ j → p ∣ d i → ¬ p ∣ d j := by
    intro p hp i j hi hj hij h1 h2
    have h3 : p ∣ L := h1.trans (hL i (by omega))
    exact F p hp i j k (k + 1) (by omega) (by omega) (by omega) (by omega) hij (by omega) (by omega)
      (by omega) (by omega) (by omega) h1 h2 (hx ▸ h3) (hy ▸ h3)
  have cop : ∀ i j, i < j → j < k → (d i).Coprime (d j) := fun i j h1 h2 =>
    Nat.coprime_of_dvd fun p hp h3 h4 => only p hp i j (by omega) h2 (by omega) h3 h4
  obtain ⟨t, ht⟩ : c ∣ L := hc ▸ prod_dvd_of_coprime (fun i hi => hL i (by omega)) cop
  have c0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at ht; omega
  have hdc : ∀ i < k, d i ∣ c := fun i hi => hc ▸ dvd_prod_of_mem _ (mem_range.mpr hi)
  obtain ⟨N, hN, e, es⟩ := g.num_of_dvd (k := k) (by omega) c0 hdc
  have LR : (0 : ℝ) < L := by exact_mod_cast L0
  have Rk : R d k = 2 / L := by
    rw [g.R_eq_tail (by omega), ← hk, sum_Ico_eq_sum_range, show k + 2 - k = 2 by omega]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, hx, hy]; ring
  have hNt : N * t = 2 := by
    rw [Rk, ht] at e
    have c' : (0 : ℝ) < c := by exact_mod_cast c0
    have t' : (0 : ℝ) < t := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => by simp [h] at ht; omega
    have : (N * t : ℝ) = 2 := by rw [← e]; push_cast; field_simp
    exact_mod_cast this
  have hN2 : N ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨t, hNt.symm⟩
  interval_cases N
  · simpa using le_of_div_le (a_pos k) c0 (g.curtiss (by omega)) e
  · -- all entries but the last two are odd
    have odd : ∀ i < k, ¬ 2 ∣ d i := by
      intro i hi h2
      refine mod_lemma Nat.prime_two hdc es (h2.trans (hdc i hi)) dvd_rfl hi
        (fun j hj hji => only 2 Nat.prime_two i j hi hj hji.symm h2) ?_
      rw [hc]
      exact not_dvd_prod_div Nat.prime_two hi (g.pos i (by omega))
        (fun j hj hji => only 2 Nat.prime_two i j hi hj hji.symm h2)
    have ne1 : ∀ i < n, d i ≠ 1 := by
      intro i hi h
      have h0 : d 0 = 1 := by
        have := g.monoLe (Nat.zero_le i) hi; have := g.pos 0 (by omega); omega
      have := g.R_pos (j := 1) (by omega)
      simp [R, h0] at this
    have h0 : 3 ≤ d 0 := by
      have := odd 0 (by omega); have := ne1 0 (by omega); have := g.pos 0 (by omega); omega
    by_cases h5 : 5 ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      have h := g.R_ge_odd h0 (m := m + 2) (by omega)
      rw [show 3 + (m + 2) = m + 5 by ring] at h
      exact (le_of_div_le (ext_pos (by norm_num) _) c0 h e).trans (ext30_le m)
    · exfalso
      have lt : ∀ i, i + 1 < k → d i + 2 ≤ d (i + 1) := by
        intro i hi
        have h1 := g.mono i (by omega)
        have h2 := odd i (by omega); have h3 := odd (i + 1) hi
        have h4 : d i ≠ d (i + 1) := fun h => by
          have := cop i (i + 1) (by omega) hi
          rw [← h, Nat.coprime_self] at this
          exact ne1 i (by omega) this
        omega
      have b : ∀ (i v : ℕ), 0 < v → v ≤ d i → (1 / d i : ℝ) ≤ 1 / v := fun i v hv h =>
        one_div_le_one_div_of_le (by exact_mod_cast hv) (by exact_mod_cast h)
      have h1 := lt 0 (by omega)
      simp only [zero_add] at h1
      have b0 := b 0 3 (by norm_num) h0
      have b1 := b 1 5 (by norm_num) (by omega)
      have low : 15 ≤ c := by
        rw [hc]
        calc 15 ≤ d 0 * d 1 := Nat.mul_le_mul h0 (by omega : 5 ≤ d 1)
          _ = ∏ i ∈ range 2, d i := by simp [prod_range_succ]
          _ ≤ _ := Nat.le_of_dvd (prod_pos fun i hi => g.pos i (by simp at hi; omega))
              (prod_dvd_prod_of_subset _ _ _ (range_subset_range.mpr hk2))
      have low' : (15 : ℝ) ≤ c := by exact_mod_cast low
      have hR : (67 : ℝ) / 315 ≤ R d k := by
        have hk5 : k < 5 := by omega
        interval_cases k
        · simp only [R, sum_range_succ, sum_range_zero, zero_add]; norm_num at *; linarith
        · have h2 := lt 1 (by omega)
          have b2 := b 2 7 (by norm_num) (by simp only [Nat.reduceAdd] at h2; omega)
          simp only [R, sum_range_succ, sum_range_zero, zero_add]; norm_num at *; linarith
        · have h2 := lt 1 (by omega)
          have h3 := lt 2 (by omega)
          simp only [Nat.reduceAdd] at h2 h3
          have b2 := b 2 7 (by norm_num) (by omega)
          have b3 := b 3 9 (by norm_num) (by omega)
          simp only [R, sum_range_succ, sum_range_zero, zero_add]; norm_num at *; linarith
      push_cast at e
      nlinarith

/-- The case where the two largest entries are `L/2` and `L`. -/
theorem core_two (g : Good n d) {k L c : ℕ} (hk : k + 2 = n) (hk2 : 2 ≤ k) (F : NoFour n d)
    (hL : ∀ i < n, d i ∣ L) (hx : 2 * d k = L) (hy : d (k + 1) = L)
    (hc : 2 * c = ∏ i ∈ range k, d i) : c ≤ a k := by
  have x0 : 0 < d k := g.pos k (by omega)
  have L0 : 0 < L := by omega
  have T0 : 0 < ∏ i ∈ range k, d i := prod_pos fun i hi => g.pos i (by simp at hi; omega)
  have c0 : 0 < c := by omega
  -- a prime dividing two of the first `k` entries does not divide `d k`
  have two : ∀ p : ℕ, p.Prime → ∀ i j, i < k → j < k → i ≠ j → p ∣ d i → p ∣ d j → ¬ p ∣ d k := by
    intro p hp i j hi hj hij h1 h2 h3
    exact F p hp i j k (k + 1) (by omega) (by omega) (by omega) (by omega) hij (by omega) (by omega)
      (by omega) (by omega) (by omega) h1 h2 h3 (hy ▸ h1.trans (hL i (by omega)))
  have is2 : ∀ p : ℕ, p.Prime → ∀ i j, i < k → j < k → i ≠ j → p ∣ d i → p ∣ d j → p = 2 := by
    intro p hp i j hi hj hij h1 h2
    have h3 : p ∣ 2 * d k := hx ▸ h1.trans (hL i (by omega))
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((hp.dvd_mul.mp h3).resolve_right (two p hp i j hi hj hij h1 h2))
  obtain ⟨Q, hQ1, hQ2, ⟨u, hQ3⟩, hQ4⟩ : ∃ Q, (∀ i < k, d i ∣ Q) ∧ Q ∣ L ∧
      Q ∣ ∏ i ∈ range k, d i ∧ c ≤ Q := by
    by_cases cop : ∀ i j, i < j → j < k → (d i).Coprime (d j)
    · exact ⟨_, fun i hi => dvd_prod_of_mem _ (mem_range.mpr hi),
        prod_dvd_of_coprime (fun i hi => hL i (by omega)) cop, dvd_rfl, by omega⟩
    · push Not at cop
      obtain ⟨i, j, hij, hj, hn⟩ := cop
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      obtain rfl := is2 p hp i j (by omega) hj (by omega) h1 h2
      have odd := two 2 hp i j (by omega) hj (by omega) h1 h2
      obtain ⟨v, hv⟩ := h1
      have v0 : 0 < v := by have := g.pos i (by omega); omega
      have vodd : ¬ 2 ∣ v := by
        rintro ⟨w, rfl⟩
        have h4 : 2 * (2 * w) ∣ 2 * d k := by rw [← hv, hx]; exact hL i (by omega)
        exact odd ((Dvd.intro w rfl).trans (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4))
      let d' := Function.update d i v
      have di : d' i = v := Function.update_self ..
      have dn : ∀ l, l ≠ i → d' l = d l := fun l h => Function.update_of_ne h ..
      have dd : ∀ l, d' l ∣ d l := fun l => by
        by_cases h : l = i
        · subst h; rw [di, hv]; exact Dvd.intro_left 2 rfl
        · rw [dn l h]
      have ec : c = ∏ l ∈ range k, d' l := by
        have hi : i ∈ range k := mem_range.mpr (by omega)
        rw [← mul_prod_erase _ _ hi] at hc ⊢
        rw [di, prod_congr rfl fun l hl => dn l (ne_of_mem_erase hl)]
        rw [hv, mul_assoc] at hc
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) hc
      have cop' : ∀ l m, l < m → m < k → (d' l).Coprime (d' m) := by
        intro l m h1' h2'
        refine Nat.coprime_of_dvd fun q hq h3 h4 => ?_
        have h3' := h3.trans (dd l); have h4' := h4.trans (dd m)
        obtain rfl := is2 q hq l m (by omega) h2' (by omega) h3' h4'
        by_cases e1 : l = i
        · subst e1; rw [di] at h3; exact vodd h3
        by_cases e2 : m = i
        · subst e2; rw [di] at h4; exact vodd h4
        exact F 2 hq i l m (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (hv ▸ Dvd.intro v rfl) h3' h4'
          (hy ▸ hx ▸ Dvd.intro (d k) rfl)
      have mem : ∀ l < k, d' l ∣ c := fun l hl => ec ▸ dvd_prod_of_mem _ (mem_range.mpr hl)
      refine ⟨c, fun l hl => ?_, ?_, hc ▸ Dvd.intro_left 2 rfl, le_rfl⟩
      · by_cases h : l = i
        · subst h
          rw [hv]
          refine Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr vodd) ?_ (di ▸ mem l hl)
          exact h2.trans (dn j (by omega) ▸ mem j hj)
        · exact dn l h ▸ mem l hl
      · rw [ec]
        exact prod_dvd_of_coprime (fun l hl => (dd l).trans (hL l (by omega))) cop'
  have Q0 : 0 < Q := by omega
  obtain ⟨N, hN, e, es⟩ := g.num_of_dvd (k := k) (by omega) Q0 hQ1
  obtain ⟨t, ht⟩ := hQ2
  have xR : (0 : ℝ) < d k := by exact_mod_cast x0
  have Rk : R d k = 3 / L := by
    rw [g.R_eq_tail (by omega), ← hk, sum_Ico_eq_sum_range, show k + 2 - k = 2 by omega]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, hy, ← hx]
    push_cast; field_simp; norm_num
  have hNt : N * t = 3 := by
    have LR : (0 : ℝ) < L := by exact_mod_cast L0
    rw [Rk, ht] at e
    have c' : (0 : ℝ) < Q := by exact_mod_cast Q0
    have t' : (0 : ℝ) < t := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => by simp [h] at ht; omega
    have : (N * t : ℝ) = 3 := by rw [← e]; push_cast; field_simp
    exact_mod_cast this
  rcases (Nat.dvd_prime Nat.prime_three).mp ⟨t, hNt.symm⟩ with rfl | rfl
  · simpa using hQ4.trans (by simpa using le_of_div_le (a_pos k) Q0 (g.curtiss (by omega)) e)
  · -- no entry but the last two is divisible by 3
    have only : ∀ i j, i < k → j < k → i ≠ j → 3 ∣ d i → ¬ 3 ∣ d j := fun i j hi hj hij h1 h2 => by
      have := is2 3 Nat.prime_three i j hi hj hij h1 h2; omega
    have no3 : ∀ i < k, ¬ 3 ∣ d i := by
      intro i hi h3
      refine mod_lemma Nat.prime_three hQ1 es (h3.trans (hQ1 i hi)) dvd_rfl hi
        (fun j hj hji => only i j hi hj hji.symm h3) fun h => ?_
      refine not_dvd_prod_div Nat.prime_three hi (g.pos i (by omega))
        (fun j hj hji => only i j hi hj hji.symm h3) (h.trans ?_)
      rw [hQ3, Nat.mul_div_right_comm (hQ1 i hi)]
      exact Dvd.intro u rfl
    have h0 : 2 ≤ d 0 := by
      have := g.pos 0 (by omega)
      by_contra h
      have h0 : d 0 = 1 := by omega
      have := g.R_pos (j := 1) (by omega)
      simp [R, h0] at this
    have h1 : 5 ≤ d 1 := by
      by_contra h
      have m0 := g.mono 0 (by omega)
      have n0 := no3 0 (by omega); have n1 := no3 1 (by omega)
      simp only [zero_add] at m0
      have : d 1 = 2 ∨ d 1 = 4 := by omega
      rcases this with h2 | h4
      · have := g.R_pos (j := 2) (by omega)
        simp only [R, sum_range_succ, sum_range_zero, h2, show d 0 = 2 by omega] at this
        norm_num at this
      · have h5 : 2 ∣ d k := by
          have : 2 * 2 ∣ 2 * d k := by rw [hx]; have := hL 1 (by omega); rwa [h4] at this
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
        exact two 2 Nat.prime_two 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) h5
    by_cases h4 : 4 ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have h := g.R_ge_five h0 h1 (m := m) (by omega)
      rw [show 4 + m = m + 4 by ring] at h
      exact hQ4.trans ((le_of_div_le (ext_pos (by norm_num) _) Q0 h e).trans (ext510_le m))
    · have b0 : (1 / d 0 : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h0)
      have b1 : (1 / d 1 : ℝ) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)
      have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · -- n = 4: `d 0 = 2`, `d 1 = 5`
        have e0 := g.entry_le (j := 0) (by omega)
        have e1 := g.entry_le (j := 1) (by omega)
        have nx := g.next_le (j := 1) (by omega)
        subst hk
        simp [a, ext] at e0 e1
        have n0 := no3 0 (by omega); have n1 := no3 1 (by omega)
        have h15 : d 1 = 5 := by omega
        have : d 0 = 2 ∨ d 0 = 4 := by omega
        simp only [prod_range_succ, prod_range_zero, one_mul, h15] at hc
        rcases this with h | h
        · rw [h] at hc; have : a 2 = 6 := rfl; omega
        · simp only [R, sum_range_one, h, h15] at nx; norm_num at nx
      · -- n = 5
        have b2 : (1 / d 2 : ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num)
            (by exact_mod_cast h1.trans (g.mono 1 (by omega)))
        have h : (1 : ℝ) / (10 : ℕ) ≤ R d 3 := by
          simp only [R, sum_range_succ, sum_range_zero, zero_add]; norm_num at *; linarith
        have := le_of_div_le (by norm_num) Q0 h e
        have a3 : a 3 = 42 := rfl
        omega

/-- **The arithmetic core**, sum of reciprocals 1. -/
theorem core (g : Good n d) (hn : 4 ≤ n) (F : NoFour n d) {L c : ℕ} (hL : ∀ i < n, d i ∣ L)
    (hL0 : 0 < L) (hc : c * L ^ 2 = ∏ i ∈ range n, d i) : c ≤ a (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have T := g.prod_le hn
  rw [Nat.add_sub_cancel] at T ⊢
  obtain ⟨e, he⟩ := hL k (by omega)
  obtain ⟨f, hf⟩ := hL (k + 1) (by omega)
  have x0 := g.pos k (by omega)
  have y0 := g.pos (k + 1) (by omega)
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
  have f0 : 0 < f := Nat.pos_of_ne_zero fun h => by simp [h] at hf; omega
  have hfe : f ≤ e := by
    have h1 := g.mono k (by omega)
    have : d k * f ≤ d k * e := by rw [← he, hf]; exact Nat.mul_le_mul_right _ h1
    exact Nat.le_of_mul_le_mul_left this x0
  have key : c * (e * f) = ∏ i ∈ range k, d i := by
    rw [show k + 2 = k + 1 + 1 by ring, prod_range_succ, prod_range_succ] at hc
    have : c * (e * f) * (d k * d (k + 1)) = (∏ i ∈ range k, d i) * (d k * d (k + 1)) := by
      rw [← mul_assoc (∏ i ∈ range k, d i), ← hc]
      calc c * (e * f) * (d k * d (k + 1)) = c * ((d k * e) * (d (k + 1) * f)) := by ring
        _ = c * L ^ 2 := by rw [← he, ← hf]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos x0 y0) this
  by_cases h3 : 3 ≤ e * f
  · have := Nat.mul_le_mul_left c h3
    omega
  · have hf1 : f = 1 := by
      by_contra h
      have : 2 * 2 ≤ e * f := Nat.mul_le_mul (by omega) (by omega)
      omega
    subst hf1
    have : e = 1 ∨ e = 2 := by omega
    rcases this with rfl | rfl
    · exact core_one g rfl (by omega) F hL (by omega) (by omega) (by omega)
    · exact core_two g rfl (by omega) F hL (by omega) (by omega) (by omega)

/-- The arithmetic core for any integer sum of reciprocals. -/
theorem core_general {D : ℕ} (hD : 0 < D) (pos : ∀ i < n, 0 < d i)
    (mono : ∀ i, i + 1 < n → d i ≤ d (i + 1)) (sum : ∑ i ∈ range n, (1 / d i : ℝ) = D)
    (hn : 4 ≤ n) (F : NoFour n d) {L c : ℕ} (hL : ∀ i < n, d i ∣ L)
    (hL0 : 0 < L) (hc : c * L ^ 2 = ∏ i ∈ range n, d i) : c ≤ a (n - 2) := by
  by_cases h1 : D = 1
  · exact core ⟨pos, mono, by rw [sum, h1]; simp⟩ hn F hL hL0 hc
  have D' : (0 : ℝ) < D := by exact_mod_cast hD
  have g : Good n fun i => D * d i := ⟨fun i hi => Nat.mul_pos hD (pos i hi),
    fun i hi => Nat.mul_le_mul_left _ (mono i hi), by
      have : ∀ i, (1 / ((D * d i : ℕ) : ℝ)) = 1 / D * (1 / d i) := fun i => by
        push_cast; rw [div_mul_div_comm, one_mul]
      simp only [this, ← mul_sum, sum]; field_simp⟩
  have T := g.prod_le hn
  rw [prod_mul_distrib, prod_const, card_range] at T
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at T ⊢
  have h4 : 4 ≤ D ^ k := calc
    4 = 2 ^ 2 := rfl
    _ ≤ D ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ D ^ k := Nat.pow_le_pow_right hD (by omega)
  have hcT : c ≤ ∏ i ∈ range k, d i := by
    rw [show k + 2 = k + 1 + 1 by ring, prod_range_succ, prod_range_succ, mul_assoc] at hc
    have h5 : d k * d (k + 1) ≤ L ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (Nat.le_of_dvd hL0 (hL k (by omega)))
        (Nat.le_of_dvd hL0 (hL (k + 1) (by omega)))
    have : c * L ^ 2 ≤ (∏ i ∈ range k, d i) * L ^ 2 := hc ▸ Nat.mul_le_mul_left _ h5
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have := Nat.mul_le_mul h4 hcT
  have h2 : a 2 ≤ a k := a_mono (by omega)
  have : a 2 = 6 := rfl
  omega

end StarCritical
