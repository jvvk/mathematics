import Mathlib

/-!
# Breaking a stick evenly: the greedy assumption is not needed

Brethouwer, Buijsrogge and Fokkink (arXiv:2610.05067v2, Theorem 8) proved that the De Bruijn–Erdős–Toulmin
(BET) sequence is the only *eventually greedy* stick-breaking sequence with
`n M_n < 1/log 2`, `n m_n > 1/(2 log 2)` and `M_n/m_n < 2` for all `n`, and asked whether "eventually greedy"
can be dropped. It can: the two size bounds alone force the greedy splitting tree from the first break.

The process is recorded by stick lengths, which is the paper's notion of sameness ("sequences are identified if they
produce the same stick lengths at every step"). Sticks are elements of a type `S`; `live n` is the set of sticks
after `n` points (`n ≥ 1`); when point `n + 1` arrives, the stick `brk n` is replaced by two new sticks `left n` and
`right n`, whose lengths add up to the length of `brk n`.

We work with any constant `c > 0` in place of `1/log 2`; the hypotheses are, for every `n ≥ 1` and every live stick
`s`, `n * len s < c` (so `n M_n < c`) and `c/2 < n * len s` (so `n m_n > c/2`). The ratio bound
`M_n/m_n < 2` follows from these two and is not assumed.

Main results:
* `brk_len_lt_of_mem`: the broken stick is the unique longest (the paper's Lemma 7);
* `live_eq_image`: after `N` points the live sticks are exactly `brk N, …, brk (2N-1)` (the new counting step);
* `children`: the pieces of `brk N` are `brk (2N)` and `brk (2N+1)` (the greedy tree);
* `brk_len_eq`: `len (brk n) = c * log ((n+1)/n)` (Theorem 8's squeeze);
* `bet_unique`: with `c = 1/log 2`, the live lengths after `n` points are `log₂((i+1)/i)` for `n ≤ i < 2n`.
-/

namespace StickBreakingGreedy

open Finset Real

/-- A stick-breaking process recorded by its sticks and their lengths. -/
structure Process (S : Type*) [DecidableEq S] where
  /-- length of each stick -/
  len : S → ℝ
  /-- the sticks present after `n` points -/
  live : ℕ → Finset S
  /-- the stick broken when point `n + 1` arrives -/
  brk : ℕ → S
  /-- its two pieces -/
  left : ℕ → S
  right : ℕ → S
  card_live_one : (live 1).card = 1
  brk_mem : ∀ n, 1 ≤ n → brk n ∈ live n
  left_ne_right : ∀ n, left n ≠ right n
  /-- the pieces are new sticks: not present at any earlier time -/
  left_fresh : ∀ n m, m ≤ n → left n ∉ live m
  right_fresh : ∀ n m, m ≤ n → right n ∉ live m
  step : ∀ n, 1 ≤ n → live (n + 1) = insert (left n) (insert (right n) ((live n).erase (brk n)))
  split : ∀ n, len (left n) + len (right n) = len (brk n)

variable {S : Type*} [DecidableEq S] (P : Process S) (c : ℝ)

/-- The two size bounds, for every `n ≥ 1` and every stick present after `n` points. -/
structure Bounds : Prop where
  c_pos : 0 < c
  upper : ∀ n, 1 ≤ n → ∀ s ∈ P.live n, (n : ℝ) * P.len s < c
  lower : ∀ n, 1 ≤ n → ∀ s ∈ P.live n, c / 2 < (n : ℝ) * P.len s

namespace Process

variable {P}

lemma card_live : ∀ n, 1 ≤ n → (P.live n).card = n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact P.card_live_one
  | succ n hn ih =>
    rw [P.step n hn]
    have hl : P.left n ∉ insert (P.right n) ((P.live n).erase (P.brk n)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨P.left_ne_right n, fun h => P.left_fresh n n le_rfl h.2⟩
    have hr : P.right n ∉ (P.live n).erase (P.brk n) := fun h =>
      P.right_fresh n n le_rfl (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hr,
      Finset.card_erase_of_mem (P.brk_mem n hn), ih]
    omega

lemma left_mem (n : ℕ) (hn : 1 ≤ n) : P.left n ∈ P.live (n + 1) := by
  rw [P.step n hn]; exact Finset.mem_insert_self _ _

lemma right_mem (n : ℕ) (hn : 1 ≤ n) : P.right n ∈ P.live (n + 1) := by
  rw [P.step n hn]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- A stick that is not broken at step `n` survives to time `n + 1`. -/
lemma mem_succ_of_ne {n : ℕ} (hn : 1 ≤ n) {s : S} (hs : s ∈ P.live n) (h : s ≠ P.brk n) :
    s ∈ P.live (n + 1) := by
  rw [P.step n hn]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hs⟩))

/-- Once broken, a stick never comes back. -/
lemma brk_not_mem_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) : P.brk n ∉ P.live m := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [P.step n hn]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨fun h => P.left_fresh n n le_rfl (h ▸ P.brk_mem n hn),
      fun h => P.right_fresh n n le_rfl (h ▸ P.brk_mem n hn), fun h => h.1 rfl⟩
  | succ m hm ih =>
    rw [P.step m (by omega)]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨fun h => P.left_fresh m n (by omega) (h ▸ P.brk_mem n hn),
      fun h => P.right_fresh m n (by omega) (h ▸ P.brk_mem n hn), fun h => ih h.2⟩

lemma brk_injective_on {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : P.brk n = P.brk m) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd (h ▸ P.brk_mem m hm) (P.brk_not_mem_of_lt hn hlt)
  · exact heq
  · exact absurd (h ▸ P.brk_mem n hn) (P.brk_not_mem_of_lt hm hgt)

end Process

variable {P c}

/-- Every stick present has positive length. -/
lemma len_pos (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) {s : S} (hs : s ∈ P.live n) : 0 < P.len s := by
  have h := hB.lower n hn s hs
  have hc := hB.c_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle
  push Not at hle
  have : (n : ℝ) * P.len s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le hle
  linarith

/-- **Lemma 7 of the paper.** The stick broken at step `n + 1` is strictly longer than every other stick then
present. (Only the two size bounds are used.) -/
theorem brk_len_lt_of_mem (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) {s : S} (hs : s ∈ P.live n)
    (hne : s ≠ P.brk n) : P.len s < P.len (P.brk n) := by
  by_contra hle
  push Not at hle
  have hs' := P.mem_succ_of_ne hn hs hne
  have hup := hB.upper (n + 1) (by omega) s hs'
  -- one of the two pieces has length at most half of the broken stick
  have hsplit := P.split n
  have key : ∃ p ∈ P.live (n + 1), P.len p ≤ P.len (P.brk n) / 2 := by
    by_cases h : P.len (P.left n) ≤ P.len (P.brk n) / 2
    · exact ⟨_, P.left_mem n hn, h⟩
    · exact ⟨_, P.right_mem n hn, by linarith⟩
  obtain ⟨p, hp, hplen⟩ := key
  have hlow := hB.lower (n + 1) (by omega) p hp
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have : ((n + 1 : ℕ) : ℝ) * P.len p ≤ ((n + 1 : ℕ) : ℝ) * P.len s / 2 := by
    have := mul_le_mul_of_nonneg_left (hplen.trans (by linarith : P.len (P.brk n) / 2 ≤ P.len s / 2)) hn1.le
    linarith
  linarith

/-- Upper and lower bounds on the length of the `n`-th broken stick: `c/(n+1) < ℓₙ < c/n`. -/
theorem brk_len_bounds (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) :
    c / ((n : ℝ) + 1) < P.len (P.brk n) ∧ P.len (P.brk n) < c / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have hl := hB.lower (n + 1) (by omega) _ (P.left_mem n hn)
    have hr := hB.lower (n + 1) (by omega) _ (P.right_mem n hn)
    have hsplit := P.split n
    push_cast at hl hr
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · have h := hB.upper n hn _ (P.brk_mem n hn)
    rw [lt_div_iff₀ hn']
    linarith

/-- Every stick present after `N` points is broken at some later step `i ≥ N`. -/
theorem exists_brk_eq (hB : Bounds P c) {N : ℕ} (hN : 1 ≤ N) {s : S} (hs : s ∈ P.live N) :
    ∃ i, N ≤ i ∧ P.brk i = s := by
  by_contra hcon
  push Not at hcon
  -- then `s` is present at every later time
  have hall : ∀ m, N ≤ m → s ∈ P.live m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hs
    | succ m hm ih => exact P.mem_succ_of_ne (by omega) ih (fun h => hcon m hm h.symm)
  have hpos := len_pos hB hN hs
  -- but `m * len s < c` for all `m`, which fails for large `m`
  obtain ⟨m, hm⟩ := exists_nat_gt (c / P.len s)
  have hmN : N ≤ max m N := le_max_right _ _
  have h := hB.upper (max m N) (by omega) s (hall _ hmN)
  have : c / P.len s < (max m N : ℕ) := by
    calc c / P.len s < m := hm
      _ ≤ (max m N : ℕ) := by exact_mod_cast le_max_left _ _
  rw [div_lt_iff₀ hpos] at this
  linarith

/-- **The counting step, part 1.** A stick present after `N` points is `brk i` with `N ≤ i < 2N`. -/
theorem index_window (hB : Bounds P c) {N : ℕ} (hN : 1 ≤ N) {s : S} (hs : s ∈ P.live N) :
    ∃ i, N ≤ i ∧ i < 2 * N ∧ P.brk i = s := by
  obtain ⟨i, hNi, rfl⟩ := exists_brk_eq hB hN hs
  refine ⟨i, hNi, ?_, rfl⟩
  have hpos := len_pos hB hN hs
  have hup := hB.upper i (by omega) _ (P.brk_mem i (by omega))
  have hlow := hB.lower N hN _ hs
  -- `i * ℓ < c < 2N * ℓ`
  have : (i : ℝ) * P.len (P.brk i) < (2 * N : ℕ) * P.len (P.brk i) := by
    push_cast; linarith
  have := lt_of_mul_lt_mul_right this hpos.le
  exact_mod_cast this

/-- **The counting step.** After `N` points the sticks present are exactly `brk N, …, brk (2N-1)`. -/
theorem live_eq_image (hB : Bounds P c) {N : ℕ} (hN : 1 ≤ N) :
    P.live N = (Finset.Ico N (2 * N)).image P.brk := by
  have hsub : P.live N ⊆ (Finset.Ico N (2 * N)).image P.brk := by
    intro s hs
    obtain ⟨i, h1, h2, rfl⟩ := index_window hB hN hs
    exact Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨h1, h2⟩, rfl⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [P.card_live N hN]
  calc ((Finset.Ico N (2 * N)).image P.brk).card ≤ (Finset.Ico N (2 * N)).card := Finset.card_image_le
    _ = N := by simp; omega

/-- **The greedy tree.** The two pieces of `brk N` are `brk (2N)` and `brk (2N+1)`. -/
theorem children (hB : Bounds P c) {N : ℕ} (hN : 1 ≤ N) :
    ({P.left N, P.right N} : Finset S) = {P.brk (2 * N), P.brk (2 * N + 1)} := by
  have hnext := live_eq_image hB (N := N + 1) (by omega)
  have hnow := live_eq_image hB hN
  -- each piece is `brk i` for some `i ∈ {2N, 2N+1}`
  have piece : ∀ p, p ∈ P.live (N + 1) → p ∉ P.live N → p = P.brk (2 * N) ∨ p = P.brk (2 * N + 1) := by
    intro p hp hpn
    rw [hnext] at hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at hi
    have : ¬ (N ≤ i ∧ i < 2 * N) := fun h => hpn (hnow ▸ Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 h, rfl⟩)
    have : i = 2 * N ∨ i = 2 * N + 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hl := piece _ (P.left_mem N hN) (P.left_fresh N N le_rfl)
  have hr := piece _ (P.right_mem N hN) (P.right_fresh N N le_rfl)
  have hne := P.left_ne_right N
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact absurd (hl.trans hr.symm) hne
  · rw [hl, hr]
  · rw [hl, hr, Finset.pair_comm]
  · exact absurd (hl.trans hr.symm) hne

/-- The broken lengths satisfy the greedy recurrence `ℓₙ = ℓ₂ₙ + ℓ₂ₙ₊₁`. -/
theorem brk_len_rec (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) :
    P.len (P.brk n) = P.len (P.brk (2 * n)) + P.len (P.brk (2 * n + 1)) := by
  have h := children hB hn
  have hne := P.left_ne_right n
  rw [← P.split n]
  have hl : P.left n ∈ ({P.brk (2 * n), P.brk (2 * n + 1)} : Finset S) := h ▸ Finset.mem_insert_self _ _
  have hr : P.right n ∈ ({P.brk (2 * n), P.brk (2 * n + 1)} : Finset S) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact absurd (hl.trans hr.symm) hne
  · rw [hl, hr]
  · rw [hl, hr, add_comm]
  · exact absurd (hl.trans hr.symm) hne

/-! ## The squeeze (Theorem 8 of the paper), for any sequence with the recurrence and the bounds -/

section Squeeze

variable {ℓ : ℕ → ℝ}

lemma sum_range_two_mul (f : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q), f j = ∑ i ∈ Finset.range q, (f (2 * i) + f (2 * i + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- Descendants `k` generations down: `ℓₙ = Σ_{j < 2^k} ℓ(2^k n + j)`. -/
lemma sum_descendants (hrec : ∀ n, 1 ≤ n → ℓ n = ℓ (2 * n) + ℓ (2 * n + 1)) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    ℓ n = ∑ j ∈ Finset.range (2 ^ k), ℓ (2 ^ k * n + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, mul_comm (2 ^ k) 2, sum_range_two_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrec (2 ^ k * n + i) (by have := Nat.one_le_two_pow (n := k); nlinarith)]
    congr 1 <;> ring_nf

lemma log_succ_div_le (m : ℝ) (hm : 0 < m) : Real.log ((m + 1) / m) ≤ 1 / m := by
  have := Real.log_le_sub_one_of_pos (show 0 < (m + 1) / m by positivity)
  rw [show (m + 1) / m - 1 = 1 / m by field_simp; ring] at this
  exact this

lemma le_log_succ_div (m : ℝ) (hm : 0 < m) : 1 / (m + 1) ≤ Real.log ((m + 1) / m) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < (m + 1) / m by positivity)
  rw [show 1 - ((m + 1) / m)⁻¹ = 1 / (m + 1) by field_simp; ring] at h
  exact h

lemma log_step (M : ℝ) (hM : 0 < M) (q : ℝ) (hq : 0 ≤ q) :
    Real.log ((M + q + 1) / M) = Real.log ((M + q) / M) + Real.log ((M + q + 1) / (M + q)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- `Σ_{j<q} 1/(M+j) ≤ 1/M + log((M+q)/M) - 1/(M+q)`. -/
lemma sum_inv_le (M : ℝ) (hM : 0 < M) (q : ℕ) :
    ∑ j ∈ Finset.range q, 1 / (M + j) ≤ 1 / M + Real.log ((M + q) / M) - 1 / (M + q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℝ) ≤ q := by positivity
    have hstep := le_log_succ_div (M + q) (by positivity)
    have hl := log_step M hM q hq
    push_cast
    rw [show M + ((q : ℝ) + 1) = M + q + 1 by ring, hl]
    linarith

/-- `Σ_{j<q} 1/(M+j+1) ≥ log((M+q)/M) - 1/M + 1/(M+q)`. -/
lemma le_sum_inv (M : ℝ) (hM : 0 < M) (q : ℕ) :
    Real.log ((M + q) / M) - 1 / M + 1 / (M + q) ≤ ∑ j ∈ Finset.range q, 1 / (M + j + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hq : (0 : ℝ) ≤ q := by positivity
    have hstep := log_succ_div_le (M + q) (by positivity)
    have hl := log_step M hM q hq
    push_cast
    rw [show M + ((q : ℝ) + 1) = M + q + 1 by ring, hl]
    linarith

/-- If `ℓₙ = ℓ₂ₙ + ℓ₂ₙ₊₁` and `c/(n+1) < ℓₙ < c/n` for all `n ≥ 1`,
then `ℓₙ = c log((n+1)/n)`. -/
theorem eq_of_rec_bounds {c : ℝ} (hc : 0 < c) (hrec : ∀ n, 1 ≤ n → ℓ n = ℓ (2 * n) + ℓ (2 * n + 1))
    (hb : ∀ n : ℕ, 1 ≤ n → c / ((n : ℝ) + 1) < ℓ n ∧ ℓ n < c / n) {n : ℕ} (hn : 1 ≤ n) :
    ℓ n = c * Real.log (((n : ℝ) + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log (((n : ℝ) + 1) / n)
  -- for every `k`, `|ℓₙ - c L| ≤ c / (2^k n)`
  have key : ∀ k : ℕ, |ℓ n - c * L| ≤ c / ((2 : ℝ) ^ k * n) := by
    intro k
    have hqpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set M : ℝ := (2 : ℝ) ^ k * n with hMdef
    have hM : 0 < M := by positivity
    have hMq : (M + ((2 ^ k : ℕ) : ℝ)) / M = ((n : ℝ) + 1) / n := by
      rw [hMdef]; push_cast; field_simp
    have hdesc := sum_descendants hrec hn k
    have hidx : ∀ j : ℕ, ((2 ^ k * n + j : ℕ) : ℝ) = M + j := by intro j; rw [hMdef]; push_cast; ring
    have hne : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
    have hup : ℓ n < ∑ j ∈ Finset.range (2 ^ k), c * (1 / (M + j)) := by
      rw [hdesc]
      apply Finset.sum_lt_sum_of_nonempty hne
      intro j _
      have := (hb (2 ^ k * n + j) (by nlinarith)).2
      rw [hidx] at this
      rwa [mul_one_div]
    have hlo : ∑ j ∈ Finset.range (2 ^ k), c * (1 / (M + j + 1)) < ℓ n := by
      rw [hdesc]
      apply Finset.sum_lt_sum_of_nonempty hne
      intro j _
      have := (hb (2 ^ k * n + j) (by nlinarith)).1
      rw [hidx] at this
      rwa [mul_one_div]
    rw [← Finset.mul_sum] at hup hlo
    have hU := sum_inv_le M hM (2 ^ k)
    have hL := le_sum_inv M hM (2 ^ k)
    rw [hMq] at hU hL
    have hMq' : 0 < M + ((2 ^ k : ℕ) : ℝ) := by positivity
    have h1 : 0 ≤ 1 / (M + ((2 ^ k : ℕ) : ℝ)) := by positivity
    have hcM : c / ((2 : ℝ) ^ k * n) = c * (1 / M) := by rw [hMdef]; ring
    rw [hcM, abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hL hc.le]
    · nlinarith [mul_le_mul_of_nonneg_left hU hc.le]
  -- so the difference is zero
  by_contra hne
  have hd : 0 < |ℓ n - c * L| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < |ℓ n - c * L| * n / c by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hk' : c / ((2 : ℝ) ^ k * n) < |ℓ n - c * L| := by
    rw [div_lt_iff₀ (by positivity)]
    rw [lt_div_iff₀ hc, one_div_pow] at hk
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2] at hk
    nlinarith
  linarith [key k]

end Squeeze

/-! ## The conclusion -/

/-- **The lengths.** Under the two size bounds, the `n`-th broken stick has length `c log((n+1)/n)`. -/
theorem brk_len_eq (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) :
    P.len (P.brk n) = c * Real.log (((n : ℝ) + 1) / n) :=
  eq_of_rec_bounds hB.c_pos (fun _ hm => brk_len_rec hB hm) (fun _ hm => brk_len_bounds hB hm) hn

/-- **Uniqueness of BET (Theorem 1 of the note).** If `n M_n < 1/log 2` and `n m_n > 1/(2 log 2)` for every
`n ≥ 1`, then after every `n ≥ 1` points the multiset of stick lengths is `{log₂((i+1)/i) : n ≤ i < 2n}`, the
BET lengths. No greedy assumption is made, and the ratio bound is not needed. -/
theorem bet_unique (hB : Bounds P (1 / Real.log 2)) {n : ℕ} (hn : 1 ≤ n) :
    (P.live n).val.map P.len =
      (Finset.Ico n (2 * n)).val.map (fun i : ℕ => Real.logb 2 (((i : ℝ) + 1) / i)) := by
  rw [live_eq_image hB hn, Finset.image_val_of_injOn, Multiset.map_map]
  · refine Multiset.map_congr rfl fun i hi => ?_
    have hi' : n ≤ i := (Finset.mem_Ico.1 (by simpa using hi)).1
    simp only [Function.comp_apply]
    rw [brk_len_eq hB (by omega), Real.logb]
    ring
  · intro a ha b hb h
    exact P.brk_injective_on (by have := (Finset.mem_Ico.1 ha).1; omega)
      (by have := (Finset.mem_Ico.1 hb).1; omega) h

/-- The ratio bound of the paper follows from the two size bounds. -/
theorem ratio_lt_two (hB : Bounds P c) {n : ℕ} (hn : 1 ≤ n) {s t : S} (hs : s ∈ P.live n)
    (ht : t ∈ P.live n) : P.len s < 2 * P.len t := by
  have h1 := hB.upper n hn s hs
  have h2 := hB.lower n hn t ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra h
  push Not at h
  nlinarith

end StickBreakingGreedy
