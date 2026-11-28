import LeanProofs.Slit236.Shuffle

/-!
# Stanley's Problems 236–237: the stopping-time count of Lemma 5

The note reads a word of length `2r` in two letters until one letter has occurred `r` times. That happens at a unique
time `2r - k` with `1 ≤ k ≤ r`: the word is `p ++ b :: s` where `p` has `r - 1` letters `b` and at most `r - 1` of the
other letter (`stop_unique`, `stop_exists`). There are `2` choices of `b` and `C(2r-k-1, r-1)` of `p`. If the word is
arbitrary the last `k` letters are free; if it has `r` of each letter they are forced. With `j = r - k` and
`r = s + 1`:

* **`stop_free`**: `∑_{j ≤ s} 2^(s+2-j) C(s+j, s) = 4^(s+1)`;
* **`stop_balanced`**: `∑_{j ≤ s} 2 C(s+j, s) = C(2s+2, s+1)`.

These are the statements of `free_stop` and `balanced_stop`, now proved by the note's bijection.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

lemma count_add_count_not (b : Bool) (l : List Bool) : l.count b + l.count (!b) = l.length := by
  rw [add_comm]; exact List.count_not_add_count l b

/-- Words with `j` letters `b`. -/
lemma card_count (b : Bool) (h : ℕ) : ∀ j : ℕ,
    ((AW Bool h).filter fun c => c.count b = j).card = h.choose j := by
  induction h with
  | zero => intro j; rcases j with _ | j <;> simp [AW, listsOver, Finset.filter_singleton]
  | succ h ih =>
    intro j
    rw [Finset.card_filter, sum_AW_succ, Fintype.sum_bool, ← Finset.card_filter, ← Finset.card_filter]
    simp only [List.count_cons, beq_iff_eq]
    cases b
    · simp only [Bool.true_eq_false, ite_false, add_zero, ite_true]
      rw [ih]
      rcases j with _ | j
      · simp [ih]
      · simp only [add_left_inj]; rw [ih, Nat.choose_succ_succ, add_comm]
    · simp only [Bool.false_eq_true, ite_false, add_zero, ite_true]
      rw [ih]
      rcases j with _ | j
      · simp [ih]
      · simp only [add_left_inj]; rw [ih, Nat.choose_succ_succ]

lemma card_AW_nat (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) : (AW X n).card = Fintype.card X ^ n := by
  induction n with
  | zero => rw [Finset.card_eq_sum_ones, sum_AW_zero]; simp
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, sum_AW_succ, Finset.sum_congr rfl fun x _ => (Finset.card_eq_sum_ones _).symm,
      Finset.sum_const, Finset.card_univ, ih, smul_eq_mul, pow_succ, mul_comm]

/-- The prefix before the stopping time: `r - 1` letters `b`, at most `r - 1` of the other. -/
def Stop (r : ℕ) (b : Bool) (p : List Bool) : Prop := p.count b = r - 1 ∧ p.count (!b) ≤ r - 1

lemma count_take_le (b : Bool) (n : ℕ) (l : List Bool) : (l.take n).count b ≤ l.count b :=
  (List.take_sublist n l).count_le b

/-- **The stopping time is unique.** -/
lemma stop_unique {r : ℕ} (hr : 1 ≤ r) {b b' : Bool} {p p' s s' : List Bool} (hp : Stop r b p) (hp' : Stop r b' p')
    (e : p ++ b :: s = p' ++ b' :: s') : p = p' ∧ b = b' ∧ s = s' := by
  have key : ∀ {b b' : Bool} {p p' s s' : List Bool}, Stop r b p → Stop r b' p' → p ++ b :: s = p' ++ b' :: s' →
      ¬ p.length < p'.length := by
    intro b b' p p' s s' hp hp' e hlt
    have h1 : (p ++ b :: s).take (p.length + 1) = p ++ [b] := by
      rw [List.take_append, List.take_of_length_le (by omega), show p.length + 1 - p.length = 1 by omega]; simp
    have h2 : (p' ++ b' :: s').take (p.length + 1) = p'.take (p.length + 1) := by
      rw [List.take_append, show p.length + 1 - p'.length = 0 by omega, List.take_zero, List.append_nil]
    rw [e, h2] at h1
    have hc := count_take_le b (p.length + 1) p'
    rw [h1, List.count_append, hp.1] at hc
    simp only [List.count_singleton_self] at hc
    have hb : p'.count b ≤ r - 1 := by
      by_cases hbb : b' = b
      · rw [← hbb]; exact hp'.1.le
      · have : b = !b' := by cases b <;> cases b' <;> simp_all
        rw [this]; exact hp'.2
    omega
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  obtain ⟨h1, h2⟩ := List.append_inj e hl
  simp only [List.cons.injEq] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- **Every word of length `2r` stops.** -/
lemma stop_exists {r : ℕ} (hr : 1 ≤ r) {w : List Bool} (hw : w.length = 2 * r) :
    ∃ p b s, Stop r b p ∧ w = p ++ b :: s := by
  classical
  have hex : ∃ t, r ≤ (w.take t).count true ∨ r ≤ (w.take t).count false := by
    refine ⟨w.length, ?_⟩
    rw [List.take_length]
    have := count_add_count_not true w; simp only [Bool.not_true] at this; omega
  set t := Nat.find hex
  have hspec : r ≤ (w.take t).count true ∨ r ≤ (w.take t).count false := Nat.find_spec hex
  have hmin : ∀ j < t, (w.take j).count true < r ∧ (w.take j).count false < r := by
    intro j hj
    have := Nat.find_min hex hj
    rw [not_or, not_le, not_le] at this; exact this
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at hspec; simp at hspec; omega
  obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hu' := hmin u (by omega)
  have hlen : u < w.length := by
    by_contra hc
    rw [hu, List.take_of_length_le (by omega)] at hspec
    rw [List.take_of_length_le (by omega)] at hu'
    omega
  have hx : w = w.take u ++ w[u] :: w.drop (u + 1) := by
    rw [← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have htake : w.take (u + 1) = w.take u ++ [w[u]] := by
    rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some]
  rw [hu, htake] at hspec
  refine ⟨w.take u, w[u], w.drop (u + 1), ?_, hx⟩
  cases hb : w[u]
  · rw [hb] at hspec
    simp [List.count_append] at hspec
    refine ⟨by omega, by simp only [Bool.not_false]; omega⟩
  · rw [hb] at hspec
    simp [List.count_append] at hspec
    refine ⟨by omega, by simp only [Bool.not_true]; omega⟩

/-! ### Counting -/

section Count

variable (r : ℕ)

/-- The stopping data `⟨(j, b), p⟩`: `j = r - k`, the letter `b`, the prefix `p` of length `r - 1 + j`. -/
def stopData : Finset (Σ _ : ℕ × Bool, List Bool) :=
  (range r ×ˢ (univ : Finset Bool)).sigma fun jb => (AW Bool (r - 1 + jb.1)).filter fun p => p.count jb.2 = r - 1

lemma mem_stopData {j : ℕ} {b : Bool} {p : List Bool} :
    (⟨(j, b), p⟩ : Σ _ : ℕ × Bool, List Bool) ∈ stopData r ↔ j < r ∧ p.length = r - 1 + j ∧ p.count b = r - 1 := by
  simp [stopData, mem_AW]

lemma card_stopData : (stopData r).card = ∑ j ∈ range r, 2 * (r - 1 + j).choose (r - 1) := by
  rw [stopData, Finset.card_sigma, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [card_count]; ring

lemma stop_of_mem {r j : ℕ} {b : Bool} {p : List Bool} (hx : (⟨(j, b), p⟩ : Σ _ : ℕ × Bool, List Bool) ∈ stopData r) :
    Stop r b p := by
  rw [mem_stopData] at hx
  refine ⟨hx.2.2, ?_⟩
  have := count_add_count_not b p; omega

end Count

/-- **Free words**: `∑_{j ≤ s} 2^(s+2-j) C(s+j, s) = 4^(s+1)`, by the stopping time. -/
theorem stop_free (s : ℕ) :
    ∑ j ∈ range (s + 1), 2 ^ (s + 2 - j) * (s + j).choose s = 4 ^ (s + 1) := by
  classical
  set r := s + 1 with hrdef
  have hr : 1 ≤ r := by omega
  set D := (stopData r).sigma fun x => AW Bool (r - x.1.1)
  have hcard : D.card = ∑ j ∈ range (s + 1), 2 ^ (s + 2 - j) * (s + j).choose s := by
    rw [Finset.card_sigma]
    simp only [card_AW_nat, Fintype.card_bool]
    rw [stopData, Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Fintype.sum_bool]
    simp only [Finset.sum_const, card_count, smul_eq_mul]
    rw [Finset.mem_range] at hj
    rw [show r - 1 = s by omega, show r - j = s + 1 - j by omega, show s + 2 - j = (s + 1 - j) + 1 by omega,
      pow_succ]
    ring
  have himage : D.image (fun y => y.1.2 ++ y.1.1.2 :: y.2) = AW Bool (2 * r) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_sigma, mem_AW, D]
    constructor
    · rintro ⟨⟨⟨⟨j, b⟩, p⟩, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_stopData] at hx
      simp only at ht ⊢
      simp only [List.length_append, List.length_cons, ht, hx.2.1]; omega
    · intro hw
      obtain ⟨p, b, t, hp, rfl⟩ := stop_exists hr hw
      have hc := count_add_count_not b p
      have h1 := hp.1
      have h2 := hp.2
      simp only [List.length_append, List.length_cons] at hw
      refine ⟨⟨⟨(p.count (!b), b), p⟩, t⟩, ⟨(mem_stopData r).2 ⟨(by omega : p.count (!b) < r),
        (by omega : p.length = r - 1 + p.count (!b)), hp.1⟩, (by omega : t.length = r - p.count (!b))⟩, rfl⟩
  have hinj : Set.InjOn (fun y : (Σ _ : (Σ _ : ℕ × Bool, List Bool), List Bool) => y.1.2 ++ y.1.1.2 :: y.2) D := by
    rintro ⟨⟨⟨j, b⟩, p⟩, t⟩ hy ⟨⟨⟨j', b'⟩, p'⟩, t'⟩ hy' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, D] at hy hy' e
    obtain ⟨h1, h2, h3⟩ := stop_unique hr (stop_of_mem hy.1) (stop_of_mem hy'.1) e
    subst h1 h2 h3
    have e1 := ((mem_stopData r).1 hy.1).2.1
    have e2 := ((mem_stopData r).1 hy'.1).2.1
    have : j = j' := by omega
    subst this; rfl
  rw [← hcard, ← Finset.card_image_of_injOn hinj, himage, card_AW_nat, Fintype.card_bool, pow_mul]; norm_num

/-- **Balanced words**: `∑_{j ≤ s} 2 C(s+j, s) = C(2s+2, s+1)`, by the stopping time. -/
theorem stop_balanced (s : ℕ) :
    ∑ j ∈ range (s + 1), 2 * (s + j).choose s = (2 * (s + 1)).choose (s + 1) := by
  classical
  set r := s + 1 with hrdef
  have hr : 1 ≤ r := by omega
  set g : (Σ _ : ℕ × Bool, List Bool) → List Bool := fun x => x.2 ++ x.1.2 :: List.replicate (r - x.1.1) (!x.1.2)
  have hcard : (stopData r).card = ∑ j ∈ range (s + 1), 2 * (s + j).choose s := by
    rw [card_stopData]; simp only [show r - 1 = s by omega]; rfl
  have himage : (stopData r).image g = (AW Bool (2 * r)).filter fun w => w.count true = r := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, mem_AW, g, Sigma.exists]
    constructor
    · rintro ⟨⟨j, b⟩, p, hx, rfl⟩
      rw [mem_stopData] at hx
      have hc := count_add_count_not b p
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_replicate]; omega, ?_⟩
      cases b
      · simp only [Bool.not_false] at hc
        simp [List.count_append, List.count_replicate]; omega
      · simp [List.count_append, List.count_replicate]; omega
    · rintro ⟨hw, hcount⟩
      obtain ⟨p, b, t, hp, rfl⟩ := stop_exists hr hw
      have hc := count_add_count_not b p
      have hall := count_add_count_not b (p ++ b :: t)
      simp only [List.length_append, List.length_cons] at hw hall
      have hbw : (p ++ b :: t).count b = r := by
        cases b
        · simp only [Bool.not_false] at hall; omega
        · exact hcount
      have htb : t.count b = 0 := by
        rw [List.count_append, List.count_cons_self, hp.1] at hbw; omega
      have ht : t = List.replicate t.length (!b) := by
        refine List.eq_replicate_iff.2 ⟨rfl, fun c hc => ?_⟩
        have : c ≠ b := fun h => by rw [h] at hc; exact (List.count_eq_zero.1 htb) hc
        cases b <;> cases c <;> simp_all
      have h1 := hp.1
      have h2 := hp.2
      refine ⟨(p.count (!b), b), p, (mem_stopData r).2 ⟨(by omega : p.count (!b) < r),
        (by omega : p.length = r - 1 + p.count (!b)), hp.1⟩, ?_⟩
      show p ++ b :: List.replicate (r - p.count (!b)) (!b) = p ++ b :: t
      rw [ht, show r - p.count (!b) = t.length by omega]
  have hinj : Set.InjOn g (stopData r) := by
    rintro ⟨⟨j, b⟩, p⟩ hy ⟨⟨j', b'⟩, p'⟩ hy' e
    simp only [Finset.mem_coe, g] at hy hy' e
    obtain ⟨h1, h2, -⟩ := stop_unique hr (stop_of_mem hy) (stop_of_mem hy') e
    subst h1 h2
    have e1 := ((mem_stopData r).1 hy).2.1
    have e2 := ((mem_stopData r).1 hy').2.1
    have : j = j' := by omega
    subst this; rfl
  rw [← hcard, ← Finset.card_image_of_injOn hinj, himage, card_count true]

end Slit236
