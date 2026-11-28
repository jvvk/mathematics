import Mathlib
import LeanProofs.Staircase.Reflection
import LeanProofs.Staircase.BridgeReflection
import LeanProofs.Staircase.BinomBounds
import LeanProofs.Staircase.TwoBarrier

/-!
# The walk conditioned to stay nonnegative, Lemma `lem:Q`(b) (CF3a)

Words are lists of steps (`true` = up). The chain `ℚ_v` of the paper has the telescoped path weight
`ℚ_v(w) = 2^{-k} (w_k + 1)/(v + 1)` on nonnegative words `w` of `k` steps from `v` (eq. `eq:Q-telescope`); we take
this as the definition (`qw`) and prove it is multiplicative under concatenation and has total mass one.

Lemma `lem:Q`(b): for even `v ≥ 0`, `ℚ_v(S_{2L} < y) ≤ (y + 1)/√(L + 1)`. As in the paper, the reduction
to `v = 0` is the induction `f_k(v + 2) ≤ f_k(v)` for `f_k(v) = ℚ_v(S_k < y)`, using only the one-step recursion. At `v = 0`, `ℚ_0(S_{2L} < y) ≤ (y + 1) 4^{-L} #{nonnegative words} = (y + 1) binom(2L, L) 4^{-L}`.
-/

open Finset Staircase.Reflection

namespace Staircase.QChain

/-! ## Nonnegative words -/

/-- The walk from `a` along `l` never goes below `0`. -/
def nnB : ℤ → List Bool → Bool
  | a, [] => decide (0 ≤ a)
  | a, b :: l => decide (0 ≤ a) && nnB (a + step b) l

lemma nnB_start {a : ℤ} {l : List Bool} (h : nnB a l = true) : 0 ≤ a := by
  cases l <;> simp_all [nnB]

lemma nnB_end {a : ℤ} {l : List Bool} (h : nnB a l = true) : 0 ≤ endpt a l := by
  induction l generalizing a with
  | nil => simpa [nnB, endpt] using h
  | cons b l ih => simp only [nnB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ih h.2

lemma endpt_append (a : ℤ) (l₁ l₂ : List Bool) : endpt a (l₁ ++ l₂) = endpt (endpt a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b l ih => exact ih _

lemma nnB_append (a : ℤ) (l₁ l₂ : List Bool) :
    nnB a (l₁ ++ l₂) = (nnB a l₁ && nnB (endpt a l₁) l₂) := by
  induction l₁ generalizing a with
  | nil =>
    simp only [List.nil_append, nnB, endpt]
    cases h : nnB a l₂
    · simp
    · simp [nnB_start h]
  | cons b l ih => simp only [List.cons_append, nnB, ih, endpt, Bool.and_assoc]

lemma endpt_le (a : ℤ) (l : List Bool) : endpt a l ≤ a + l.length := by
  induction l generalizing a with
  | nil => simp [endpt]
  | cons b l ih =>
    simp only [endpt, List.length_cons]
    have := ih (a + step b)
    have : step b ≤ 1 := by cases b <;> simp [step]
    push_cast; linarith

lemma endpt_ge (a : ℤ) (l : List Bool) : a - l.length ≤ endpt a l := by
  induction l generalizing a with
  | nil => simp [endpt]
  | cons b l ih =>
    simp only [endpt, List.length_cons]
    have := ih (a + step b)
    have : -1 ≤ step b := by cases b <;> simp [step]
    push_cast; linarith

/-- With an upper wall that cannot be reached, `confB` is nonnegativity. -/
lemma confB_eq_nnB (hi : ℤ) : ∀ (l : List Bool) (a : ℤ), a + l.length ≤ hi → confB 0 hi a l = nnB a l := by
  intro l
  induction l with
  | nil => intro a h; simp only [List.length_nil, Nat.cast_zero, add_zero] at h; simp [confB, nnB, h]
  | cons b l ih =>
    intro a h
    simp only [List.length_cons] at h
    have hs : step b ≤ 1 := by cases b <;> simp [step]
    have ha : a ≤ hi := by push_cast at h; omega
    simp only [confB, nnB, ha, and_true]
    rw [ih (a + step b) (by push_cast at h ⊢; omega)]

/-! ## The weight `qw` -/

noncomputable def qw (a : ℤ) (l : List Bool) : ℝ :=
  if nnB a l then ((endpt a l : ℝ) + 1) / (((a : ℝ) + 1) * 2 ^ l.length) else 0

lemma qw_nonneg (a : ℤ) (l : List Bool) : 0 ≤ qw a l := by
  unfold qw; split_ifs with h
  · have h1 := nnB_start h; have h2 := nnB_end h
    have : (0 : ℝ) ≤ endpt a l := by exact_mod_cast h2
    have : (0 : ℝ) ≤ a := by exact_mod_cast h1
    positivity
  · exact le_rfl

lemma qw_nil {a : ℤ} (ha : 0 ≤ a) : qw a [] = 1 := by
  have h0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have : ((a : ℝ) + 1) ≠ 0 := by linarith
  simp [qw, nnB, endpt, ha, this]

lemma qw_append (a : ℤ) (l₁ l₂ : List Bool) : qw a (l₁ ++ l₂) = qw a l₁ * qw (endpt a l₁) l₂ := by
  unfold qw
  rw [nnB_append, endpt_append, List.length_append]
  cases h1 : nnB a l₁ <;> cases h2 : nnB (endpt a l₁) l₂ <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.and_true, if_true, if_false, mul_zero, zero_mul, Bool.false_eq_true]
  have e1 : (0 : ℝ) ≤ endpt a l₁ := by exact_mod_cast nnB_end h1
  have e0 : (0 : ℝ) ≤ a := by exact_mod_cast nnB_start h1
  rw [pow_add]
  field_simp

/-- One step: the weights `(a + 2)/(2(a + 1))` up and `a/(2(a + 1))` down. -/
lemma qw_true {a : ℤ} (ha : 0 ≤ a) : qw a [true] = ((a : ℝ) + 2) / (2 * ((a : ℝ) + 1)) := by
  have : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : (0 : ℤ) ≤ a + 1 := by omega
  simp only [qw, nnB, endpt, step, ha, h1, decide_true, Bool.and_self, if_true, List.length_singleton,
    pow_one, if_true]
  push_cast; field_simp; ring

lemma qw_false {a : ℤ} (ha : 0 ≤ a) : qw a [false] = (a : ℝ) / (2 * ((a : ℝ) + 1)) := by
  have : (0 : ℝ) ≤ a := by exact_mod_cast ha
  by_cases h0 : a = 0
  · subst h0; simp [qw, nnB, endpt, step]
  · have h1 : (0 : ℤ) ≤ a + -1 := by omega
    simp only [qw, nnB, endpt, step, ha, h1, decide_true, Bool.and_self, if_true, List.length_singleton,
      pow_one, Bool.false_eq_true, if_false]
    push_cast; field_simp; ring

/-! ## Sums over words -/

lemma sum_words_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (G : List Bool → M) :
    ∑ l ∈ words (k + 1), G l = ∑ l ∈ words k, G (true :: l) + ∑ l ∈ words k, G (false :: l) := by
  rw [words, sum_union, sum_map, sum_map]
  · rfl
  · rw [disjoint_left]
    intro l h1 h2
    simp only [mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨u, -, rfl⟩ := h1
    obtain ⟨v, -, hv⟩ := h2
    simp at hv

/-- The one-step recursion for `ℚ`-sums of an event on words. -/
lemma qsum_succ {a : ℤ} (ha : 0 ≤ a) (k : ℕ) (E : ℤ → List Bool → Prop) [∀ b l, Decidable (E b l)]
    (hE : ∀ b l, E a (b :: l) ↔ E (a + step b) l) :
    ∑ l ∈ words (k + 1), (if E a l then qw a l else 0) =
      qw a [true] * ∑ l ∈ words k, (if E (a + 1) l then qw (a + 1) l else 0) +
      qw a [false] * ∑ l ∈ words k, (if E (a - 1) l then qw (a - 1) l else 0) := by
  rw [sum_words_succ, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun l _ => ?_
  · have := qw_append a [true] l
    simp only [List.singleton_append, endpt, step, if_true] at this
    rw [show a + 1 = a + step true by simp [step]]
    by_cases h : E (a + step true) l
    · rw [if_pos ((hE true l).2 h), if_pos h, this]; simp [step]
    · rw [if_neg (fun h' => h ((hE true l).1 h')), if_neg h, mul_zero]
  · have := qw_append a [false] l
    simp only [List.singleton_append, endpt, step] at this
    rw [show a - 1 = a + step false by simp [step]; ring]
    by_cases h : E (a + step false) l
    · rw [if_pos ((hE false l).2 h), if_pos h, this]; simp [step]
    · rw [if_neg (fun h' => h ((hE false l).1 h')), if_neg h, mul_zero]

/-- Total mass one. -/
theorem mass (k : ℕ) : ∀ a : ℤ, 0 ≤ a → ∑ l ∈ words k, qw a l = 1 := by
  induction k with
  | zero => intro a ha; simp [words, qw_nil ha]
  | succ k ih =>
    intro a ha
    have h := qsum_succ ha k (fun _ _ => True) (fun _ _ => Iff.rfl)
    simp only [if_true] at h
    rw [h, ih (a + 1) (by omega), qw_true ha, qw_false ha]
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    by_cases h0 : a = 0
    · subst h0; norm_num
    · rw [ih (a - 1) (by omega)]; field_simp; ring

/-! ## Lemma `lem:Q`(b) -/

/-- `f_k(v) = ℚ_v(S_k < y)`. -/
noncomputable def f (y : ℝ) (k : ℕ) (v : ℤ) : ℝ :=
  ∑ l ∈ words k, if (endpt v l : ℝ) < y then qw v l else 0

lemma f_succ (y : ℝ) (k : ℕ) {v : ℤ} (hv : 0 ≤ v) :
    f y (k + 1) v = qw v [true] * f y k (v + 1) + qw v [false] * f y k (v - 1) := by
  unfold f
  have := qsum_succ hv k (fun b l => (endpt b l : ℝ) < y) (fun b l => by simp [endpt])
  simpa using this

lemma f_le_one (y : ℝ) (k : ℕ) {v : ℤ} (hv : 0 ≤ v) : f y k v ≤ 1 := by
  unfold f
  rw [← mass k v hv]
  exact sum_le_sum fun l _ => by split_ifs <;> [exact le_rfl; exact qw_nonneg v l]

lemma f_nonneg (y : ℝ) (k : ℕ) (v : ℤ) : 0 ≤ f y k v :=
  sum_nonneg fun l _ => by split_ifs <;> [exact qw_nonneg v l; exact le_rfl]

/-- Stochastic monotonicity along a parity class. -/
theorem f_mono (y : ℝ) (k : ℕ) : ∀ v : ℤ, 0 ≤ v → f y k (v + 2) ≤ f y k v := by
  induction k with
  | zero =>
    intro v hv
    simp only [f, words, sum_singleton, endpt]
    rw [qw_nil (by omega), qw_nil hv]
    push_cast
    by_cases h1 : (v : ℝ) + 2 < y <;> by_cases h2 : (v : ℝ) < y <;> simp [h1, h2] <;> linarith
  | succ k ih =>
    intro v hv
    rw [f_succ y k (by omega : (0 : ℤ) ≤ v + 2), f_succ y k hv]
    have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
    have hsum : ∀ u : ℤ, 0 ≤ u → qw u [true] + qw u [false] = 1 := by
      intro u hu
      have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
      rw [qw_true hu, qw_false hu]; field_simp; ring
    have m1 := ih (v + 1) (by omega)
    rw [show v + 2 + 1 = v + 1 + 2 by ring, show v + 2 - 1 = v + 1 by ring]
    have hT := qw_nonneg (v + 2) [true]
    have hF := qw_nonneg (v + 2) [false]
    have s2 := hsum (v + 2) (by omega)
    -- the left side is at most f_k(v + 1)
    have hl : qw (v + 2) [true] * f y k (v + 1 + 2) + qw (v + 2) [false] * f y k (v + 1) ≤ f y k (v + 1) := by
      have e := mul_le_mul_of_nonneg_left m1 hT
      have e2 : f y k (v + 1) = qw (v + 2) [true] * f y k (v + 1) + qw (v + 2) [false] * f y k (v + 1) := by
        rw [← add_mul, s2, one_mul]
      linarith
    -- the right side is at least f_k(v + 1)
    have hr : f y k (v + 1) ≤ qw v [true] * f y k (v + 1) + qw v [false] * f y k (v - 1) := by
      have hT0 := qw_nonneg v [true]
      have hF0 := qw_nonneg v [false]
      have s0 := hsum v hv
      by_cases h0 : v = 0
      · subst h0
        have : qw 0 [false] = 0 := by rw [qw_false le_rfl]; simp
        rw [this, zero_mul, add_zero]
        have : qw 0 [true] = 1 := by rw [qw_true le_rfl]; norm_num
        rw [this, one_mul]
      · have m0 := ih (v - 1) (by omega)
        rw [show v - 1 + 2 = v + 1 by ring] at m0
        have e := mul_le_mul_of_nonneg_left m0 hF0
        have e2 : f y k (v + 1) = qw v [true] * f y k (v + 1) + qw v [false] * f y k (v + 1) := by
          rw [← add_mul, s0, one_mul]
        linarith
    linarith

lemma f_even_le (y : ℝ) (k : ℕ) (j : ℕ) : f y k (2 * j) ≤ f y k 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := f_mono y k (2 * j) (by positivity)
    push_cast at this ⊢
    rw [show (2 : ℤ) * (j + 1) = 2 * j + 2 by ring]
    linarith

/-- Ballot count by reflection at `-1`: nonnegative words of length `k` from `0` to `x ≥ 0`. -/
lemma ballot (k : ℕ) (x : ℤ) (hx0 : 0 ≤ x) (hxk : x ≤ k) :
    (cnt 0 k k 0 x : ℤ) = (F k x : ℤ) - F k (x + 2) := by
  rw [TwoBarrier.cnt_flip]
  have h := BridgeReflection.below_barrier (-(k : ℤ)) 1 (-x) (by omega) (by omega) k 0 (by omega) (by omega)
  rw [show (1 : ℤ) - 1 = 0 by ring] at h
  simp only [neg_zero] at h ⊢
  rw [h, show -x - 0 = -x by ring, show 2 * 1 - -x - 0 = x + 2 by ring, BridgeReflection.F_symm]

/-- Words with an endpoint in `[0, k]`, sorted by endpoint. -/
lemma card_nonneg_eq (k : ℕ) :
    ((words k).filter (fun l => nnB 0 l = true)).card = ∑ x ∈ range (k + 1), cnt 0 k k 0 x := by
  rw [card_eq_sum_card_fiberwise (f := fun l => (endpt 0 l).toNat) (t := range (k + 1))]
  · refine sum_congr rfl fun x _ => ?_
    unfold cnt
    rw [filter_filter]
    congr 1
    refine filter_congr fun l hl => ?_
    have hlen := (mem_words _ _).1 hl
    rw [confB_eq_nnB (k : ℤ) l 0 (by rw [hlen]; simp)]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; have := nnB_end h1; omega
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; omega
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq] at hl
    have hlen := (mem_words _ _).1 hl.1
    have h1 := endpt_le 0 l
    have h2 := nnB_end hl.2
    rw [hlen] at h1
    have h3 : (endpt 0 l).toNat < k + 1 := by omega
    simpa using h3

lemma F_odd (L : ℕ) : F (2 * L) 1 = 0 := by
  rw [Reflection.F_eq, if_neg]
  rintro ⟨r, hr⟩; push_cast at hr; omega

lemma F_zero (L : ℕ) : F (2 * L) 0 = (2 * L).choose L := by
  rw [Reflection.F_eq, if_pos ⟨L, by push_cast; ring⟩]
  unfold ch
  rw [if_pos (by positivity)]
  congr 1
  push_cast
  omega

lemma tele (g : ℕ → ℤ) (k : ℕ) :
    ∑ x ∈ range (k + 1), (g x - g (x + 2)) = g 0 + g 1 - g (k + 1) - g (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

lemma card_nonneg_le (L : ℕ) :
    (((words (2 * L)).filter (fun l => nnB 0 l = true)).card : ℝ) ≤ ((2 * L).choose L : ℝ) := by
  have key : (((words (2 * L)).filter (fun l => nnB 0 l = true)).card : ℤ) = (2 * L).choose L := by
    rw [card_nonneg_eq, Nat.cast_sum]
    rw [sum_congr rfl (fun (x : ℕ) (hx : x ∈ range (2 * L + 1)) => ballot (2 * L) (x : ℤ) (by positivity)
      (by have := mem_range.1 hx; push_cast; omega))]
    have h0 : F (2 * L) ((0 : ℕ) : ℤ) = (2 * L).choose L := by simpa using F_zero L
    have h1 : F (2 * L) ((1 : ℕ) : ℤ) = 0 := by simpa using F_odd L
    have h2 : F (2 * L) ((2 * L + 1 : ℕ) : ℤ) = 0 :=
      Reflection.F_vanish _ _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)
    have h3 : F (2 * L) ((2 * L + 2 : ℕ) : ℤ) = 0 :=
      Reflection.F_vanish _ _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)
    have := tele (fun x => (F (2 * L) (x : ℤ) : ℤ)) (2 * L)
    have e : ∀ x : ℕ, ((x : ℤ) + 2) = ((x + 2 : ℕ) : ℤ) := fun x => by push_cast; ring
    simp_rw [e]
    rw [this, h0, h1, h2, h3]; simp
  have : (((words (2 * L)).filter (fun l => nnB 0 l = true)).card : ℝ) = ((2 * L).choose L : ℝ) := by
    exact_mod_cast key
  exact this.le

/-- **Lemma `lem:Q`(b).** For even `v ≥ 0`, `ℚ_v(S_{2L} < y) ≤ (y + 1)/√(L + 1)`. -/
theorem Q_low (L : ℕ) (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : f y (2 * L) (2 * j) ≤ (y + 1) / Real.sqrt (L + 1) := by
  refine (f_even_le y (2 * L) j).trans ?_
  -- at `v = 0` each weight is `(S + 1) 4^{-L} < (y + 1) 4^{-L}`
  have hterm : ∀ l ∈ words (2 * L), (if (endpt 0 l : ℝ) < y then qw 0 l else 0) ≤
      (if nnB 0 l = true then (y + 1) / 4 ^ L else 0) := by
    intro l hl
    have hlen : l.length = 2 * L := (mem_words _ _).1 hl
    unfold qw
    by_cases hn : nnB 0 l = true
    · simp only [hn, if_true]
      split_ifs with h
      · rw [hlen, pow_mul]; norm_num
        (try gcongr); (try linarith)
      · positivity
    · simp only [hn, Bool.false_eq_true, if_false]; split_ifs <;> exact le_rfl
  unfold f
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc := card_nonneg_le L
  have hcs : ((2 * L).choose L : ℝ) / 4 ^ L ≤ 1 / Real.sqrt (L + 1) := by
    have h1 := BinomBounds.c_sq_le L
    have h2 : 0 ≤ BinomBounds.c L := BinomBounds.c_nonneg L
    have hc' : BinomBounds.c L = ((2 * L).choose L : ℝ) / 4 ^ L := by
      simp [BinomBounds.c, Nat.centralBinom_eq_two_mul_choose]
    rw [← hc']
    have hs : 0 < Real.sqrt ((L : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hs]
    have : (BinomBounds.c L * Real.sqrt (L + 1)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc BinomBounds.c L ^ 2 * (L + 1) ≤ 1 / (L + 1) * (L + 1) := by gcongr
        _ = 1 := by field_simp
    nlinarith [sq_nonneg (BinomBounds.c L * Real.sqrt (L + 1)), mul_nonneg h2 hs.le]
  have h4 : (0 : ℝ) < 4 ^ L := by positivity
  calc (((words (2 * L)).filter (fun l => nnB 0 l = true)).card : ℝ) * ((y + 1) / 4 ^ L)
      ≤ ((2 * L).choose L : ℝ) * ((y + 1) / 4 ^ L) := by gcongr
    _ = (y + 1) * (((2 * L).choose L : ℝ) / 4 ^ L) := by ring
    _ ≤ (y + 1) * (1 / Real.sqrt (L + 1)) := by gcongr
    _ = (y + 1) / Real.sqrt (L + 1) := by ring

end Staircase.QChain
