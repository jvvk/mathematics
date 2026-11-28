/-
Staircase unimodality, Lemma C (interior violations, paper: Lemma `lem:violations`, Section 8).

General tools for independent `±1` steps (words as lists, `Survival.wt`), each by first-step induction:
* `hit_exp`: if every step in the range has `p e^{-u} + (1-p) e^{u} ≤ ρ` (`u ≥ 0`, `ρ ≥ 1`), the walk from `x`
  reaches `-1` within `m` steps with probability `≤ e^{-u(x+1)} ρ^m`. This is the optional-stopping /
  maximal-inequality step of the paper for the nonnegative supermartingale `e^{-uS_k} ρ^{-k}`: with `ρ = 1` it is
  part (i), with `ρ = e^{u²/2}` (Hoeffding's lemma, `cosh u ≤ e^{u²/2}`) it replaces Doob's inequality in (iii);
* `mgf_le`: `𝔼 e^{-u S_m} ≤ e^{-ux} ρ^m` under the same step bound (`ρ ≥ 0`);
* `harris`: Harris's inequality `𝔼[fg] ≤ 𝔼f 𝔼g` for `f` increasing and `g` decreasing in the letters.
Then Lemma C itself (`prob_VL`, `prob_E1_VL`, and the reversed forms).
-/
import Mathlib
import LeanProofs.Staircase.SurvivalB
import LeanProofs.Staircase.StepIneq

namespace Staircase.Violations

open Finset Staircase.Reflection Staircase.QChain Staircase.Survival Staircase.SurvivalB

/-! ## Hitting and moment bounds with a per-step factor -/

/-- **Hitting bound with a per-step factor.** -/
theorem hit_exp (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (u ρ : ℝ) (hu : 0 ≤ u) (hρ : 1 ≤ ρ) :
    ∀ m i, (∀ k, i ≤ k → k < i + m → p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ ρ) →
      ∀ x : ℤ, 1 - sv p i x m ≤ Real.exp (-u * (x + 1)) * ρ ^ m := by
  intro m
  induction m with
  | zero =>
    intro i _ x
    rw [sv_zero]
    split_ifs with hx
    · simp; positivity
    · simp only [pow_zero, mul_one, sub_zero]
      have : (x : ℝ) + 1 ≤ 0 := by have : x + 1 ≤ 0 := by omega
                                   exact_mod_cast this
      exact Real.one_le_exp (by nlinarith)
  | succ m ih =>
    intro i hstep x
    rw [sv_succ]
    have hρ0 : (0 : ℝ) ≤ ρ ^ m := by positivity
    split_ifs with hx
    · have hA := ih (i + 1) (fun k h1 h2 => hstep k (by omega) (by omega)) (x + 1)
      have hB := ih (i + 1) (fun k h1 h2 => hstep k (by omega) (by omega)) (x - 1)
      have hpi := hp i
      have hs := hstep i le_rfl (by omega)
      push_cast at hA hB
      have e : (1 : ℝ) - (p i * sv p (i + 1) (x + 1) m + (1 - p i) * sv p (i + 1) (x - 1) m) =
          p i * (1 - sv p (i + 1) (x + 1) m) + (1 - p i) * (1 - sv p (i + 1) (x - 1) m) := by ring
      rw [e]
      have e1 : Real.exp (-u * ((x : ℝ) + 1 + 1)) = Real.exp (-u * ((x : ℝ) + 1)) * Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-u * ((x : ℝ) - 1 + 1)) = Real.exp (-u * ((x : ℝ) + 1)) * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      rw [e1] at hA; rw [e2] at hB
      have hE := Real.exp_pos (-u * ((x : ℝ) + 1))
      calc p i * (1 - sv p (i + 1) (x + 1) m) + (1 - p i) * (1 - sv p (i + 1) (x - 1) m)
          ≤ p i * (Real.exp (-u * ((x : ℝ) + 1)) * Real.exp (-u) * ρ ^ m) +
              (1 - p i) * (Real.exp (-u * ((x : ℝ) + 1)) * Real.exp u * ρ ^ m) := by
            gcongr
            · exact hpi.1
            · linarith [hpi.2]
        _ = Real.exp (-u * ((x : ℝ) + 1)) * ρ ^ m * (p i * Real.exp (-u) + (1 - p i) * Real.exp u) := by ring
        _ ≤ Real.exp (-u * ((x : ℝ) + 1)) * ρ ^ m * ρ := by gcongr
        _ = Real.exp (-u * ((x : ℝ) + 1)) * ρ ^ (m + 1) := by ring
    · simp only [sub_zero]
      have : (x : ℝ) + 1 ≤ 0 := by have : x + 1 ≤ 0 := by omega
                                   exact_mod_cast this
      have h1 : 1 ≤ Real.exp (-u * ((x : ℝ) + 1)) := Real.one_le_exp (by nlinarith)
      have h2 : 1 ≤ ρ ^ (m + 1) := one_le_pow₀ hρ
      nlinarith

/-- **Exponential moment** `𝔼 e^{-u S_m} ≤ e^{-ux} ρ^m` for the walk from `x`. -/
theorem mgf_le (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (u ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ m i, (∀ k, i ≤ k → k < i + m → p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ ρ) →
      ∀ x : ℤ, ∑ l ∈ words m, wt p i l * Real.exp (-u * endpt x l) ≤ Real.exp (-u * x) * ρ ^ m := by
  intro m
  induction m with
  | zero => intro i _ x; simp [words, wt, endpt]
  | succ m ih =>
    intro i hstep x
    rw [sum_words_succ]
    simp only [wt, endpt, step, ite_true, Bool.false_eq_true, ite_false]
    have hA := ih (i + 1) (fun k h1 h2 => hstep k (by omega) (by omega)) (x + 1)
    have hB := ih (i + 1) (fun k h1 h2 => hstep k (by omega) (by omega)) (x + -1)
    have hpi := hp i
    have hs := hstep i le_rfl (by omega)
    rw [sum_add_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum, ← mul_sum]
    have e1 : Real.exp (-u * ((x + 1 : ℤ) : ℝ)) = Real.exp (-u * x) * Real.exp (-u) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have e2 : Real.exp (-u * ((x + -1 : ℤ) : ℝ)) = Real.exp (-u * x) * Real.exp u := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e1] at hA; rw [e2] at hB
    have hE := Real.exp_pos (-u * (x : ℝ))
    calc p i * ∑ l ∈ words m, wt p (i + 1) l * Real.exp (-u * endpt (x + 1) l) +
          (1 - p i) * ∑ l ∈ words m, wt p (i + 1) l * Real.exp (-u * endpt (x + -1) l)
        ≤ p i * (Real.exp (-u * x) * Real.exp (-u) * ρ ^ m) + (1 - p i) * (Real.exp (-u * x) * Real.exp u * ρ ^ m) := by
          gcongr
          · exact hpi.1
          · linarith [hpi.2]
      _ = Real.exp (-u * x) * ρ ^ m * (p i * Real.exp (-u) + (1 - p i) * Real.exp u) := by ring
      _ ≤ Real.exp (-u * x) * ρ ^ m * ρ := by gcongr
      _ = Real.exp (-u * x) * ρ ^ (m + 1) := by ring

/-! ## Harris's inequality -/

/-- `f` is increasing in the letters (`false < true`, pointwise on lists of equal length). -/
def Incr (f : List Bool → ℝ) : Prop := ∀ l₁ l₂, List.Forall₂ (· ≤ ·) l₁ l₂ → f l₁ ≤ f l₂

/-- **Harris's inequality** for independent letters: `f` increasing, `g` decreasing. -/
theorem harris (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    ∀ m i (f g : List Bool → ℝ), Incr f → Incr (fun l => -g l) →
      ∑ l ∈ words m, wt p i l * (f l * g l) ≤ (∑ l ∈ words m, wt p i l * f l) * ∑ l ∈ words m, wt p i l * g l := by
  intro m
  induction m with
  | zero => intro i f g _ _; simp [words, wt]
  | succ m ih =>
    intro i f g hf hg
    simp only [sum_words_succ, wt, ite_true, Bool.false_eq_true, ite_false]
    have hcons : ∀ (F : List Bool → ℝ), Incr F → ∀ b, Incr (fun l => F (b :: l)) :=
      fun F hF b l₁ l₂ h => hF _ _ (List.Forall₂.cons le_rfl h)
    have hfg : ∀ (F : List Bool → ℝ), Incr F → ∀ l, F (false :: l) ≤ F (true :: l) := fun F hF l =>
      hF _ _ (List.Forall₂.cons (by decide) (List.forall₂_refl l))
    set A1 := ∑ l ∈ words m, wt p (i + 1) l * f (true :: l)
    set A0 := ∑ l ∈ words m, wt p (i + 1) l * f (false :: l)
    set B1 := ∑ l ∈ words m, wt p (i + 1) l * g (true :: l)
    set B0 := ∑ l ∈ words m, wt p (i + 1) l * g (false :: l)
    have h1 := ih (i + 1) (fun l => f (true :: l)) (fun l => g (true :: l)) (hcons f hf true)
      (hcons (fun l => -g l) hg true)
    have h0 := ih (i + 1) (fun l => f (false :: l)) (fun l => g (false :: l)) (hcons f hf false)
      (hcons (fun l => -g l) hg false)
    have hA : A0 ≤ A1 := sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hfg f hf l) (wt_nonneg p hp l _)
    have hB : B1 ≤ B0 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (by have := hfg (fun l => -g l) hg l; linarith) (wt_nonneg p hp l _)
    have e : ∀ (F : List Bool → ℝ), ∑ l ∈ words m, (p i * wt p (i + 1) l * F (true :: l) +
        (1 - p i) * wt p (i + 1) l * F (false :: l)) =
        p i * ∑ l ∈ words m, wt p (i + 1) l * F (true :: l) +
          (1 - p i) * ∑ l ∈ words m, wt p (i + 1) l * F (false :: l) := by
      intro F; rw [sum_add_distrib, mul_sum, mul_sum]; congr 1 <;> exact sum_congr rfl fun l _ => by ring
    rw [e f, e g, e (fun l => f l * g l)]
    have hpi := hp i
    have key : p i * (1 - p i) * ((A1 - A0) * (B1 - B0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpi.1 (by linarith [hpi.2]))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    calc p i * ∑ l ∈ words m, wt p (i + 1) l * (f (true :: l) * g (true :: l)) +
          (1 - p i) * ∑ l ∈ words m, wt p (i + 1) l * (f (false :: l) * g (false :: l))
        ≤ p i * (A1 * B1) + (1 - p i) * (A0 * B0) := by
          gcongr
          · exact hpi.1
          · linarith [hpi.2]
      _ ≤ (p i * A1 + (1 - p i) * A0) * (p i * B1 + (1 - p i) * B0) := by nlinarith [key]

/-! ## Monotonicity of the walk in the letters -/

lemma endpt_mono : ∀ (l₁ l₂ : List Bool), List.Forall₂ (· ≤ ·) l₁ l₂ → ∀ x₁ x₂ : ℤ, x₁ ≤ x₂ →
    endpt x₁ l₁ ≤ endpt x₂ l₂ := by
  intro l₁ l₂ h
  induction h with
  | nil => intro x₁ x₂ hx; simpa [endpt] using hx
  | @cons b₁ b₂ _ _ hb _ ih =>
    intro x₁ x₂ hx
    simp only [endpt]
    refine ih _ _ ?_
    have : step b₁ ≤ step b₂ := by
      cases b₁ <;> cases b₂ <;> first | exact absurd hb (by decide) | simp [step]
    omega

lemma nnB_mono : ∀ (l₁ l₂ : List Bool), List.Forall₂ (· ≤ ·) l₁ l₂ → ∀ x₁ x₂ : ℤ, x₁ ≤ x₂ →
    nnB x₁ l₁ = true → nnB x₂ l₂ = true := by
  intro l₁ l₂ h
  induction h with
  | nil => intro x₁ x₂ hx h1; simp [nnB] at h1 ⊢; omega
  | @cons b₁ b₂ _ _ hb _ ih =>
    intro x₁ x₂ hx h1
    simp only [nnB, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨by omega, ih _ _ ?_ h1.2⟩
    have : step b₁ ≤ step b₂ := by
      cases b₁ <;> cases b₂ <;> first | exact absurd hb (by decide) | simp [step]
    omega

/-- The walk after `k` letters. -/
def Sl (l : List Bool) (k : ℕ) : ℤ := endpt 0 (l.take k)

lemma Sl_mono (l₁ l₂ : List Bool) (h : List.Forall₂ (· ≤ ·) l₁ l₂) (k : ℕ) : Sl l₁ k ≤ Sl l₂ k :=
  endpt_mono _ _ (List.forall₂_take k h) 0 0 le_rfl

lemma take_len_append (a r : List Bool) (j : ℕ) : (a ++ r).take (a.length + j) = a ++ r.take j := by
  induction a with
  | nil => simp
  | cons b a ih => simp [Nat.succ_add, ih]

lemma Sl_append (a r : List Bool) (j : ℕ) : Sl (a ++ r) (a.length + j) = endpt (endpt 0 a) (r.take j) := by
  rw [Sl, take_len_append, endpt_append]

/-! ## The three events of the proof -/

lemma sum_three (p : ℕ → ℝ) (A B C : ℕ) (F : List Bool → ℝ) :
    ∑ l ∈ words (A + (B + C)), wt p 0 l * F l =
      ∑ a ∈ words A, wt p 0 a * ∑ b ∈ words B, wt p A b * ∑ c ∈ words C, wt p (A + B) c * F (a ++ (b ++ c)) := by
  rw [sum_words_add]
  refine sum_congr rfl fun a ha => ?_
  have ha' := (mem_words _ _).1 ha
  rw [sum_words_add, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := (mem_words _ _).1 hb
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [wt_append, wt_append, ha', hb', zero_add]; ring

lemma hit_sum (p : ℕ → ℝ) (i : ℕ) (x : ℤ) (B : ℕ) :
    ∑ b ∈ words B, wt p i b * (if nnB x b = true then 0 else 1) = 1 - sv p i x B := by
  have h := sum_wt p B i
  unfold sv
  calc ∑ b ∈ words B, wt p i b * (if nnB x b = true then 0 else 1)
      = ∑ b ∈ words B, wt p i b - ∑ b ∈ words B, wt p i b * (if nnB x b = true then 1 else 0) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => by split_ifs <;> ring
    _ = _ := by rw [h]

/-- Event (i): the walk goes below `0` at some time in `[A, A + B]`. -/
theorem bound_i (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (u ρ₀ : ℝ) (hu : 0 ≤ u) (hρ₀ : 0 ≤ ρ₀)
    (A B C : ℕ) (h0 : ∀ k < A, p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ ρ₀)
    (h1 : ∀ k, A ≤ k → k < A + B → p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ 1) :
    ∑ l ∈ words (A + (B + C)), wt p 0 l * (if ∃ j ≤ B, Sl l (A + j) < 0 then 1 else 0) ≤
      Real.exp (-u) * ρ₀ ^ A := by
  classical
  rw [sum_three]
  have inner : ∀ a ∈ words A, ∑ b ∈ words B, wt p A b * ∑ c ∈ words C, wt p (A + B) c *
      (if ∃ j ≤ B, Sl (a ++ (b ++ c)) (A + j) < 0 then 1 else 0) ≤ Real.exp (-u * (endpt 0 a + 1)) := by
    intro a ha
    have ha' := (mem_words _ _).1 ha
    have e : ∀ b ∈ words B, ∀ c, (if ∃ j ≤ B, Sl (a ++ (b ++ c)) (A + j) < 0 then (1 : ℝ) else 0) =
        if nnB (endpt 0 a) b = true then 0 else 1 := by
      intro b hb c
      have hb' := (mem_words _ _).1 hb
      have : (∃ j ≤ B, Sl (a ++ (b ++ c)) (A + j) < 0) ↔ ¬ nnB (endpt 0 a) b = true := by
        rw [nnB_iff, hb']
        push_neg
        refine exists_congr fun j => and_congr_right fun hj => ?_
        rw [← ha', Sl_append, show (b ++ c).take j = b.take j from List.take_append_of_le_length (by omega)]
      by_cases h : nnB (endpt 0 a) b = true <;> simp [this, h]
    calc _ = ∑ b ∈ words B, wt p A b * (if nnB (endpt 0 a) b = true then 0 else 1) := by
          refine sum_congr rfl fun b hb => ?_
          rw [sum_congr rfl fun c _ => by rw [e b hb c], ← sum_mul, sum_wt, one_mul]
      _ = 1 - sv p A (endpt 0 a) B := hit_sum p A _ B
      _ ≤ Real.exp (-u * (endpt 0 a + 1)) * 1 ^ B := hit_exp p hp u 1 hu le_rfl B A h1 _
      _ = _ := by simp
  calc ∑ a ∈ words A, wt p 0 a * _ ≤ ∑ a ∈ words A, wt p 0 a * Real.exp (-u * (endpt 0 a + 1)) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (inner a ha) (wt_nonneg p hp a 0)
    _ = Real.exp (-u) * ∑ a ∈ words A, wt p 0 a * Real.exp (-u * endpt 0 a) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [show -u * ((endpt 0 a : ℝ) + 1) = -u * endpt 0 a + -u by ring, Real.exp_add]; ring
    _ ≤ Real.exp (-u) * (Real.exp (-u * ((0 : ℤ) : ℝ)) * ρ₀ ^ A) := by
        gcongr
        exact mgf_le p hp u ρ₀ hρ₀ A 0 (fun k _ hk => h0 k (by omega)) 0
    _ = Real.exp (-u) * ρ₀ ^ A := by simp

/-- Event (ii): Markov's inequality, `P(S_A ≤ y) ≤ e^{uy} 𝔼 e^{-u S_A}`. -/
theorem bound_ii (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (u ρ₀ y : ℝ) (hu : 0 ≤ u) (hρ₀ : 0 ≤ ρ₀)
    (A R : ℕ) (h0 : ∀ k < A, p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ ρ₀) :
    ∑ l ∈ words (A + R), wt p 0 l * (if (Sl l A : ℝ) ≤ y then 1 else 0) ≤ Real.exp (u * y) * ρ₀ ^ A := by
  classical
  calc ∑ l ∈ words (A + R), wt p 0 l * (if (Sl l A : ℝ) ≤ y then 1 else 0)
      ≤ ∑ l ∈ words (A + R), wt p 0 l * Real.exp (u * y + -u * Sl l A) := by
        refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg p hp l 0)
        split_ifs with h
        · exact Real.one_le_exp (by nlinarith)
        · exact (Real.exp_pos _).le
    _ = Real.exp (u * y) * ∑ a ∈ words A, wt p 0 a * Real.exp (-u * endpt 0 a) := by
        unfold Sl
        rw [sum_prefix p A R (fun a => Real.exp (u * y + -u * endpt 0 a)), mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [Real.exp_add]; ring
    _ ≤ Real.exp (u * y) * (Real.exp (-u * ((0 : ℤ) : ℝ)) * ρ₀ ^ A) := by
        gcongr
        exact mgf_le p hp u ρ₀ hρ₀ A 0 (fun k _ hk => h0 k (by omega)) 0
    _ = Real.exp (u * y) * ρ₀ ^ A := by simp

/-- Event (iii): after time `A` the walk drops by more than `y` within `B` steps. -/
theorem bound_iii (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (u ρ y : ℝ) (hu : 0 ≤ u) (hρ : 1 ≤ ρ) (hy : 0 ≤ y)
    (A B C : ℕ) (h1 : ∀ k, A ≤ k → k < A + B → p k * Real.exp (-u) + (1 - p k) * Real.exp u ≤ ρ) :
    ∑ l ∈ words (A + (B + C)), wt p 0 l *
        (if ∃ j ≤ B, ((Sl l (A + j) - Sl l A : ℤ) : ℝ) < -y then 1 else 0) ≤ Real.exp (-u * y) * ρ ^ B := by
  classical
  rw [sum_three]
  set x : ℤ := ⌊y⌋
  have hx0 : 0 ≤ x := Int.floor_nonneg.2 hy
  have inner : ∀ a ∈ words A, ∑ b ∈ words B, wt p A b * ∑ c ∈ words C, wt p (A + B) c *
      (if ∃ j ≤ B, ((Sl (a ++ (b ++ c)) (A + j) - Sl (a ++ (b ++ c)) A : ℤ) : ℝ) < -y then 1 else 0) ≤
        Real.exp (-u * y) * ρ ^ B := by
    intro a ha
    have ha' := (mem_words _ _).1 ha
    have e : ∀ b ∈ words B, ∀ c, (if ∃ j ≤ B, ((Sl (a ++ (b ++ c)) (A + j) - Sl (a ++ (b ++ c)) A : ℤ) : ℝ) < -y
        then (1 : ℝ) else 0) = if nnB x b = true then 0 else 1 := by
      intro b hb c
      have hb' := (mem_words _ _).1 hb
      have : (∃ j ≤ B, ((Sl (a ++ (b ++ c)) (A + j) - Sl (a ++ (b ++ c)) A : ℤ) : ℝ) < -y) ↔
          ¬ nnB x b = true := by
        rw [nnB_iff, hb']
        push_neg
        refine exists_congr fun j => and_congr_right fun hj => ?_
        have h1 : Sl (a ++ (b ++ c)) (A + j) - Sl (a ++ (b ++ c)) A = endpt 0 (b.take j) := by
          rw [← ha', Sl_append, show Sl (a ++ (b ++ c)) a.length = Sl (a ++ (b ++ c)) (a.length + 0) by simp,
            Sl_append, show (b ++ c).take j = b.take j from List.take_append_of_le_length (by omega)]
          simp only [List.take_zero, endpt]
          rw [QJump.endpt_shift (endpt 0 a)]; simp [QJump.X]
        rw [h1, QJump.endpt_shift x]
        simp only [QJump.X]
        have hfl := Int.floor_le y
        have hlt := Int.lt_floor_add_one y
        constructor
        · intro h
          have : (endpt 0 (b.take j) : ℝ) < -(x : ℝ) := by linarith
          have : endpt 0 (b.take j) < -x := by exact_mod_cast this
          omega
        · intro h
          have : endpt 0 (b.take j) ≤ -x - 1 := by omega
          have : (endpt 0 (b.take j) : ℝ) ≤ -(x : ℝ) - 1 := by exact_mod_cast this
          linarith
      by_cases h : nnB x b = true
      · rw [if_neg (fun h' => (this.1 h') h), if_pos h]
      · rw [if_pos (this.2 h), if_neg h]
    calc _ = ∑ b ∈ words B, wt p A b * (if nnB x b = true then 0 else 1) := by
          refine sum_congr rfl fun b hb => ?_
          rw [sum_congr rfl fun c _ => by rw [e b hb c], ← sum_mul, sum_wt, one_mul]
      _ = 1 - sv p A x B := hit_sum p A x B
      _ ≤ Real.exp (-u * (x + 1)) * ρ ^ B := hit_exp p hp u ρ hu hρ B A h1 x
      _ ≤ Real.exp (-u * y) * ρ ^ B := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
          have h := (Int.lt_floor_add_one y).le
          nlinarith [mul_le_mul_of_nonneg_left h hu]
  calc ∑ a ∈ words A, wt p 0 a * _ ≤ ∑ a ∈ words A, wt p 0 a * (Real.exp (-u * y) * ρ ^ B) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (inner a ha) (wt_nonneg p hp a 0)
    _ = Real.exp (-u * y) * ρ ^ B := by rw [← sum_mul, sum_wt, one_mul]

/-! ## Lemma C under `ℙ_s` -/

open Classical in
lemma prob_list (n : ℕ) (s : ℝ) (A : (Fin (2 * n) → Bool) → Prop) (A' : List Bool → Prop)
    (h : ∀ U, A U ↔ A' (List.ofFn U)) :
    prob n s A = ∑ l ∈ words (2 * n), wt (Saddle.q n s) 0 l * (if A' l then 1 else 0) := by
  unfold prob
  rw [← sum_fun_eq (2 * n) (fun l => wt (Saddle.q n s) 0 l * (if A' l then 1 else 0))]
  refine sum_congr rfl fun U _ => ?_
  rw [weight_eq_wt]
  congr 1
  by_cases hA : A U
  · rw [if_pos hA, if_pos ((h U).1 hA)]
  · rw [if_neg hA, if_neg (fun h' => hA ((h U).2 h'))]

lemma VL_iff (n K : ℕ) (U : Fin (2 * n) → Bool) :
    Reversal.VL K U ↔ ∃ k, K < k ∧ k ≤ n ∧ Sl (List.ofFn U) k < 0 := by
  unfold Reversal.VL
  refine exists_congr fun k => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [Sl, ← S_eq n U k (by omega)]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [S_eq n U k (by omega)]; exact h3⟩

lemma q_logit (n : ℕ) (s : ℝ) (k : ℕ) : Saddle.q n s k = 1 / (1 + Real.exp (-(-(s * Saddle.c n k)))) := by
  simp [Saddle.q]

/-- The step factor for the first `⌊n/2⌋` coins: `≤ e^{-a²/3}` with `a = λ/4`. -/
lemma factor_early (n : ℕ) (s : ℝ) (hs : 0 < s) (hlam : s * n ≤ 4) (k : ℕ) (hk : k < n / 2) :
    Saddle.q n s k * Real.exp (-(s * n / 4)) + (1 - Saddle.q n s k) * Real.exp (s * n / 4) ≤
      Real.exp (-(s * n / 4) ^ 2 / 3) := by
  rw [q_logit]
  apply StepIneq.step_bound_logit (by positivity) (by linarith)
  have h1 : (k : ℝ) + 1 ≤ n / 2 := by
    have : 2 * (k + 1) ≤ n := by omega
    have : (2 : ℝ) * (k + 1) ≤ n := by exact_mod_cast this
    linarith
  unfold Saddle.c
  nlinarith

/-- The step factor for coins `⌊n/2⌋ ≤ k < n`: `≤ e^{u²/2}` (they have `p ≥ 1/2`). -/
lemma factor_late (n : ℕ) (s : ℝ) (hs : 0 < s) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : k < n) :
    Saddle.q n s k * Real.exp (-u) + (1 - Saddle.q n s k) * Real.exp u ≤ Real.exp (u ^ 2 / 2) := by
  have hc : Saddle.c n k < 0 := by
    unfold Saddle.c
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  have hq : 1 / 2 ≤ Saddle.q n s k := by
    unfold Saddle.q
    have : Real.exp (s * Saddle.c n k) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hq1 := Saddle.q_lt_one n s k
  have heu : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
  calc Saddle.q n s k * Real.exp (-u) + (1 - Saddle.q n s k) * Real.exp u
      ≤ (Real.exp u + Real.exp (-u)) / 2 := by nlinarith
    _ = Real.cosh u := (Real.cosh_eq u).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.cosh_le_exp_half_sq u

lemma exp_quarter : Real.exp (1 / 4) < 1.3 := by
  have h : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h]; norm_num at this ⊢; linarith)

lemma exp_sixth : Real.exp (1 / 6) < 1.2 := by
  have h : Real.exp (1 / 6) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) (by rw [h]; norm_num at this ⊢; linarith)

lemma exp_144 : Real.exp (1 / 144) < 1.01 := by
  have h : Real.exp (1 / 144) ^ 144 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  exact lt_of_pow_lt_pow_left₀ 144 (by norm_num) (by rw [h]; norm_num at this ⊢; linarith)

lemma t1_arith (L n K : ℝ) (hn : 0 ≤ n) (hK3 : (n - 3) / 4 ≤ K) (hL0 : 0 ≤ L) (hL2 : L ^ 2 ≤ 16) :
    -(L / 4) + K * (-(L / 4) ^ 2 / 3) ≤ 1 / 4 + -(L ^ 2 * n) / 2304 := by
  have h1 : K * (-(L / 4) ^ 2 / 3) ≤ (n - 3) / 4 * (-(L / 4) ^ 2 / 3) :=
    mul_le_mul_of_nonpos_right hK3 (by nlinarith [sq_nonneg L])
  nlinarith [mul_nonneg hn (sq_nonneg L)]

lemma t2_arith (L n ℓ : ℝ) (hn : 0 ≤ n) (hℓ1 : (n - 1) / 2 ≤ ℓ) (hL2 : L ^ 2 ≤ 16) :
    L / 4 * (L * n / 48) + ℓ * (-(L / 4) ^ 2 / 3) ≤ 1 / 6 + -(L ^ 2 * n) / 2304 := by
  have h1 : ℓ * (-(L / 4) ^ 2 / 3) ≤ (n - 1) / 2 * (-(L / 4) ^ 2 / 3) :=
    mul_le_mul_of_nonpos_right hℓ1 (by nlinarith [sq_nonneg L])
  nlinarith [mul_nonneg hn (sq_nonneg L)]

lemma t3_exp (y D : ℝ) (hD : 0 < D) : -(y / D) * y + D * ((y / D) ^ 2 / 2) = -(y ^ 2 / (2 * D)) := by
  field_simp; ring

lemma t3_arith (L n D : ℝ) (hn : 1 ≤ n) (hD : 0 < D) (h2D : 2 * D ≤ n + 1) (hL2 : L ^ 2 ≤ 16) :
    -((L * n / 48) ^ 2 / (2 * D)) ≤ 1 / 144 + -(L ^ 2 * n) / 2304 := by
  have h1 : (L * n / 48) ^ 2 / (n + 1) ≤ (L * n / 48) ^ 2 / (2 * D) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2D
  have h2 : L ^ 2 * (n - 1) / 2304 ≤ (L * n / 48) ^ 2 / (n + 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg L]
  nlinarith

/-- **Lemma C**, first bound: for `n ≥ 8`, `K = ⌊n/4⌋`, `0 < λ = sn ≤ 4`,
`ℙ_s(V_L) ≤ 4 e^{-c₃ S²}` with `c₃ = 1/2304` and `S² = λ² n`. -/
theorem prob_VL (n : ℕ) (s : ℝ) (hn : 8 ≤ n) (hs : 0 < s) (hlam : s * n ≤ 4) :
    prob n s (Reversal.VL (n / 4)) ≤ 4 * Real.exp (-((s * n) ^ 2 * n) / 2304) := by
  classical
  set K := n / 4 with hK
  set ℓ := n / 2 with hℓ
  set L := s * n with hL
  set a := L / 4 with ha
  set y := L * n / 48 with hy
  set u := y / (n - ℓ : ℕ) with hu
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 < L := by positivity
  have hnℓ : 0 < n - ℓ := by omega
  have hnℓr : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast hnℓ
  have hu0 : 0 ≤ u := by positivity
  have hy0 : 0 ≤ y := by positivity
  set q := Saddle.q n s
  have hq := q_mem n s
  -- the list events
  set A1 : List Bool → Prop := fun l => ∃ j ≤ ℓ - K, Sl l (K + j) < 0
  set A2 : List Bool → Prop := fun l => (Sl l ℓ : ℝ) ≤ y
  set A3 : List Bool → Prop := fun l => ∃ j ≤ n - ℓ, ((Sl l (ℓ + j) - Sl l ℓ : ℤ) : ℝ) < -y
  have hcover : ∀ l : List Bool, (if ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0 then (1 : ℝ) else 0) ≤
      (if A1 l then 1 else 0) + (if A2 l then 1 else 0) + (if A3 l then 1 else 0) := by
    intro l
    by_cases h0 : ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0
    · by_cases h1 : A1 l
      · rw [if_pos h0, if_pos h1]; split_ifs <;> norm_num
      by_cases h2 : A2 l
      · rw [if_pos h0, if_pos h2]; split_ifs <;> norm_num
      have h3 : A3 l := by
        obtain ⟨k, hk1, hk2, hk3⟩ := h0
        by_cases hkℓ : k ≤ ℓ
        · exact absurd ⟨k - K, by omega, by rw [show K + (k - K) = k by omega]; exact hk3⟩ h1
        refine ⟨k - ℓ, by omega, ?_⟩
        rw [show ℓ + (k - ℓ) = k by omega]
        simp only [A2, not_le] at h2
        have : (Sl l k : ℝ) < 0 := by exact_mod_cast hk3
        push_cast; linarith
      rw [if_pos h0, if_neg h1, if_neg h2, if_pos h3]; norm_num
    · rw [if_neg h0]
      apply add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> norm_num
  rw [prob_list n s _ (fun l => ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0) (VL_iff n K)]
  have hsplit : ∑ l ∈ words (2 * n), wt q 0 l * (if ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0 then 1 else 0) ≤
      ∑ l ∈ words (2 * n), wt q 0 l * (if A1 l then 1 else 0) +
        ∑ l ∈ words (2 * n), wt q 0 l * (if A2 l then 1 else 0) +
          ∑ l ∈ words (2 * n), wt q 0 l * (if A3 l then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun l _ => by
      have := wt_nonneg q hq l 0; nlinarith [hcover l]
  -- the three bounds
  have hρ₀ : 0 ≤ Real.exp (-a ^ 2 / 3) := (Real.exp_pos _).le
  have hf0 : ∀ k < ℓ, q k * Real.exp (-a) + (1 - q k) * Real.exp a ≤ Real.exp (-a ^ 2 / 3) := by
    intro k hk; have := factor_early n s hs hlam k hk; simpa [ha, hL] using this
  have hf1 : ∀ k < ℓ, q k * Real.exp (-a) + (1 - q k) * Real.exp a ≤ 1 := by
    intro k hk
    exact (hf0 k hk).trans (by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg a])
  have b1 : ∑ l ∈ words (2 * n), wt q 0 l * (if A1 l then 1 else 0) ≤ Real.exp (-a) * Real.exp (-a ^ 2 / 3) ^ K := by
    rw [show 2 * n = K + ((ℓ - K) + (2 * n - ℓ)) by omega]
    exact bound_i q hq a _ (by positivity) hρ₀ K (ℓ - K) (2 * n - ℓ) (fun k hk => hf0 k (by omega))
      (fun k _ hk => hf1 k (by omega))
  have b2 : ∑ l ∈ words (2 * n), wt q 0 l * (if A2 l then 1 else 0) ≤ Real.exp (a * y) * Real.exp (-a ^ 2 / 3) ^ ℓ := by
    rw [show 2 * n = ℓ + (2 * n - ℓ) by omega]
    exact bound_ii q hq a _ y (by positivity) hρ₀ ℓ (2 * n - ℓ) hf0
  have b3 : ∑ l ∈ words (2 * n), wt q 0 l * (if A3 l then 1 else 0) ≤
      Real.exp (-u * y) * Real.exp (u ^ 2 / 2) ^ (n - ℓ) := by
    rw [show 2 * n = ℓ + ((n - ℓ) + n) by omega]
    exact bound_iii q hq u _ y hu0 (Real.one_le_exp (by positivity)) hy0 ℓ (n - ℓ) n
      (fun k _ hk => factor_late n s hs u hu0 k (by omega))
  -- the constants
  have hK3 : ((n : ℝ) - 3) / 4 ≤ K := by
    have : n ≤ 4 * K + 3 := by omega
    have : (n : ℝ) ≤ 4 * K + 3 := by exact_mod_cast this
    linarith
  have hℓ1 : ((n : ℝ) - 1) / 2 ≤ ℓ := by
    have : n ≤ 2 * ℓ + 1 := by omega
    have : (n : ℝ) ≤ 2 * ℓ + 1 := by exact_mod_cast this
    linarith
  have hnℓ' : (((n - ℓ : ℕ)) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have : n - ℓ ≤ (n + 1) / 2 := by omega
    have h' : 2 * (n - ℓ) ≤ n + 1 := by omega
    have : (2 : ℝ) * ((n - ℓ : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast h'
    linarith
  have hL2 : L ^ 2 ≤ 16 := by nlinarith
  set E := Real.exp (-(L ^ 2 * n) / 2304)
  have t1 : Real.exp (-a) * Real.exp (-a ^ 2 / 3) ^ K ≤ 1.3 * E := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    calc Real.exp (-a + K * (-a ^ 2 / 3)) ≤ Real.exp (1 / 4 + -(L ^ 2 * n) / 2304) :=
          Real.exp_le_exp.2 (t1_arith L n K (by positivity) hK3 hL0.le hL2)
      _ = Real.exp (1 / 4) * E := by rw [Real.exp_add]
      _ ≤ 1.3 * E := by gcongr; exact exp_quarter.le
  have t2 : Real.exp (a * y) * Real.exp (-a ^ 2 / 3) ^ ℓ ≤ 1.2 * E := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    calc Real.exp (a * y + ℓ * (-a ^ 2 / 3)) ≤ Real.exp (1 / 6 + -(L ^ 2 * n) / 2304) :=
          Real.exp_le_exp.2 (t2_arith L n ℓ (by positivity) hℓ1 hL2)
      _ = Real.exp (1 / 6) * E := by rw [Real.exp_add]
      _ ≤ 1.2 * E := by gcongr; exact exp_sixth.le
  have t3 : Real.exp (-u * y) * Real.exp (u ^ 2 / 2) ^ (n - ℓ) ≤ 1.01 * E := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hu, t3_exp y _ hnℓr]
    calc Real.exp (-(y ^ 2 / (2 * ((n - ℓ : ℕ) : ℝ)))) ≤ Real.exp (1 / 144 + -(L ^ 2 * n) / 2304) :=
          Real.exp_le_exp.2 (t3_arith L n _ (by linarith) hnℓr (by linarith) hL2)
      _ = Real.exp (1 / 144) * E := by rw [Real.exp_add]
      _ ≤ 1.01 * E := by gcongr; exact exp_144.le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc _ ≤ _ := hsplit
    _ ≤ 1.3 * E + 1.2 * E + 1.01 * E := by linarith [b1, b2, b3, t1, t2, t3]
    _ ≤ 4 * E := by nlinarith

/-- `ρ` preserves `ℙ_s`: `ℙ_s(A ∘ ρ) = ℙ_s(A)`. -/
theorem prob_rho (n : ℕ) (s : ℝ) (A : (Fin (2 * n) → Bool) → Prop) :
    prob n s (fun U => A (Reversal.rho U)) = prob n s A := by
  classical
  unfold prob
  have hinv : Function.Involutive (Reversal.rho (n := n)) := Reversal.rho_rho
  calc ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U * (if A (Reversal.rho U) then 1 else 0)
      = ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s (Reversal.rho U) * (if A (Reversal.rho U) then 1 else 0) :=
        sum_congr rfl fun U _ => by rw [Reversal.weight_rho]
    _ = ∑ V : Fin (2 * n) → Bool, ProductLaw.weight n s V * (if A V then 1 else 0) :=
        Fintype.sum_equiv hinv.toPerm _ _ (fun U => rfl)

/-- **Lemma C**, second bound: if moreover `S ≥ 3` (`S² = λ² n ≥ 9`), Harris's inequality gives
`ℙ_s(E'_K ∩ V_L) ≤ ℙ_s(E'_K) ℙ_s(V_L) ≤ 20 λ e^{-c₃ S²}`. -/
theorem prob_E1_VL (n : ℕ) (s : ℝ) (hn : 8 ≤ n) (hs : 0 < s) (hlam : s * n ≤ 4) (hS : 9 ≤ (s * n) ^ 2 * n) :
    prob n s (fun U => Reversal.E1 (n / 4) U ∧ Reversal.VL (n / 4) U) ≤
        prob n s (Reversal.E1 (n / 4)) * prob n s (Reversal.VL (n / 4)) ∧
      prob n s (fun U => Reversal.E1 (n / 4) U ∧ Reversal.VL (n / 4) U) ≤
        20 * (s * n) * Real.exp (-((s * n) ^ 2 * n) / 2304) := by
  classical
  set K := n / 4
  set q := Saddle.q n s
  have hq := q_mem n s
  set f : List Bool → ℝ := fun l => if nnB 0 (l.take K) = true then 1 else 0
  set g : List Bool → ℝ := fun l => if ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0 then 1 else 0
  have hf : Incr f := by
    intro l₁ l₂ h
    simp only [f]
    by_cases h1 : nnB 0 (l₁.take K) = true
    · rw [if_pos h1, if_pos (nnB_mono _ _ (List.forall₂_take K h) 0 0 le_rfl h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hg : Incr (fun l => -g l) := by
    intro l₁ l₂ h
    simp only [g]
    by_cases h2 : ∃ k, K < k ∧ k ≤ n ∧ Sl l₂ k < 0
    · obtain ⟨k, hk1, hk2, hk3⟩ := h2
      have h1 : ∃ k, K < k ∧ k ≤ n ∧ Sl l₁ k < 0 := ⟨k, hk1, hk2, lt_of_le_of_lt (Sl_mono l₁ l₂ h k) hk3⟩
      rw [if_pos h1, if_pos ⟨k, hk1, hk2, hk3⟩]
    · rw [if_neg h2]; split_ifs <;> norm_num
  have hE1 : ∀ U : Fin (2 * n) → Bool, Reversal.E1 K U ↔ nnB 0 ((List.ofFn U).take K) = true :=
    E1_iff n K (by omega)
  have h12 : prob n s (fun U => Reversal.E1 K U ∧ Reversal.VL K U) =
      ∑ l ∈ words (2 * n), wt q 0 l * (f l * g l) := by
    rw [prob_list n s _ (fun l => nnB 0 (l.take K) = true ∧ ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0)
      (fun U => by rw [hE1 U, VL_iff n K U])]
    refine sum_congr rfl fun l _ => ?_
    congr 1
    simp only [f, g]
    split_ifs <;> simp_all
  have h1 : prob n s (Reversal.E1 K) = ∑ l ∈ words (2 * n), wt q 0 l * f l := by
    rw [prob_list n s _ (fun l => nnB 0 (l.take K) = true) hE1]
    refine sum_congr rfl fun l _ => ?_
    congr 1; simp only [f]; split_ifs <;> simp_all
  have h2 : prob n s (Reversal.VL K) = ∑ l ∈ words (2 * n), wt q 0 l * g l := by
    rw [prob_list n s _ (fun l => ∃ k, K < k ∧ k ≤ n ∧ Sl l k < 0) (VL_iff n K)]
  have hharris : prob n s (fun U => Reversal.E1 K U ∧ Reversal.VL K U) ≤
      prob n s (Reversal.E1 K) * prob n s (Reversal.VL K) := by
    rw [h12, h1, h2]; exact harris q hq (2 * n) 0 f g hf hg
  refine ⟨hharris, ?_⟩
  -- ℙ(E'_K) ≤ λ + 4/√K ≤ 5λ, since λ²K ≥ λ²n/8 ≥ 9/8
  have hK1 : 1 ≤ K := by omega
  have hKn : 2 * K ≤ n := by omega
  have hE := prob_E1_le n s K hs hK1 hKn
  have hV := prob_VL n s hn hs hlam
  have hKr : (n : ℝ) / 8 ≤ K := by
    have : n ≤ 8 * K := by omega
    have : (n : ℝ) ≤ 8 * K := by exact_mod_cast this
    linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK1)
  have hlamK : 1 ≤ s * n * Real.sqrt K := by
    have h1 : 1 ≤ (s * n) ^ 2 * K := by nlinarith [sq_nonneg (s * n)]
    have h2 : (s * n * Real.sqrt K) ^ 2 = (s * n) ^ 2 * K := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (s * n * Real.sqrt K - 1), show 0 ≤ s * n * Real.sqrt K by positivity]
  have h4 : 4 / Real.sqrt K ≤ 4 * (s * n) := by rw [div_le_iff₀ hsK]; nlinarith
  have hV0 : 0 ≤ prob n s (Reversal.VL K) := by
    unfold prob; exact sum_nonneg fun U _ => mul_nonneg
      (by rw [weight_eq_wt]; exact wt_nonneg q hq _ 0) (by split_ifs <;> norm_num)
  have hE0 : 0 ≤ prob n s (Reversal.E1 K) := by
    unfold prob; exact sum_nonneg fun U _ => mul_nonneg
      (by rw [weight_eq_wt]; exact wt_nonneg q hq _ 0) (by split_ifs <;> norm_num)
  calc _ ≤ prob n s (Reversal.E1 K) * prob n s (Reversal.VL K) := hharris
    _ ≤ (5 * (s * n)) * (4 * Real.exp (-((s * n) ^ 2 * n) / 2304)) := by
        apply mul_le_mul (by linarith) hV hV0 (by positivity)
    _ = 20 * (s * n) * Real.exp (-((s * n) ^ 2 * n) / 2304) := by ring

/-- The same bounds with `(E''_K, V_R)` in place of `(E'_K, V_L)`, by the reversal `ρ`. -/
theorem prob_VR (n : ℕ) (s : ℝ) (K : ℕ) : prob n s (Reversal.VR K) = prob n s (Reversal.VL K) :=
  prob_rho n s (Reversal.VL K)

theorem prob_E2_VR (n : ℕ) (s : ℝ) (K : ℕ) :
    prob n s (fun U => Reversal.E2 K U ∧ Reversal.VR K U) =
      prob n s (fun U => Reversal.E1 K U ∧ Reversal.VL K U) :=
  prob_rho n s (fun V => Reversal.E1 K V ∧ Reversal.VL K V)

end Staircase.Violations
