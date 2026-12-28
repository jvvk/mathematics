import LeanProofs.FeldmanBandit.General

/-!
# General payoffs: strategies and the equivalence

A strategy chooses the next arm as a measurable function of the payoffs seen so far. Its expected
utility is the iterated integral over the payoff laws, and the posterior uses the densities of the two
laws with respect to their sum.
-/

open Finset MeasureTheory

namespace FeldmanBandit.General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A strategy: after `t` plays with payoffs `H 0, …, H (t-1)` it plays arm `π t H`. -/
abbrev Strategy (ι : Type*) := (t : ℕ) → (Fin t → ℝ) → ι

/-- The strategy that remains after the first payoff `x`. -/
def Strategy.after (π : Strategy ι) (x : ℝ) : Strategy ι := fun t H ↦ π (t + 1) (Fin.cons x H)

/-- Every decision is a measurable function of the payoffs. -/
def Meas (π : Strategy ι) : Prop := ∀ t (i : ι), MeasurableSet {H | π t H = i}

/-- Law of the payoff of arm `i` when `h` is special. -/
def law (F₁ F₂ : Measure ℝ) (h i : ι) : Measure ℝ := if h = i then F₁ else F₂

/-- Expected utility of `u` plus the total payoff of `n` plays when arm `h` is special. -/
noncomputable def expect (F₁ F₂ : Measure ℝ) (φ : ℝ → ℝ) (h : ι) : ℕ → Strategy ι → ℝ → ℝ
  | 0, _, u => φ u
  | n + 1, π, u => ∫ x, expect F₁ F₂ φ h n (π.after x) (u + x) ∂(law F₁ F₂ h (π 0 Fin.elim0))

/-- Unnormalised posterior after the payoffs `H`: the first payoff updates the weights, and the
remaining strategy continues with them. -/
noncomputable def posterior (F₁ F₂ : Measure ℝ) :
    (t : ℕ) → Strategy ι → (ι → ℝ) → (Fin t → ℝ) → ι → ℝ
  | 0, _, w, _ => w
  | t + 1, π, w, H =>
    posterior F₁ F₂ t (π.after (H 0)) (upd F₁ F₂ (π 0 Fin.elim0) (H 0) w) (Fin.tail H)

/-- `π` always plays an arm with the highest score `c * posterior`: for `c = 1` an arm most likely to
be special, for `c = -1` an arm least likely to be special. -/
def Myopic (F₁ F₂ : Measure ℝ) (c : ℝ) (w : ι → ℝ) (π : Strategy ι) : Prop :=
  ∀ t H, Fav c (π t H) (posterior F₁ F₂ t π w H)

variable {F₁ F₂ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] {φ : ℝ → ℝ} {C : ℝ}

instance (h i : ι) : IsProbabilityMeasure (law F₁ F₂ h i) := by unfold law; split_ifs <;> infer_instance

omit [Fintype ι] [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma Myopic.after {c : ℝ} {w : ι → ℝ} {π : Strategy ι} (h : Myopic F₁ F₂ c w π) (x : ℝ) :
    Myopic F₁ F₂ c (upd F₁ F₂ (π 0 Fin.elim0) x w) (π.after x) := fun t H ↦ by
  have := h (t + 1) (Fin.cons x H)
  simpa [posterior, Strategy.after] using this

omit [Fintype ι] [DecidableEq ι] in
lemma Meas.after {π : Strategy ι} (hπ : Meas π) (x : ℝ) : Meas (π.after x) := fun t i ↦
  (hπ (t + 1) i).preimage (f := fun H : Fin t → ℝ ↦ (Fin.cons x H : Fin (t + 1) → ℝ))
    (Measurable.of_eval fun k ↦ by refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp <;> fun_prop)

omit [Fintype ι] in
lemma abs_expect_le (hC : ∀ x, |φ x| ≤ C) (h : ι) (n : ℕ) :
    ∀ (π : Strategy ι) (u : ℝ), |expect F₁ F₂ φ h n π u| ≤ C := by
  induction n with
  | zero => intro π u; exact hC u
  | succ n ih =>
    intro π u
    have := norm_integral_le_of_norm_le_const (μ := law F₁ F₂ h (π 0 Fin.elim0))
      (f := fun x ↦ expect F₁ F₂ φ h n (π.after x) (u + x))
      (Filter.Eventually.of_forall fun x ↦ ih (π.after x) (u + x))
    simpa [expect] using this

/-- Expected utility depends measurably on parameters of the strategy. -/
lemma measurable_expect (hφ : Measurable φ) (h : ι) (n : ℕ) :
    ∀ {α : Type} [MeasurableSpace α] (P : α → Strategy ι) (g : α → ℝ), Measurable g →
      (∀ t (i : ι), MeasurableSet {q : α × (Fin t → ℝ) | P q.1 t q.2 = i}) →
      Measurable fun a ↦ expect F₁ F₂ φ h n (P a) (g a) := by
  induction n with
  | zero => intro α _ P g hg _; exact hφ.comp hg
  | succ n ih =>
    intro α _ P g hg hP
    have hi : ∀ i, MeasurableSet {a | P a 0 Fin.elim0 = i} := fun i ↦
      (hP 0 i).preimage (f := fun a ↦ (a, (Fin.elim0 : Fin 0 → ℝ))) (by fun_prop)
    have hm : ∀ i, Measurable fun a ↦
        ∫ x, expect F₁ F₂ φ h n ((P a).after x) (g a + x) ∂(law F₁ F₂ h i) := fun i ↦ by
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
        (f := fun q : α × ℝ ↦ expect F₁ F₂ φ h n ((P q.1).after q.2) (g q.1 + q.2)) ?_)
      refine (ih (α := α × ℝ) (fun q ↦ (P q.1).after q.2) (fun q ↦ g q.1 + q.2) (by fun_prop)
        fun t i ↦ ?_).stronglyMeasurable
      refine (hP (t + 1) i).preimage (f := fun q : (α × ℝ) × (Fin t → ℝ) ↦
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (t + 1) → ℝ))) (Measurable.prodMk (by fun_prop) ?_)
      exact Measurable.of_eval fun k ↦ by refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp <;> fun_prop
    have : (fun a ↦ expect F₁ F₂ φ h (n + 1) (P a) (g a)) = fun a ↦ ∑ i,
        {a | P a 0 Fin.elim0 = i}.indicator (fun a ↦
          ∫ x, expect F₁ F₂ φ h n ((P a).after x) (g a + x) ∂(law F₁ F₂ h i)) a := by
      funext a; simp [expect, Set.indicator_apply]
    rw [this]
    exact Finset.measurable_sum _ fun i _ ↦ (hm i).indicator (hi i)

lemma measurable_expect_after (hφ : Measurable φ) (h : ι) (n : ℕ) {π : Strategy ι} (hπ : Meas π)
    (u : ℝ) : Measurable fun x ↦ expect F₁ F₂ φ h n (π.after x) (u + x) :=
  measurable_expect hφ h n (fun x ↦ π.after x) (fun x ↦ u + x) (by fun_prop) fun t i ↦
    (hπ (t + 1) i).preimage (f := fun q : ℝ × (Fin t → ℝ) ↦ (Fin.cons q.1 q.2 : Fin (t + 1) → ℝ))
      (Measurable.of_eval fun k ↦ by refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp <;> fun_prop)

omit [Fintype ι] in
lemma integral_law (h i : ι) (g : ℝ → ℝ) :
    ∫ x, g x ∂(law F₁ F₂ h i) = ∫ x, dens F₁ F₂ i h x * g x ∂(F₁ + F₂) := by
  unfold law dens; split_ifs
  exacts [(integral_f₁ g).symm, (integral_f₂ g).symm]

lemma sum_expect_succ (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (w : ι → ℝ) {π : Strategy ι}
    (hπ : Meas π) (n : ℕ) (u : ℝ) :
    ∑ h, w h * expect F₁ F₂ φ h (n + 1) π u =
      ∫ x, ∑ h, upd F₁ F₂ (π 0 Fin.elim0) x w h * expect F₁ F₂ φ h n (π.after x) (u + x)
        ∂(F₁ + F₂) := by
  rw [integral_finsetSum]
  · refine sum_congr rfl fun h _ ↦ ?_
    rw [expect, integral_law, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [upd_apply]; ring
  · intro h _
    simp only [upd_apply]
    exact ((integrable_dens _ h).mul_const _).mul_bdd (c := C)
      (measurable_expect_after hφ h n hπ u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ abs_expect_le hC h n _ _)

lemma integrable_sum_expect (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (w : ι → ℝ) {π : Strategy ι}
    (hπ : Meas π) (n : ℕ) (u : ℝ) (i : ι) : Integrable (fun x ↦
      ∑ h, upd F₁ F₂ i x w h * expect F₁ F₂ φ h n (π.after x) (u + x)) (F₁ + F₂) := by
  refine integrable_finsetSum univ
    (f := fun h x ↦ upd F₁ F₂ i x w h * expect F₁ F₂ φ h n (π.after x) (u + x)) fun h _ ↦ ?_
  simp only [upd_apply]
  exact ((integrable_dens _ h).mul_const _).mul_bdd (c := C)
    (measurable_expect_after hφ h n hπ u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ abs_expect_le hC h n _ _)

variable [Nonempty ι]

/-- No strategy exceeds the Bellman value. -/
lemma sum_expect_le (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (n : ℕ) :
    ∀ (w : ι → ℝ), (∀ h, 0 ≤ w h) → ∀ (π : Strategy ι), Meas π → ∀ u,
      ∑ h, w h * expect F₁ F₂ φ h n π u ≤ value F₁ F₂ φ n u w := by
  induction n with
  | zero => intro w _ π _ u; simp [expect, value, mul_sum, mul_comm]
  | succ n ih =>
    intro w hw π hπ u
    rw [sum_expect_succ hφ hC w hπ, value_succ]
    refine le_trans ?_ (le_sup' (fun i ↦ act F₁ F₂ φ n u i w) (mem_univ (π 0 Fin.elim0)))
    exact integral_mono (integrable_sum_expect hφ hC w hπ n u _)
      (integrable_value hφ hC n u _ hw)
      fun x ↦ ih _ (upd_nonneg _ x hw) _ (hπ.after x) _

/-- A myopic strategy attains the Bellman value. -/
lemma sum_expect_eq {c : ℝ} (hc : c * c = 1) (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (hcond : ∀ u, 0 ≤ c * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂)) (n : ℕ) :
    ∀ (w : ι → ℝ), (∀ h, 0 ≤ w h) → ∀ (π : Strategy ι), Meas π → Myopic F₁ F₂ c w π → ∀ u,
      ∑ h, w h * expect F₁ F₂ φ h n π u = value F₁ F₂ φ n u w := by
  induction n with
  | zero => intro w _ π _ _ u; simp [expect, value, mul_sum, mul_comm]
  | succ n ih =>
    intro w hw π hπ hm u
    rw [sum_expect_succ hφ hC w hπ,
      sub_eq_zero.1 ((good hc hφ hC hcond n u).zero (π 0 Fin.elim0) w hw (hm 0 Fin.elim0)), act]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      ih _ (upd_nonneg _ x hw) _ (hπ.after x) (hm.after x) _)

/-- Sufficiency, for both orders of the arms (`c = 1` and `c = -1`). -/
theorem myopic_optimal {c : ℝ} (hc : c * c = 1) (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (hcond : ∀ u, 0 ≤ c * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂))
    {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) {π ρ : Strategy ι} (hπ : Meas π) (hρ : Meas ρ)
    (hm : Myopic F₁ F₂ c w π) (n : ℕ) (u : ℝ) :
    ∑ h, w h * expect F₁ F₂ φ h n ρ u ≤ ∑ h, w h * expect F₁ F₂ φ h n π u := by
  rw [sum_expect_eq hc hφ hC hcond n w hw π hπ hm u]
  exact sum_expect_le hφ hC n w hw ρ hρ u

omit [Nonempty ι] in
/-- A strategy that keeps playing `i` leaves the weight on `i` alone if it starts there. -/
lemma posterior_const (i : ι) (t : ℕ) : ∀ (w : ι → ℝ), (∀ h, 0 ≤ w h) → (∀ h, h ≠ i → w h = 0) →
    ∀ H : Fin t → ℝ, (∀ h, h ≠ i → posterior F₁ F₂ t (fun _ _ ↦ i) w H h = 0) ∧
      0 ≤ posterior F₁ F₂ t (fun _ _ ↦ i) w H i := by
  induction t with
  | zero => intro w hw h0 H; exact ⟨h0, hw i⟩
  | succ t ih =>
    intro w hw h0 H
    exact ih _ (upd_nonneg i _ hw) (fun h hh ↦ by rw [upd_apply, h0 h hh, mul_zero]) _

/-- **General payoffs.** With at least two arms, playing an arm most likely to be special is optimal
for every horizon, prior and initial fortune if and only if the special arm is the better choice for
a single play at every fortune. -/
theorem myopic_optimal_iff [Nontrivial ι] (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) :
    (∀ (n : ℕ) (w : ι → ℝ), (∀ h, 0 ≤ w h) → ∑ h, w h = 1 → ∀ (u : ℝ) (π ρ : Strategy ι),
      Meas π → Meas ρ → Myopic F₁ F₂ 1 w π →
      ∑ h, w h * expect F₁ F₂ φ h n ρ u ≤ ∑ h, w h * expect F₁ F₂ φ h n π u) ↔
    ∀ u, ∫ x, φ (u + x) ∂F₂ ≤ ∫ x, φ (u + x) ∂F₁ := by
  constructor
  · intro H u
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have mc : ∀ k : ι, Meas (fun _ _ ↦ k : Strategy ι) := fun k t l ↦ by
      by_cases e : k = l <;> simp [e]
    have nn : ∀ h, 0 ≤ (Pi.single i 1 : ι → ℝ) h := fun h ↦ by
      by_cases e : h = i
      · subst e; simp
      · simp [e]
    have := H 1 (Pi.single i 1) nn (by simp) u (fun _ _ ↦ i) (fun _ _ ↦ j) (mc i) (mc j) ?_
    · simpa [Pi.single_apply, expect, law, hij] using this
    · intro t G h
      obtain ⟨a, b⟩ := posterior_const (F₁ := F₁) (F₂ := F₂) i t (Pi.single i 1) nn
        (fun h hh ↦ by simp [hh]) G
      by_cases e : h = i
      · rw [e]
      · rw [a h e]; simpa using b
  · intro h n w hw _ u π ρ hπ hρ hm
    exact myopic_optimal (by norm_num) hφ hC (fun u ↦ by linarith [h u]) hw hπ hρ hm n u

end FeldmanBandit.General
