import Mathlib

/-!
# General payoffs: the induction

One arm has payoff law `F₁`, every other arm `F₂`. Weights `w` are the unnormalised posterior on which
arm is special; a payoff `x` multiplies them by densities with respect to `F₁ + F₂`. The utility `φ` of
the total payoff is bounded and measurable, not necessarily monotone. Arms are ranked by the score
`c * w h` with `c = 1` (most likely special first) or `c = -1` (least likely first).
-/

open Finset MeasureTheory

namespace FeldmanBandit.General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section order

/-- `i` has the highest score at `w`. -/
def Fav (c : ℝ) (i : ι) (w : ι → ℝ) : Prop := ∀ h, c * w h ≤ c * w i

/-- `w'` is worse for `j` than `w`: lower score for `j`, higher scores for all other arms. -/
def Worse (c : ℝ) (j : ι) (w w' : ι → ℝ) : Prop :=
  c * w' j ≤ c * w j ∧ ∀ h, h ≠ j → c * w h ≤ c * w' h

/-- `w` and `w'` agree except possibly at arms ranked no higher than `j` in both. -/
def Agree (c : ℝ) (j : ι) (w w' : ι → ℝ) : Prop :=
  w j = w' j ∧ ∀ h, w h = w' h ∨ (c * w h ≤ c * w j ∧ c * w' h ≤ c * w j)

omit [DecidableEq ι] in
lemma exists_fav [Nonempty ι] (c : ℝ) (w : ι → ℝ) : ∃ i, Fav c i w := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun h ↦ c * w h) univ_nonempty
  exact ⟨i, fun h ↦ hi h (mem_univ h)⟩

/-- Three properties of the regret `V - A j`. -/
structure Good (c : ℝ) (V : (ι → ℝ) → ℝ) (A : ι → (ι → ℝ) → ℝ) : Prop where
  zero : ∀ (j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav c j w → V w - A j w = 0
  mono : ∀ (j : ι) (w w' : ι → ℝ), (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) → Worse c j w w' →
    V w - A j w ≤ V w' - A j w'
  indep : ∀ (j : ι) (w w' : ι → ℝ), (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) → Agree c j w w' →
    V w - A j w = V w' - A j w'

/-- It is enough to compare weights that share a favoured arm. -/
lemma good_of_gain [Nonempty ι] {c : ℝ} {V : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ}
    (hV : ∀ w, V w = univ.sup' univ_nonempty fun i ↦ A i w)
    (G1 : ∀ (i j : ι) (w : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) → Fav c i w → A j w ≤ A i w)
    (G2 : ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) →
      Fav c i w → Fav c i w' → Worse c j w w' → A i w - A j w ≤ A i w' - A j w')
    (G3 : ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) →
      Fav c i w → Fav c i w' → c * w j < c * w i → Agree c j w w' →
      A i w - A j w = A i w' - A j w') : Good c V A := by
  have le : ∀ j w, A j w ≤ V w := fun j w ↦ by
    rw [hV]; exact le_sup' (fun i ↦ A i w) (mem_univ j)
  have val : ∀ (i : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav c i w → V w = A i w :=
    fun i w hw hi ↦ le_antisymm (by
      rw [hV]
      refine sup'_le _ _ fun j _ ↦ ?_
      by_cases e : i = j
      · rw [e]
      · exact G1 i j w e hw hi) (le i w)
  have Z : ∀ (j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav c j w → V w - A j w = 0 :=
    fun j w hw hj ↦ by rw [val j w hw hj, sub_self]
  have S : ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) →
      Fav c i w → Fav c i w' → Worse c j w w' → V w - A j w ≤ V w' - A j w' :=
    fun i j w w' hij hw hw' hi hi' hww ↦ by
      rw [val i w hw hi, val i w' hw' hi']; exact G2 i j w w' hij hw hw' hi hi' hww
  refine ⟨Z, ?_, ?_⟩
  · intro j w w' hw hw' ⟨h1, h2⟩
    by_cases hj : Fav c j w
    · rw [Z j w hw hj]; exact sub_nonneg.2 (le j w')
    obtain ⟨i, hi⟩ := exists_fav c w
    obtain ⟨k, hk⟩ := exists_fav c w'
    have hij : i ≠ j := by rintro rfl; exact hj hi
    have hkj : k ≠ j := by
      rintro rfl
      refine hj fun h ↦ ?_
      by_cases hh : h = k
      · rw [hh]
      · exact (h2 h hh).trans ((hk h).trans h1)
    let u : ℝ → ι → ℝ := fun t ↦ Function.update (Function.update w j (w' j)) k t
    have uj : ∀ t, u t j = w' j := fun t ↦ by simp [u, hkj.symm]
    have uk : ∀ t, u t k = t := fun t ↦ by simp [u]
    have uh : ∀ t h, h ≠ j → h ≠ k → u t h = w h := fun t h a b ↦ by simp [u, a, b]
    have nn : ∀ t, 0 ≤ t → ∀ h, 0 ≤ u t h := fun t ht h ↦ by
      by_cases e : h = k
      · rw [e, uk]; exact ht
      by_cases e' : h = j
      · rw [e', uj]; exact hw' j
      rw [uh t h e' e]; exact hw h
    have ui : u (w i) i = w i := by
      by_cases e : i = k
      · rw [e, uk]
      · exact uh _ i hij e
    have f1 : ∀ h, c * u (w i) h ≤ c * w i := fun h ↦ by
      by_cases e : h = k
      · rw [e, uk]
      by_cases e' : h = j
      · rw [e', uj]; exact h1.trans (hi j)
      rw [uh _ h e' e]; exact hi h
    have f2 : ∀ h, c * u (w' k) h ≤ c * w' k := fun h ↦ by
      by_cases e : h = k
      · rw [e, uk]
      by_cases e' : h = j
      · rw [e', uj]; exact hk j
      rw [uh _ h e' e]; exact (h2 h e').trans (hk h)
    have s1 := S i j w (u (w i)) hij hw (nn _ (hw i)) hi (fun h ↦ by rw [ui]; exact f1 h)
      ⟨by rw [uj]; exact h1, fun h hh ↦ by
        by_cases e : h = k
        · rw [e, uk]; exact hi k
        · rw [uh _ h hh e]⟩
    have s2 := S k j (u (w i)) (u (w' k)) hkj (nn _ (hw i)) (nn _ (hw' k))
      (fun h ↦ by rw [uk]; exact f1 h) (fun h ↦ by rw [uk]; exact f2 h)
      ⟨by rw [uj, uj], fun h hh ↦ by
        by_cases e : h = k
        · rw [e, uk, uk]; exact (h2 i hij).trans (hk i)
        · rw [uh _ h hh e, uh _ h hh e]⟩
    have s3 := S k j (u (w' k)) w' hkj (nn _ (hw' k)) hw' (fun h ↦ by rw [uk]; exact f2 h) hk
      ⟨by rw [uj], fun h hh ↦ by
        by_cases e : h = k
        · rw [e, uk]
        · rw [uh _ h hh e]; exact h2 h hh⟩
    exact s1.trans (s2.trans s3)
  · intro j w w' hw hw' ⟨h1, h2⟩
    by_cases hj : Fav c j w
    · rw [Z j w hw hj, Z j w' hw' fun h ↦ ?_]
      rw [← h1]
      rcases h2 h with e | e
      · rw [← e]; exact hj h
      · exact e.2
    obtain ⟨i, hi⟩ := exists_fav c w
    have hlt : c * w j < c * w i := by
      by_contra hc
      exact hj fun h ↦ (hi h).trans (not_lt.1 hc)
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    have ei : w i = w' i := (h2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)
    have hi' : Fav c i w' := fun h ↦ by
      rw [← ei]
      rcases h2 h with e | e
      · rw [← e]; exact hi h
      · exact e.2.trans hlt.le
    rw [val i w hw hi, val i w' hw' hi']
    exact G3 i j w w' hij hw hw' hi hi' hlt ⟨h1, h2⟩

/-- Multiply the weight of arm `i` by `p` and every other weight by `q`. -/
def play (p q : ℝ) (i : ι) (w : ι → ℝ) : ι → ℝ := fun h ↦ (if h = i then p else q) * w h

omit [Fintype ι] in
lemma play_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (i : ι) {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h : ι) : 0 ≤ play p q i w h := by
  unfold play; split_ifs <;> exact mul_nonneg ‹_› (hw h)

omit [Fintype ι] in
lemma play_comm (p q p' q' : ℝ) (i j : ι) (w : ι → ℝ) :
    play p q i (play p' q' j w) = play p' q' j (play p q i w) := by
  funext h; simp only [play]; ring

lemma scale_le {c p x y : ℝ} (hp : 0 ≤ p) (h : c * x ≤ c * y) : c * (p * x) ≤ c * (p * y) := by
  have := mul_le_mul_of_nonneg_left h hp
  linarith [mul_left_comm c p x, mul_left_comm c p y]

omit [Fintype ι] in
/-- The three comparisons of regrets after one play, for one fixed payoff. -/
lemma Good.step {c : ℝ} {V : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ} (H : Good c V A)
    (symm : ∀ (i j : ι) (w : ι → ℝ),
      V (w ∘ Equiv.swap i j) - A j (w ∘ Equiv.swap i j) = V w - A i w)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {i j : ι} (hij : i ≠ j) :
    (∀ w : ι → ℝ, (∀ h, 0 ≤ w h) → Fav c i w →
      V (play p q j w) - A i (play p q j w) ≤ V (play p q i w) - A j (play p q i w)) ∧
    (∀ w w' : ι → ℝ, (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) → Fav c i w → Fav c i w' → Worse c j w w' →
      V (play p q i w) - A j (play p q i w) ≤ V (play p q i w') - A j (play p q i w') ∧
      V (play p q j w') - A i (play p q j w') ≤ V (play p q j w) - A i (play p q j w)) ∧
    (∀ w w' : ι → ℝ, (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) → Fav c i w → Fav c i w' →
      c * w j < c * w i → Agree c j w w' →
      V (play p q i w) - A j (play p q i w) = V (play p q i w') - A j (play p q i w') ∧
      V (play p q j w) - A i (play p q j w) = V (play p q j w') - A i (play p q j w')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hi
    rw [← symm i j (play p q j w)]
    refine H.mono j _ _ (fun h ↦ play_nonneg hp hq j hw _) (play_nonneg hp hq i hw) ⟨?_, ?_⟩
    · simp only [Function.comp, Equiv.swap_apply_right, play, ite_eq_right hij,
        ite_eq_right hij.symm]
      exact scale_le hq (hi j)
    · intro h hh
      by_cases e : h = i
      · subst e
        simp only [Function.comp, Equiv.swap_apply_left, play, ite_true]
        exact scale_le hp (hi j)
      · simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne e hh, play, ite_eq_right e,
          ite_eq_right hh]
        exact le_rfl
  · intro w w' hw hw' hi hi' ⟨h1, h2⟩
    constructor
    · refine H.mono j _ _ (play_nonneg hp hq i hw) (play_nonneg hp hq i hw') ⟨?_, ?_⟩
      · simp only [play, ite_eq_right hij.symm]; exact scale_le hq h1
      · intro h hh; simp only [play]; split_ifs
        · exact scale_le hp (h2 h hh)
        · exact scale_le hq (h2 h hh)
    · let v : ι → ℝ := fun h ↦ if h = j then p * w' j else if h = i then q * w' i else q * w h
      have hv : ∀ h, 0 ≤ v h := fun h ↦ by
        simp only [v]; split_ifs
        exacts [mul_nonneg hp (hw' j), mul_nonneg hq (hw' i), mul_nonneg hq (hw h)]
      rw [H.indep i (play p q j w') v (play_nonneg hp hq j hw') hv ⟨by simp [v, play, hij], ?_⟩]
      · refine H.mono i _ _ hv (play_nonneg hp hq j hw) ⟨?_, ?_⟩
        · simp only [v, play, ite_eq_right hij, ite_true]; exact scale_le hq (h2 i hij)
        · intro h hh
          by_cases e : h = j
          · subst e; simp only [v, play, ite_true]; exact scale_le hp h1
          · simp only [v, play, ite_eq_right e, ite_eq_right hh]; exact le_rfl
      · intro h
        by_cases e : h = j
        · left; subst e; simp [v, play]
        by_cases e' : h = i
        · left; subst e'; simp [v, play, e]
        right
        simp only [v, play, ite_eq_right e, ite_eq_right e', ite_eq_right hij]
        exact ⟨scale_le hq (hi' h), scale_le hq ((h2 h e).trans (hi' h))⟩
  · intro w w' hw hw' hi hi' hlt ⟨h1, h2⟩
    have ei : w i = w' i := (h2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)
    constructor
    · refine H.indep j _ _ (play_nonneg hp hq i hw) (play_nonneg hp hq i hw')
        ⟨by simp only [play]; rw [h1], fun h ↦ ?_⟩
      by_cases e : h = i
      · left; subst e; simp only [play]; rw [ei]
      rcases h2 h with e' | e'
      · left; simp only [play]; rw [e']
      · right; simp only [play, ite_eq_right e, ite_eq_right hij.symm]
        exact ⟨scale_le hq e'.1, scale_le hq e'.2⟩
    · refine H.indep i _ _ (play_nonneg hp hq j hw) (play_nonneg hp hq j hw')
        ⟨by simp only [play]; rw [ei], fun h ↦ ?_⟩
      by_cases e : h = j
      · left; subst e; simp only [play]; rw [h1]
      right
      simp only [play, ite_eq_right e, ite_eq_right hij]
      exact ⟨scale_le hq (hi h), by rw [ei]; exact scale_le hq (hi' h)⟩

end order

/-! ### Densities, values and regrets -/

variable (F₁ F₂ : Measure ℝ)

/-- Density of the special law with respect to `F₁ + F₂`. -/
noncomputable def f₁ (x : ℝ) : ℝ := (F₁.rnDeriv (F₁ + F₂) x).toReal

/-- Density of the ordinary law with respect to `F₁ + F₂`. -/
noncomputable def f₂ (x : ℝ) : ℝ := (F₂.rnDeriv (F₁ + F₂) x).toReal

/-- Update of the weights when arm `i` is played and pays `x`. -/
noncomputable def upd (i : ι) (x : ℝ) (w : ι → ℝ) : ι → ℝ := play (f₁ F₁ F₂ x) (f₂ F₁ F₂ x) i w

variable [Nonempty ι]

/-- Bellman value with `n` plays left and total payoff `u` so far. -/
noncomputable def value (φ : ℝ → ℝ) : ℕ → ℝ → (ι → ℝ) → ℝ
  | 0, u, w => φ u * ∑ h, w h
  | n + 1, u, w => univ.sup' univ_nonempty fun i ↦
      ∫ x, value φ n (u + x) (upd F₁ F₂ i x w) ∂(F₁ + F₂)

/-- Play arm `i` now, then optimally for `n` further plays. -/
noncomputable def act (φ : ℝ → ℝ) (n : ℕ) (u : ℝ) (i : ι) (w : ι → ℝ) : ℝ :=
  ∫ x, value F₁ F₂ φ n (u + x) (upd F₁ F₂ i x w) ∂(F₁ + F₂)

variable {F₁ F₂} {φ : ℝ → ℝ}

lemma f₁_nonneg (x : ℝ) : 0 ≤ f₁ F₁ F₂ x := ENNReal.toReal_nonneg
lemma f₂_nonneg (x : ℝ) : 0 ≤ f₂ F₁ F₂ x := ENNReal.toReal_nonneg

@[fun_prop] lemma measurable_f₁ : Measurable (f₁ F₁ F₂) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal
@[fun_prop] lemma measurable_f₂ : Measurable (f₂ F₁ F₂) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [Fintype ι] [Nonempty ι] in
lemma upd_nonneg (i : ι) (x : ℝ) {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) (h : ι) :
    0 ≤ upd F₁ F₂ i x w h := play_nonneg (f₁_nonneg x) (f₂_nonneg x) i hw h

omit [Nonempty ι] in
lemma measurable_upd (i : ι) : Measurable fun p : ℝ × (ι → ℝ) ↦ upd F₁ F₂ i p.1 p.2 := by
  refine Measurable.of_eval fun h ↦ ?_
  unfold upd play
  split_ifs <;> fun_prop

variable [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]

lemma integral_f₁ (g : ℝ → ℝ) : ∫ x, f₁ F₁ F₂ x * g x ∂(F₁ + F₂) = ∫ x, g x ∂F₁ :=
  integral_toReal_rnDeriv_mul (Measure.AbsolutelyContinuous.rfl.add_right _)
lemma integral_f₂ (g : ℝ → ℝ) : ∫ x, f₂ F₁ F₂ x * g x ∂(F₁ + F₂) = ∫ x, g x ∂F₂ :=
  integral_toReal_rnDeriv_mul (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _)
omit [IsProbabilityMeasure F₂] in
lemma integrable_f₁ : Integrable (f₁ F₁ F₂) (F₁ + F₂) := Measure.integrable_toReal_rnDeriv
omit [IsProbabilityMeasure F₁] in
lemma integrable_f₂ : Integrable (f₂ F₁ F₂) (F₁ + F₂) := Measure.integrable_toReal_rnDeriv

/-- Density of arm `h` when arm `i` is played. -/
noncomputable def dens (F₁ F₂ : Measure ℝ) (i h : ι) (x : ℝ) : ℝ :=
  if h = i then f₁ F₁ F₂ x else f₂ F₁ F₂ x

omit [Fintype ι] [Nonempty ι] in
lemma integrable_dens (i h : ι) : Integrable (dens F₁ F₂ i h) (F₁ + F₂) := by
  unfold dens; split_ifs
  exacts [integrable_f₁, integrable_f₂]

omit [Fintype ι] [Nonempty ι] [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma dens_nonneg (i h : ι) (x : ℝ) : 0 ≤ dens F₁ F₂ i h x := by
  unfold dens; split_ifs
  exacts [f₁_nonneg x, f₂_nonneg x]

omit [Fintype ι] [Nonempty ι] in
lemma integral_dens (i h : ι) : ∫ x, dens F₁ F₂ i h x ∂(F₁ + F₂) = 1 := by
  unfold dens; split_ifs
  · simpa using integral_f₁ (F₁ := F₁) (F₂ := F₂) fun _ ↦ 1
  · simpa using integral_f₂ (F₁ := F₁) (F₂ := F₂) fun _ ↦ 1

omit [Fintype ι] [Nonempty ι] [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma upd_apply (i h : ι) (x : ℝ) (w : ι → ℝ) : upd F₁ F₂ i x w h = dens F₁ F₂ i h x * w h := rfl

lemma measurable_value (hφ : Measurable φ) (n : ℕ) :
    Measurable fun p : ℝ × (ι → ℝ) ↦ value F₁ F₂ φ n p.1 p.2 := by
  induction n with
  | zero => simp only [value]; fun_prop
  | succ n ih =>
    have : (fun p : ℝ × (ι → ℝ) ↦ value F₁ F₂ φ (n + 1) p.1 p.2) = univ.sup' univ_nonempty
        fun i (p : ℝ × (ι → ℝ)) ↦ ∫ x, value F₁ F₂ φ n (p.1 + x) (upd F₁ F₂ i x p.2) ∂(F₁ + F₂) := by
      funext p; simp only [value, Finset.sup'_apply]
    rw [this]
    refine Finset.measurable_sup' _ fun i _ ↦ ?_
    refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
      (f := fun q : (ℝ × (ι → ℝ)) × ℝ ↦ value F₁ F₂ φ n (q.1.1 + q.2) (upd F₁ F₂ i q.2 q.1.2)) ?_)
    refine Measurable.stronglyMeasurable (ih.comp (Measurable.prodMk (by fun_prop) ?_))
    exact (measurable_upd i).comp (by fun_prop : Measurable fun q : (ℝ × (ι → ℝ)) × ℝ ↦ (q.2, q.1.2))

omit [Nonempty ι] in
lemma integrable_sum_upd (i : ι) (w : ι → ℝ) (C : ℝ) :
    Integrable (fun x ↦ C * ∑ h, upd F₁ F₂ i x w h) (F₁ + F₂) := by
  have : Integrable (fun x ↦ ∑ h, dens F₁ F₂ i h x * w h) (F₁ + F₂) :=
    integrable_finsetSum univ (f := fun h x ↦ dens F₁ F₂ i h x * w h)
      fun h _ ↦ (integrable_dens i h).mul_const (w h)
  exact this.const_mul C

omit [Nonempty ι] in
lemma integral_sum_upd (i : ι) (w : ι → ℝ) (C : ℝ) :
    ∫ x, C * ∑ h, upd F₁ F₂ i x w h ∂(F₁ + F₂) = C * ∑ h, w h := by
  rw [integral_const_mul, integral_finsetSum]
  · congr 1; refine sum_congr rfl fun h _ ↦ ?_
    simp only [upd_apply, integral_mul_const, integral_dens, one_mul]
  · intro h _; simp only [upd_apply]; exact (integrable_dens i h).mul_const _

variable {C : ℝ}

lemma measurable_value_upd (hφ : Measurable φ) (n : ℕ) (u : ℝ) (i : ι) (w : ι → ℝ) :
    Measurable fun x ↦ value F₁ F₂ φ n (u + x) (upd F₁ F₂ i x w) :=
  (measurable_value hφ n).comp (Measurable.prodMk (by fun_prop)
    ((measurable_upd i).comp (by fun_prop : Measurable fun x : ℝ ↦ (x, w))))

lemma abs_value_le (hC : ∀ x, |φ x| ≤ C) (n : ℕ) :
    ∀ (u : ℝ) (w : ι → ℝ), (∀ h, 0 ≤ w h) → |value F₁ F₂ φ n u w| ≤ C * ∑ h, w h := by
  induction n with
  | zero =>
    intro u w hw
    simp only [value, abs_mul, abs_of_nonneg (sum_nonneg fun h _ ↦ hw h)]
    exact mul_le_mul_of_nonneg_right (hC u) (sum_nonneg fun h _ ↦ hw h)
  | succ n ih =>
    intro u w hw
    have key : ∀ i, |act F₁ F₂ φ n u i w| ≤ C * ∑ h, w h := fun i ↦ by
      rw [← integral_sum_upd (F₁ := F₁) (F₂ := F₂) i w C, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (integrable_sum_upd i w C)
        (Filter.Eventually.of_forall fun x ↦ ih _ _ (upd_nonneg i x hw))
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) fun i ↦ act F₁ F₂ φ n u i w
    have : value F₁ F₂ φ (n + 1) u w = act F₁ F₂ φ n u i w := hi
    rw [this]; exact key i

lemma integrable_value (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (u : ℝ) (i : ι)
    {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) :
    Integrable (fun x ↦ value F₁ F₂ φ n (u + x) (upd F₁ F₂ i x w)) (F₁ + F₂) :=
  (integrable_sum_upd i w C).mono' (measurable_value_upd hφ n u i w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ abs_value_le hC n _ _ (upd_nonneg i x hw))

omit [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma value_succ (n : ℕ) (u : ℝ) (w : ι → ℝ) :
    value F₁ F₂ φ (n + 1) u w = univ.sup' univ_nonempty fun i ↦ act F₁ F₂ φ n u i w := rfl

omit [Fintype ι] [Nonempty ι] [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma upd_perm (σ : Equiv.Perm ι) (i : ι) (x : ℝ) (w : ι → ℝ) :
    upd F₁ F₂ i x (w ∘ σ) = upd F₁ F₂ (σ i) x w ∘ σ := by
  funext h; simp [upd, play]

omit [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma value_perm (σ : Equiv.Perm ι) (n : ℕ) :
    ∀ (u : ℝ) (w : ι → ℝ), value F₁ F₂ φ n u (w ∘ σ) = value F₁ F₂ φ n u w := by
  induction n with
  | zero => intro u w; simp only [value, Function.comp]; rw [Equiv.sum_comp σ w]
  | succ n ih =>
    intro u w
    have key : ∀ i, act F₁ F₂ φ n u i (w ∘ σ) = act F₁ F₂ φ n u (σ i) w := by
      intro i; simp only [act, upd_perm, ih]
    rw [value_succ, value_succ]
    apply le_antisymm
    · exact sup'_le _ _ fun i _ ↦ by
        rw [key]; exact le_sup' (fun i ↦ act F₁ F₂ φ n u i w) (mem_univ _)
    · refine sup'_le _ _ fun i _ ↦ ?_
      have := le_sup' (fun i ↦ act F₁ F₂ φ n u i (w ∘ σ)) (mem_univ (σ.symm i))
      rwa [key, σ.apply_symm_apply] at this

omit [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] in
lemma act_perm (σ : Equiv.Perm ι) (n : ℕ) (u : ℝ) (i : ι) (w : ι → ℝ) :
    act F₁ F₂ φ n u i (w ∘ σ) = act F₁ F₂ φ n u (σ i) w := by
  simp only [act, upd_perm, value_perm]

lemma integrable_act (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (u : ℝ) (i j : ι)
    {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) :
    Integrable (Function.uncurry fun x y ↦
      value F₁ F₂ φ n (u + x + y) (upd F₁ F₂ j y (upd F₁ F₂ i x w)))
      ((F₁ + F₂).prod (F₁ + F₂)) := by
  have hg : Integrable (fun p : ℝ × ℝ ↦ C * ∑ h, dens F₁ F₂ i h p.1 * dens F₁ F₂ j h p.2 * w h)
      ((F₁ + F₂).prod (F₁ + F₂)) := by
    have : Integrable (fun p : ℝ × ℝ ↦ ∑ h, dens F₁ F₂ i h p.1 * dens F₁ F₂ j h p.2 * w h)
        ((F₁ + F₂).prod (F₁ + F₂)) :=
      integrable_finsetSum univ (f := fun h (p : ℝ × ℝ) ↦ dens F₁ F₂ i h p.1 * dens F₁ F₂ j h p.2 * w h)
        fun h _ ↦ ((integrable_dens i h).mul_prod (integrable_dens j h)).mul_const (w h)
    exact this.const_mul C
  refine hg.mono' (Measurable.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun p ↦ ?_)
  · refine (measurable_value hφ n).comp (Measurable.prodMk (by fun_prop) ?_)
    exact (measurable_upd j).comp (Measurable.prodMk measurable_snd
      ((measurable_upd i).comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, w))))
  · refine (abs_value_le hC n _ _ (upd_nonneg j _ (upd_nonneg i _ hw))).trans_eq ?_
    congr 1; refine sum_congr rfl fun h _ ↦ ?_
    simp only [upd_apply]; ring

/-- The interchange identity. -/
lemma act_sub_act (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (u : ℝ) (i j : ι)
    {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) :
    act F₁ F₂ φ (n + 1) u i w - act F₁ F₂ φ (n + 1) u j w =
      (∫ x, (value F₁ F₂ φ (n + 1) (u + x) (upd F₁ F₂ i x w)
          - act F₁ F₂ φ n (u + x) j (upd F₁ F₂ i x w)) ∂(F₁ + F₂))
      - ∫ x, (value F₁ F₂ φ (n + 1) (u + x) (upd F₁ F₂ j x w)
          - act F₁ F₂ φ n (u + x) i (upd F₁ F₂ j x w)) ∂(F₁ + F₂) := by
  have I : ∀ i j : ι, Integrable (fun x ↦ act F₁ F₂ φ n (u + x) j (upd F₁ F₂ i x w)) (F₁ + F₂) :=
    fun i j ↦ (integrable_act hφ hC n u i j hw).integral_prod_left
  have sw : ∫ x, act F₁ F₂ φ n (u + x) j (upd F₁ F₂ i x w) ∂(F₁ + F₂)
      = ∫ x, act F₁ F₂ φ n (u + x) i (upd F₁ F₂ j x w) ∂(F₁ + F₂) := by
    simp only [act]
    rw [integral_integral_swap (integrable_act hφ hC n u i j hw)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [upd]
    rw [play_comm, add_right_comm]
  rw [integral_sub (integrable_value hφ hC (n + 1) u i hw) (I i j),
    integral_sub (integrable_value hφ hC (n + 1) u j hw) (I j i), sw]
  simp only [act]; ring

lemma act_zero (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (u : ℝ) (i j : ι) (w : ι → ℝ) :
    act F₁ F₂ φ 0 u i w - act F₁ F₂ φ 0 u j w =
      (w i - w j) * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂) := by
  have b : ∀ g : ℝ → ℝ, Integrable g (F₁ + F₂) → Integrable (fun x ↦ g x * φ (u + x)) (F₁ + F₂) :=
    fun g hg ↦ hg.mul_bdd (c := C)
      (hφ.comp (measurable_const.add measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC _)
  have e : ∀ k, act F₁ F₂ φ 0 u k w = (∑ h, w h) * ∫ x, φ (u + x) ∂F₂
      + w k * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂) := by
    intro k
    have : ∀ x, value F₁ F₂ φ 0 (u + x) (upd F₁ F₂ k x w) =
        (∑ h, w h) * (f₂ F₁ F₂ x * φ (u + x))
          + w k * (f₁ F₁ F₂ x * φ (u + x) - f₂ F₁ F₂ x * φ (u + x)) := by
      intro x
      have : ∀ h, upd F₁ F₂ k x w h = f₂ F₁ F₂ x * w h
          + (if h = k then (f₁ F₁ F₂ x - f₂ F₁ F₂ x) * w h else 0) := by
        intro h; unfold upd play; split_ifs <;> ring
      simp only [value, this, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]; ring
    have I₂ := b _ (integrable_f₂ (F₁ := F₁) (F₂ := F₂))
    have I₁₂ : Integrable (fun x ↦ f₁ F₁ F₂ x * φ (u + x) - f₂ F₁ F₂ x * φ (u + x)) (F₁ + F₂) :=
      (b _ integrable_f₁).sub I₂
    simp only [act, this]
    rw [integral_add (I₂.const_mul _) (I₁₂.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub (b _ integrable_f₁) (b _ integrable_f₂), integral_f₁,
      integral_f₂]
  rw [e, e]; ring

/-- The induction. `hcond` with `c = 1` is condition (ii) of the paper, with `c = -1` its reverse. -/
theorem good {c : ℝ} (hc : c * c = 1) (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (hcond : ∀ u, 0 ≤ c * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂)) (n : ℕ) :
    ∀ u, Good c (value F₁ F₂ φ (n + 1) u) (act F₁ F₂ φ n u : ι → (ι → ℝ) → ℝ) := by
  induction n with
  | zero =>
    intro u
    have e : ∀ (i j : ι) (w : ι → ℝ), act F₁ F₂ φ 0 u i w - act F₁ F₂ φ 0 u j w =
        (c * w i - c * w j) * (c * (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂)) := fun i j w ↦ by
      rw [act_zero hφ hC]; linear_combination (-(w i - w j) *
        (∫ x, φ (u + x) ∂F₁ - ∫ x, φ (u + x) ∂F₂)) * hc
    refine good_of_gain (fun w ↦ value_succ 0 u w) ?_ ?_ ?_
    · intro i j w _ _ hi
      have := mul_nonneg (sub_nonneg.2 (hi j)) (hcond u)
      rw [← e] at this; linarith
    · intro i j w w' hij _ _ _ _ h
      rw [e, e]
      exact mul_le_mul_of_nonneg_right (by linarith [h.1, h.2 i hij]) (hcond u)
    · intro i j w w' _ _ _ _ _ hlt h
      rw [e, e, ← h.1, (h.2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)]
  | succ n ih =>
    intro u
    have st := fun (x : ℝ) {i j : ι} (hij : i ≠ j) ↦ (ih (u + x)).step
      (fun i j w ↦ by rw [value_perm, act_perm, Equiv.swap_apply_right])
      (f₁_nonneg (F₁ := F₁) (F₂ := F₂) x) (f₂_nonneg (F₁ := F₁) (F₂ := F₂) x) hij
    have I : ∀ (i j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Integrable (fun x ↦
        value F₁ F₂ φ (n + 1) (u + x) (upd F₁ F₂ i x w)
          - act F₁ F₂ φ n (u + x) j (upd F₁ F₂ i x w)) (F₁ + F₂) := fun i j w hw ↦
      (integrable_value hφ hC (n + 1) u i hw).sub
        (integrable_act hφ hC n u i j hw).integral_prod_left
    refine good_of_gain (fun w ↦ value_succ (n + 1) u w) ?_ ?_ ?_
    · intro i j w hij hw hi
      rw [← sub_nonneg, act_sub_act hφ hC n u i j hw, sub_nonneg]
      exact integral_mono (I j i w hw) (I i j w hw) fun x ↦ (st x hij).1 w hw hi
    · intro i j w w' hij hw hw' hi hi' h
      rw [act_sub_act hφ hC n u i j hw, act_sub_act hφ hC n u i j hw']
      exact sub_le_sub
        (integral_mono (I i j w hw) (I i j w' hw') fun x ↦ ((st x hij).2.1 w w' hw hw' hi hi' h).1)
        (integral_mono (I j i w' hw') (I j i w hw) fun x ↦ ((st x hij).2.1 w w' hw hw' hi hi' h).2)
    · intro i j w w' hij hw hw' hi hi' hlt h
      rw [act_sub_act hφ hC n u i j hw, act_sub_act hφ hC n u i j hw']
      congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exacts [((st x hij).2.2 w w' hw hw' hi hi' hlt h).1,
        ((st x hij).2.2 w w' hw hw' hi hi' hlt h).2]

end FeldmanBandit.General
