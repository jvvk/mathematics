/-
Staircase unimodality, concentration under `E_K` (paper: Lemma `lem:concentration`, Section 8).

* `hoeffding_bern`: Hoeffding's lemma for a Bernoulli variable, `p e^{u(1-p)} + (1-p) e^{-up} ≤ e^{u²/8}`, from
  Mathlib's measure-theoretic Hoeffding lemma (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) applied to the
  Bernoulli law `Ber(true, false, p)`.
* `tilt`: exponential tilting of independent coins. `wt_p(l) e^{t Y(l)} = (∏ z_j) wt_{p̃}(l)` with
  `Y = ∑_j w_j (U_j - p_j)`, `z_j = 𝔼 e^{t w_j (U_j - p_j)}`; the tilted coin `p̃_j` has logit `logit(p_j) + t w_j`.
* `block_bound`: for a block of `K` coins with logits `≤ λ` and `|w_j| ≤ 1`, `|t| ≤ λ`:
  `𝔼[e^{tY}; walk ≥ 0] ≤ e^{Kt²/8} (λ + |t| + 4/√K)`.
-/
import Mathlib
import LeanProofs.Staircase.Violations

namespace Staircase.Concentration

open Finset Staircase.Reflection Staircase.QChain Staircase.Survival Staircase.SurvivalB
open MeasureTheory ProbabilityTheory

/-! ## Hoeffding's lemma for one coin -/

theorem hoeffding_bern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    p * Real.exp (u * (1 - p)) + (1 - p) * Real.exp (u * -p) ≤ Real.exp (u ^ 2 / 8) := by
  set P : unitInterval := ⟨p, hp0, hp1⟩
  set X : Bool → ℝ := fun b => (if b then 1 else 0) - p
  have hm : AEMeasurable X (bernoulliMeasure true false P) := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂(bernoulliMeasure true false P), X b ∈ Set.Icc (-p) (1 - p) :=
    Filter.Eventually.of_forall fun b => by cases b <;> simp [X] <;> linarith
  have hc : ∫ b, X b ∂(bernoulliMeasure true false P) = 0 := by
    rw [integral_bernoulliMeasure]; simp [X, P]; ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc).mgf_le u
  have hmgf : mgf X (bernoulliMeasure true false P) u = p * Real.exp (u * (1 - p)) + (1 - p) * Real.exp (u * -p) := by
    unfold mgf; rw [integral_bernoulliMeasure]; simp [X, P]
  rw [hmgf] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ‖(1 - p) - -p‖₊ = 1 := by rw [show (1 - p) - -p = (1 : ℝ) by ring]; simp
  rw [this]; push_cast; ring

/-! ## Exponential tilting -/

/-- `Y = ∑_j w_j (U_j - p_j)` over the letters of `l`, first index `i`. -/
noncomputable def Y (p w : ℕ → ℝ) : ℕ → List Bool → ℝ
  | _, [] => 0
  | i, b :: l => w i * ((if b then 1 else 0) - p i) + Y p w (i + 1) l

/-- `z_j = 𝔼 e^{t w_j (U_j - p_j)}`. -/
noncomputable def z (p w : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  p j * Real.exp (t * w j * (1 - p j)) + (1 - p j) * Real.exp (t * w j * -p j)

/-- The tilted coin. -/
noncomputable def pt (p w : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ := p j * Real.exp (t * w j * (1 - p j)) / z p w t j

lemma z_pos (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (t : ℝ) (j : ℕ) : 0 < z p w t j := by
  unfold z; have := hp j; nlinarith [Real.exp_pos (t * w j * (1 - p j)), Real.exp_pos (t * w j * -p j),
    mul_pos this.1 (Real.exp_pos (t * w j * (1 - p j)))]

lemma one_sub_pt (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (t : ℝ) (j : ℕ) :
    1 - pt p w t j = (1 - p j) * Real.exp (t * w j * -p j) / z p w t j := by
  have := z_pos p w hp t j
  unfold pt; field_simp; unfold z; ring

lemma pt_mem (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (t : ℝ) (j : ℕ) : 0 ≤ pt p w t j ∧ pt p w t j ≤ 1 := by
  have hz := z_pos p w hp t j
  have h1 := one_sub_pt p w hp t j
  have hpj := hp j
  refine ⟨div_nonneg (mul_nonneg hpj.1.le (Real.exp_pos _).le) hz.le, ?_⟩
  have : 0 ≤ 1 - pt p w t j := by
    rw [h1]; exact div_nonneg (mul_nonneg (by linarith [hpj.2]) (Real.exp_pos _).le) hz.le
  linarith

/-- **Tilting identity** `wt_p(l) e^{tY(l)} = (∏_{j<|l|} z_{i+j}) wt_{p̃}(l)`. -/
theorem tilt (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (t : ℝ) :
    ∀ (l : List Bool) (i : ℕ), wt p i l * Real.exp (t * Y p w i l) =
      (∏ j ∈ range l.length, z p w t (i + j)) * wt (pt p w t) i l := by
  intro l
  induction l with
  | nil => intro i; simp [wt, Y]
  | cons b l ih =>
    intro i
    simp only [wt, Y, List.length_cons]
    rw [prod_range_succ', show i + 0 = i by ring]
    have hz := z_pos p w hp t i
    have e : ∀ j ∈ range l.length, z p w t (i + (j + 1)) = z p w t (i + 1 + j) := fun j _ => by ring_nf
    rw [prod_congr rfl e]
    rw [mul_add, Real.exp_add]
    have hih := ih (i + 1)
    calc _ = ((if b = true then p i else 1 - p i) * Real.exp (t * (w i * ((if b = true then 1 else 0) - p i)))) *
            (wt p (i + 1) l * Real.exp (t * Y p w (i + 1) l)) := by ring
      _ = ((if b = true then p i else 1 - p i) * Real.exp (t * (w i * ((if b = true then 1 else 0) - p i)))) *
            ((∏ j ∈ range l.length, z p w t (i + 1 + j)) * wt (pt p w t) (i + 1) l) := by rw [hih]
      _ = _ := ?_
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [one_sub_pt p w hp t i]
      field_simp <;> ring_nf
    · simp only [ite_true]
      unfold pt
      field_simp <;> ring_nf

/-- `∏ z_j ≤ e^{Kt²/8}` when `|w_j| ≤ 1`. -/
lemma prod_z_le (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (hw : ∀ k, |w k| ≤ 1) (t : ℝ) (i K : ℕ) :
    ∏ j ∈ range K, z p w t (i + j) ≤ Real.exp (K * t ^ 2 / 8) := by
  have h1 : ∀ j ∈ range K, z p w t (i + j) ≤ Real.exp (t ^ 2 / 8) := by
    intro j _
    have hh := hoeffding_bern (p (i + j)) (hp (i + j)).1.le (hp (i + j)).2.le (t * w (i + j))
    unfold z
    refine hh.trans (Real.exp_le_exp.2 ?_)
    have : (t * w (i + j)) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]; have := sq_le_one_iff_abs_le_one (w (i + j)) |>.2 (hw _); nlinarith [sq_nonneg t]
    linarith
  calc ∏ j ∈ range K, z p w t (i + j) ≤ ∏ _j ∈ range K, Real.exp (t ^ 2 / 8) :=
        Finset.prod_le_prod₀ (fun j _ => (z_pos p w hp t (i + j)).le) h1
    _ = Real.exp (K * t ^ 2 / 8) := by
        rw [prod_const, card_range, ← Real.exp_nat_mul]; ring_nf

/-- The tilted coin as a logistic function: if `p = 1/(1+e^{-L})` then `p̃ = 1/(1+e^{-(L + tw)})`. -/
lemma pt_logit (p w : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (t : ℝ) (j : ℕ) (L : ℝ)
    (hL : p j = 1 / (1 + Real.exp (-L))) : pt p w t j = 1 / (1 + Real.exp (-(L + t * w j))) := by
  have hz := z_pos p w hp t j
  unfold pt z
  rw [hL]
  have h1 : (0 : ℝ) < 1 + Real.exp (-L) := by positivity
  have e1 : 1 - 1 / (1 + Real.exp (-L)) = Real.exp (-L) / (1 + Real.exp (-L)) := by field_simp; ring
  rw [e1]
  have e2 : Real.exp (-(L + t * w j)) = Real.exp (-L) * Real.exp (t * w j * -(1 / (1 + Real.exp (-L)))) /
      Real.exp (t * w j * (1 - 1 / (1 + Real.exp (-L)))) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; field_simp; ring
  rw [e2]
  have := Real.exp_pos (t * w j * (1 - 1 / (1 + Real.exp (-L))))
  have := Real.exp_pos (t * w j * -(1 / (1 + Real.exp (-L))))
  have := Real.exp_pos (-L)
  field_simp
  ring

/-! ## The block bound -/

/-- **Block bound.** For coins `p_j = 1/(1+e^{-L_j})`, `j < K`, with `L_j ≤ λ`, weights `|w_j| ≤ 1`, `|t| ≤ λ`
and `K ≥ 1`: `𝔼[e^{tY}; S_k ≥ 0, k ≤ K] ≤ e^{Kt²/8} (λ + |t| + 4/√K)`. -/
theorem block_bound (p w L : ℕ → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1) (hw : ∀ k, |w k| ≤ 1) (lam t : ℝ)
    (K : ℕ) (hK : 1 ≤ K) (hL : ∀ j < K, p j = 1 / (1 + Real.exp (-L j)) ∧ L j ≤ lam) (ht : |t| ≤ lam) :
    ∑ l ∈ words K, wt p 0 l * (Real.exp (t * Y p w 0 l) * (if nnB 0 l = true then 1 else 0)) ≤
      Real.exp (K * t ^ 2 / 8) * (lam + |t| + 4 / Real.sqrt K) := by
  have hlam0 : 0 ≤ lam := (abs_nonneg t).trans ht
  -- tilt
  have e1 : ∀ l ∈ words K, wt p 0 l * (Real.exp (t * Y p w 0 l) * (if nnB 0 l = true then 1 else 0)) =
      (∏ j ∈ range K, z p w t (0 + j)) * (wt (pt p w t) 0 l * (if nnB 0 l = true then 1 else 0)) := by
    intro l hl
    rw [← mul_assoc, tilt p w hp t l 0, (mem_words _ _).1 hl]; ring
  rw [sum_congr rfl e1, ← mul_sum]
  have hZ := prod_z_le p w hp hw t 0 K
  have hZ0 : 0 ≤ ∏ j ∈ range K, z p w t (0 + j) := prod_nonneg fun j _ => (z_pos p w hp t _).le
  -- the tilted survival probability, against the homogeneous walk with logit lam + |t|
  set a := lam + |t|
  set q := 1 / (1 + Real.exp (-a))
  set p' : ℕ → ℝ := fun k => if k < K then pt p w t k else q
  have hq : 0 ≤ q ∧ q ≤ 1 := by
    have := Real.exp_pos (-a); exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hp' : ∀ k, 0 ≤ p' k ∧ p' k ≤ 1 := fun k => by
    simp only [p']; split_ifs
    · exact pt_mem p w hp t k
    · exact hq
  have hsv : sv (pt p w t) 0 0 K = sv p' 0 0 K := by
    unfold sv
    refine sum_congr rfl fun l hl => ?_
    rw [wt_congr (pt p w t) p' l 0 (fun k _ hk => by
      rw [(mem_words _ _).1 hl] at hk; simp [p', show k < K by omega])]
  have hcmp : ∀ k, p' k ≤ q := by
    intro k
    simp only [p']
    split_ifs with hk
    · obtain ⟨hLk, hLlam⟩ := hL k hk
      rw [pt_logit p w hp t k (L k) hLk]
      apply one_div_le_one_div_of_le (by positivity)
      have : -a ≤ -(L k + t * w k) := by
        have : t * w k ≤ |t| := by
          calc t * w k ≤ |t * w k| := le_abs_self _
            _ = |t| * |w k| := abs_mul _ _
            _ ≤ |t| * 1 := by gcongr; exact hw k
            _ = |t| := mul_one _
        simp only [a]; linarith
      linarith [Real.exp_le_exp.2 this]
    · exact le_rfl
  have h1 := sv_le_const p' hp' q hq hcmp K 0 0 0
  have h2 := survival_upper a (by positivity) K hK 0
  have hS : ∑ l ∈ words K, wt (pt p w t) 0 l * (if nnB 0 l = true then 1 else 0) ≤ a + 4 / Real.sqrt K := by
    have : ∑ l ∈ words K, wt (pt p w t) 0 l * (if nnB 0 l = true then 1 else 0) = sv (pt p w t) 0 0 K := rfl
    rw [this, hsv]; linarith
  have hS0 : 0 ≤ ∑ l ∈ words K, wt (pt p w t) 0 l * (if nnB 0 l = true then 1 else 0) :=
    sv_nonneg _ (pt_mem p w hp t) 0 0 K
  calc (∏ j ∈ range K, z p w t (0 + j)) * ∑ l ∈ words K, wt (pt p w t) 0 l * (if nnB 0 l = true then 1 else 0)
      ≤ Real.exp (K * t ^ 2 / 8) * (a + 4 / Real.sqrt K) := mul_le_mul hZ hS hS0 (Real.exp_pos _).le
    _ = Real.exp (K * t ^ 2 / 8) * (lam + |t| + 4 / Real.sqrt K) := rfl

/-! ## Reversing a block -/

/-- The reversed, complemented word (the paper's `U'_i = 1 - U_{2n+1-i}` on a block). -/
def rc (c : List Bool) : List Bool := (c.reverse).map (fun b => !b)

lemma rc_cons (b : Bool) (c : List Bool) : rc (b :: c) = rc c ++ [!b] := by simp [rc]

lemma rc_rc (c : List Bool) : rc (rc c) = c := by simp [rc, List.map_reverse, List.map_map, Function.comp_def]

lemma length_rc (c : List Bool) : (rc c).length = c.length := by simp [rc]

lemma wt_shift_idx (p : ℕ → ℝ) (d : ℕ) : ∀ (l : List Bool) (i : ℕ), wt p (i + d) l = wt (fun j => p (j + d)) i l := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons b l ih => intro i; simp only [wt]; rw [show i + d + 1 = (i + 1) + d by ring, ih]

lemma Y_shift_idx (p w : ℕ → ℝ) (d : ℕ) : ∀ (l : List Bool) (i : ℕ),
    Y p w (i + d) l = Y (fun j => p (j + d)) (fun j => w (j + d)) i l := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons b l ih => intro i; simp only [Y]; rw [show i + d + 1 = (i + 1) + d by ring, ih]

lemma Y_append (p w : ℕ → ℝ) : ∀ (a b : List Bool) (i : ℕ), Y p w i (a ++ b) = Y p w i a + Y p w (i + a.length) b := by
  intro a
  induction a with
  | nil => intro b i; simp [Y]
  | cons x a ih => intro b i; simp only [List.cons_append, Y, ih, List.length_cons]; ring_nf

lemma wt_rc (p : ℕ → ℝ) (i : ℕ) : ∀ c : List Bool,
    wt p i (rc c) = wt (fun j => 1 - p (i + c.length - 1 - j)) 0 c := by
  intro c
  induction c with
  | nil => simp [rc, wt]
  | cons b c ih =>
    rw [rc_cons, wt_append, ih, length_rc]
    simp only [wt, List.length_cons]
    rw [show (1 : ℕ) = 0 + 1 from rfl, wt_shift_idx]
    have e : (fun j => 1 - p (i + c.length - 1 - j)) = (fun j => 1 - p (i + (c.length + 1) - 1 - (j + 1))) := by
      funext j; congr 2; omega
    rw [← e, show i + (c.length + 1) - 1 - 0 = i + c.length by omega]
    cases b <;> simp <;> ring

lemma Y_rc (p w : ℕ → ℝ) (i : ℕ) : ∀ c : List Bool,
    Y p w i (rc c) = Y (fun j => 1 - p (i + c.length - 1 - j)) (fun j => -w (i + c.length - 1 - j)) 0 c := by
  intro c
  induction c with
  | nil => simp [rc, Y]
  | cons b c ih =>
    rw [rc_cons, Y_append, ih, length_rc]
    simp only [Y, List.length_cons]
    rw [show (1 : ℕ) = 0 + 1 from rfl, Y_shift_idx]
    have e1 : (fun j => 1 - p (i + c.length - 1 - j)) = (fun j => 1 - p (i + (c.length + 1) - 1 - (j + 1))) := by
      funext j; congr 2; omega
    have e2 : (fun j => -w (i + c.length - 1 - j)) = (fun j => -w (i + (c.length + 1) - 1 - (j + 1))) := by
      funext j; congr 2; omega
    rw [← e1, ← e2, show i + (c.length + 1) - 1 - 0 = i + c.length by omega]
    cases b <;> simp <;> ring

lemma Y_congr (p p' w w' : ℕ → ℝ) : ∀ (l : List Bool) (i : ℕ),
    (∀ k, i ≤ k → k < i + l.length → p k = p' k ∧ w k = w' k) → Y p w i l = Y p' w' i l := by
  intro l
  induction l with
  | nil => intro i _; rfl
  | cons b l ih =>
    intro i h
    simp only [Y, List.length_cons] at h ⊢
    obtain ⟨h1, h2⟩ := h i le_rfl (by omega)
    rw [h1, h2, ih (i + 1) (fun k a b => h k (by omega) (by omega))]

lemma sum_rc (K : ℕ) (F : List Bool → ℝ) : ∑ c ∈ words K, F c = ∑ c ∈ words K, F (rc c) := by
  refine Finset.sum_nbij' rc rc ?_ ?_ ?_ ?_ ?_
  · intro c hc; rw [mem_words, length_rc]; exact (mem_words _ _).1 hc
  · intro c hc; rw [mem_words, length_rc]; exact (mem_words _ _).1 hc
  · intro c _; exact rc_rc c
  · intro c _; exact rc_rc c
  · intro c _; rw [rc_rc]

/-! ## Part (a) under `ℙ_s` -/

/-- `Y` is the weighted centred sum of the letters. -/
lemma Y_eq_sum (p w : ℕ → ℝ) : ∀ (l : List Bool) (i : ℕ),
    Y p w i l = ∑ j ∈ range l.length, w (i + j) * ((if l.getD j false then 1 else 0) - p (i + j)) := by
  intro l
  induction l with
  | nil => intro i; simp [Y]
  | cons b l ih =>
    intro i
    rw [Y, ih (i + 1), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]; congr 1; refine sum_congr rfl fun j _ => by ring_nf

/-- The paper's `Y = ∑_{k ∈ B} w_k (U_k - p_k)` over the boundary sites `B` (the first and the last `K`
letters; `Y_eq_sum` writes each block as a sum). -/
noncomputable def YB (n : ℕ) (s : ℝ) (K : ℕ) (w : ℕ → ℝ) (U : Fin (2 * n) → Bool) : ℝ :=
  Y (Saddle.q n s) w 0 ((List.ofFn U).take K) + Y (Saddle.q n s) w (2 * n - K) ((List.ofFn U).drop (2 * n - K))

lemma q_pos' (n : ℕ) (s : ℝ) : ∀ k, 0 < Saddle.q n s k ∧ Saddle.q n s k < 1 :=
  fun k => ⟨Saddle.q_pos n s k, Saddle.q_lt_one n s k⟩

open Classical in
/-- **Lemma `lem:concentration`(a).** For `0 < λ = sn ≤ 4`, `1 ≤ K`, `2K ≤ n`, `λ√K ≥ 1`, weights `|w_k| ≤ 1`
and `|t| ≤ λ`: `𝔼_s[e^{tY}; E_K] ≤ 900 e^{Kt²/4} ℙ_s(E_K)`, i.e. `𝔼_s[e^{tY} | E_K] ≤ 900 e^{Kt²/4}`. -/
theorem conc_a (n : ℕ) (s : ℝ) (K : ℕ) (w : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hs : 0 < s) (hlam : s * n ≤ 4)
    (hK1 : 1 ≤ K) (hK : 2 * K ≤ n) (hlamK : 1 ≤ s * n * Real.sqrt K) (t : ℝ) (ht : |t| ≤ s * n) :
    ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U *
        (Real.exp (t * YB n s K w U) * (if Reversal.E1 K U ∧ Reversal.E2 K U then 1 else 0)) ≤
      900 * Real.exp (K * t ^ 2 / 4) * prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) := by
  classical
  set q := Saddle.q n s
  set M := 2 * n - 2 * K
  have hKM : K + M = 2 * n - K := by omega
  set lam := s * n
  set F : List Bool → ℝ := fun a => Real.exp (t * Y q w 0 a) * (if nnB 0 a = true then 1 else 0)
  set G : List Bool → ℝ := fun c => Real.exp (t * Y q w (K + M) c) * (if nnB 0 (rc c) = true then 1 else 0)
  -- the expectation as a product of two block sums
  have hsplit : ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U *
      (Real.exp (t * YB n s K w U) * (if Reversal.E1 K U ∧ Reversal.E2 K U then 1 else 0)) =
      (∑ a ∈ words K, wt q 0 a * F a) * ∑ c ∈ words K, wt q (K + M) c * G c := by
    rw [← sum_prefix_suffix q K M F G, show K + (M + K) = 2 * n by omega,
      ← sum_fun_eq (2 * n) (fun l => wt q 0 l * (F (l.take K) * G (l.drop (K + M))))]
    refine sum_congr rfl fun U _ => ?_
    rw [weight_eq_wt]
    congr 1
    simp only [F, G, YB, hKM, mul_add, Real.exp_add]
    have i1 := E1_iff n K (by omega) U
    have i2 := E2_iff n K (by omega) U
    have hrc : ((List.ofFn U).drop (2 * n - K)).reverse.map (fun b => !b) = rc ((List.ofFn U).drop (2 * n - K)) := rfl
    rw [hrc] at i2
    by_cases e1 : nnB 0 ((List.ofFn U).take K) = true <;>
      by_cases e2 : nnB 0 (rc ((List.ofFn U).drop (2 * n - K))) = true <;> simp [e1, e2, i1, i2] <;> ring
  -- the logits of the coins: L_j = -s c_j ≤ λ
  have hL : ∀ j < K, q j = 1 / (1 + Real.exp (-(-(s * Saddle.c n j)))) ∧ -(s * Saddle.c n j) ≤ lam := by
    intro j hj
    refine ⟨Violations.q_logit n s j, ?_⟩
    have := (c_bounds n K j hK hj).1
    simp only [lam]; nlinarith
  have hB1 := block_bound q w (fun j => -(s * Saddle.c n j)) (q_pos' n s) hw lam t K hK1 hL ht
  -- the last block, reversed
  set ŵ : ℕ → ℝ := fun j => -w (K + M + K - 1 - j)
  have hŵ : ∀ k, |ŵ k| ≤ 1 := fun k => by simp only [ŵ, abs_neg]; exact hw _
  have hB2 := block_bound q ŵ (fun j => -(s * Saddle.c n j)) (q_pos' n s) hŵ lam t K hK1 hL ht
  have hG : ∑ c ∈ words K, wt q (K + M) c * G c =
      ∑ c ∈ words K, wt q 0 c * (Real.exp (t * Y q ŵ 0 c) * (if nnB 0 c = true then 1 else 0)) := by
    rw [sum_rc K]
    refine sum_congr rfl fun c hc => ?_
    have hlen := (mem_words _ _).1 hc
    simp only [G, rc_rc]
    rw [wt_rc, Y_rc, hlen]
    have hrev : ∀ j, j < K → 1 - q (K + M + K - 1 - j) = q j := by
      intro j hj
      have := Saddle.q_rev n s j (by omega)
      rw [show K + M + K - 1 - j = 2 * n - 1 - j by omega]
      change 1 - Saddle.q n s (2 * n - 1 - j) = Saddle.q n s j
      rw [this]; ring
    rw [wt_congr _ q c 0 (fun k _ hk => by rw [hlen] at hk; exact hrev k (by omega)),
      Y_congr _ q _ ŵ c 0 (fun k _ hk => by rw [hlen] at hk; exact ⟨hrev k (by omega), rfl⟩)]
  have hF0 : 0 ≤ ∑ a ∈ words K, wt q 0 a * F a :=
    sum_nonneg fun a _ => mul_nonneg (wt_nonneg q (q_mem n s) a 0)
      (mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num))
  rw [hsplit, hG]
  -- (λ + |t| + 4/√K)² ≤ 36 λ² ≤ 900 ℙ(E_K)
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK1)
  have h4 : 4 / Real.sqrt K ≤ 4 * lam := by rw [div_le_iff₀ hsK]; nlinarith
  have hPE := (prob_E_bounds n s K hs hlam hK1 hK hlamK).1
  have hX0 : 0 ≤ lam + |t| + 4 / Real.sqrt K := by positivity
  have hX : lam + |t| + 4 / Real.sqrt K ≤ 6 * lam := by linarith
  have he : Real.exp (K * t ^ 2 / 4) = Real.exp (K * t ^ 2 / 8) * Real.exp (K * t ^ 2 / 8) := by
    rw [← Real.exp_add]; ring_nf
  have hE8 := Real.exp_pos (K * t ^ 2 / 8)
  calc (∑ a ∈ words K, wt q 0 a * F a) *
        ∑ c ∈ words K, wt q 0 c * (Real.exp (t * Y q ŵ 0 c) * (if nnB 0 c = true then 1 else 0))
      ≤ (Real.exp (K * t ^ 2 / 8) * (lam + |t| + 4 / Real.sqrt K)) *
          (Real.exp (K * t ^ 2 / 8) * (lam + |t| + 4 / Real.sqrt K)) := mul_le_mul hB1 hB2 (sum_nonneg fun c _ =>
            mul_nonneg (wt_nonneg q (q_mem n s) c 0) (mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)))
            (by positivity)
    _ = Real.exp (K * t ^ 2 / 4) * (lam + |t| + 4 / Real.sqrt K) ^ 2 := by rw [he]; ring
    _ ≤ Real.exp (K * t ^ 2 / 4) * (36 * lam ^ 2) := by gcongr; nlinarith
    _ ≤ 900 * Real.exp (K * t ^ 2 / 4) * prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) := by
        nlinarith [Real.exp_pos (K * t ^ 2 / 4)]

/-! ## Part (b) -/

lemma Y_neg (p w : ℕ → ℝ) : ∀ (l : List Bool) (i : ℕ), Y p (fun k => -w k) i l = -Y p w i l := by
  intro l
  induction l with
  | nil => intro i; simp [Y]
  | cons b l ih => intro i; simp only [Y, ih]; ring

lemma YB_neg (n : ℕ) (s : ℝ) (K : ℕ) (w : ℕ → ℝ) (U : Fin (2 * n) → Bool) :
    YB n s K (fun k => -w k) U = -YB n s K w U := by
  unfold YB; rw [Y_neg, Y_neg]; ring

/-! ### Elementary facts about `prob` -/

lemma weight_nonneg (n : ℕ) (s : ℝ) (U : Fin (2 * n) → Bool) : 0 ≤ ProductLaw.weight n s U := by
  rw [weight_eq_wt]; exact wt_nonneg _ (q_mem n s) _ 0

lemma prob_mono (n : ℕ) (s : ℝ) (A B : (Fin (2 * n) → Bool) → Prop) (h : ∀ U, A U → B U) :
    prob n s A ≤ prob n s B := by
  unfold prob
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg n s U)
  by_cases hA : A U
  · simp [hA, h U hA]
  · simp only [hA, if_false]; split_ifs <;> norm_num

lemma prob_or (n : ℕ) (s : ℝ) (A B : (Fin (2 * n) → Bool) → Prop) :
    prob n s (fun U => A U ∨ B U) ≤ prob n s A + prob n s B := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  have := weight_nonneg n s U
  by_cases hA : A U <;> by_cases hB : B U <;> simp [hA, hB] <;> linarith

lemma prob_split (n : ℕ) (s : ℝ) (A B : (Fin (2 * n) → Bool) → Prop) :
    prob n s A = prob n s (fun U => B U ∧ A U) + prob n s (fun U => ¬ B U ∧ A U) := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases hA : A U <;> by_cases hB : B U <;> simp [hA, hB]

open Classical in
/-- Markov's inequality on `E_K`: `ℙ_s(Y > L√K, E_K) ≤ ℙ_s(E_K)/8` for `t = 2L/√K ≤ λ`, `L² = log 7200`. -/
lemma markov_one (n : ℕ) (s : ℝ) (K : ℕ) (w : ℕ → ℝ) (hw : ∀ k, |w k| ≤ 1) (hs : 0 < s) (hlam : s * n ≤ 4)
    (hK1 : 1 ≤ K) (hK : 2 * K ≤ n) (hlamK : 1 ≤ s * n * Real.sqrt K)
    (hL : 2 * Real.sqrt (Real.log 7200) ≤ s * n * Real.sqrt K) :
    prob n s (fun U => YB n s K w U > Real.sqrt (Real.log 7200) * Real.sqrt K ∧
        (Reversal.E1 K U ∧ Reversal.E2 K U)) ≤
      prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) / 8 := by
  set Lc := Real.sqrt (Real.log 7200)
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK1)
  set t := 2 * Lc / Real.sqrt K
  have ht0 : 0 ≤ t := by positivity
  have ht : |t| ≤ s * n := by rw [abs_of_nonneg ht0, div_le_iff₀ hsK]; linarith
  have ha := conc_a n s K w hw hs hlam hK1 hK hlamK t ht
  have hLc2 : Lc ^ 2 = Real.log 7200 := Real.sq_sqrt (Real.log_nonneg (by norm_num))
  have hKs : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(t * (Lc * Real.sqrt K))) * (900 * Real.exp (K * t ^ 2 / 4)) = 1 / 8 := by
    rw [mul_left_comm, ← Real.exp_add]
    have e1 : (K : ℝ) * t ^ 2 / 4 = Lc ^ 2 := by
      simp only [t]; rw [div_pow, hKs]; field_simp; ring
    have e2 : t * (Lc * Real.sqrt K) = 2 * Lc ^ 2 := by
      simp only [t]; field_simp
    have : -(t * (Lc * Real.sqrt K)) + K * t ^ 2 / 4 = -Real.log 7200 := by rw [e1, e2, hLc2]; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  -- pointwise Markov: [Y > c][E] ≤ e^{t(Y - c)} [E]
  have key : prob n s (fun U => YB n s K w U > Lc * Real.sqrt K ∧ (Reversal.E1 K U ∧ Reversal.E2 K U)) ≤
      Real.exp (-(t * (Lc * Real.sqrt K))) * ∑ U : Fin (2 * n) → Bool, ProductLaw.weight n s U *
        (Real.exp (t * YB n s K w U) * (if Reversal.E1 K U ∧ Reversal.E2 K U then 1 else 0)) := by
    unfold prob
    rw [mul_sum]
    refine sum_le_sum fun U _ => ?_
    have hw0 := weight_nonneg n s U
    have he1 := Real.exp_pos (-(t * (Lc * Real.sqrt K)))
    have he2 := Real.exp_pos (t * YB n s K w U)
    split_ifs with h1 h2 h2
    · have : 1 ≤ Real.exp (-(t * (Lc * Real.sqrt K))) * Real.exp (t * YB n s K w U) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [h1.1])
      nlinarith
    · exact absurd h1.2 h2
    · simp only [mul_zero, mul_one]; positivity
    · simp
  calc _ ≤ _ := key
    _ ≤ Real.exp (-(t * (Lc * Real.sqrt K))) *
          (900 * Real.exp (K * t ^ 2 / 4) * prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U)) :=
        mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← mul_assoc, show Real.exp (-(t * (Lc * Real.sqrt K))) * 900 * Real.exp (K * t ^ 2 / 4) =
          Real.exp (-(t * (Lc * Real.sqrt K))) * (900 * Real.exp (K * t ^ 2 / 4)) by ring, hexp]; ring

/-- The weights of `W_B - h C_B`, divided by `n` (cut off beyond the word). -/
noncomputable def wW (n : ℕ) (k : ℕ) : ℝ := if k < 2 * n then Saddle.c n k / n else 0

lemma wW_le (n : ℕ) (k : ℕ) : |wW n k| ≤ 1 := by
  unfold wW
  split_ifs with hk
  · rcases Nat.eq_zero_or_pos n with h0 | hn
    · omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn', div_le_one hn']
    unfold Saddle.c
    have : (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hk
    rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · simp

open Classical in
/-- **Lemma `lem:concentration`(b).** With `L = (log 7200)^{1/2}` and
`G = {|C_B - 𝔼C_B| ≤ L√K, |(W_B - hC_B) - 𝔼(W_B - hC_B)| ≤ nL√K}` (here `YB … (fun _ => 1)` and
`YB … (wW n)`, the second divided by `n`): if `λ√K ≥ 2L` then `ℙ_s(G | E_K) ≥ 1/2`. -/
theorem conc_b (n : ℕ) (s : ℝ) (K : ℕ) (hs : 0 < s) (hlam : s * n ≤ 4) (hK1 : 1 ≤ K) (hK : 2 * K ≤ n)
    (hlamK : 1 ≤ s * n * Real.sqrt K) (hL : 2 * Real.sqrt (Real.log 7200) ≤ s * n * Real.sqrt K) :
    prob n s (fun U => Reversal.E1 K U ∧ Reversal.E2 K U) / 2 ≤
      prob n s (fun U => (|YB n s K (fun _ => 1) U| ≤ Real.sqrt (Real.log 7200) * Real.sqrt K ∧
        |YB n s K (wW n) U| ≤ Real.sqrt (Real.log 7200) * Real.sqrt K) ∧ (Reversal.E1 K U ∧ Reversal.E2 K U)) := by
  set c := Real.sqrt (Real.log 7200) * Real.sqrt K
  have h1 : ∀ k, |(fun _ : ℕ => (1 : ℝ)) k| ≤ 1 := fun _ => by simp
  have h1n : ∀ k, |(fun k => -(fun _ : ℕ => (1 : ℝ)) k) k| ≤ 1 := fun _ => by simp
  have h2 : ∀ k, |wW n k| ≤ 1 := wW_le n
  have h2n : ∀ k, |(fun k => -wW n k) k| ≤ 1 := fun k => by simp only [abs_neg]; exact wW_le n k
  have m1 := markov_one n s K _ h1 hs hlam hK1 hK hlamK hL
  have m2 := markov_one n s K _ h1n hs hlam hK1 hK hlamK hL
  have m3 := markov_one n s K _ h2 hs hlam hK1 hK hlamK hL
  have m4 := markov_one n s K _ h2n hs hlam hK1 hK hlamK hL
  simp only [YB_neg] at m2 m4
  set E : (Fin (2 * n) → Bool) → Prop := fun U => Reversal.E1 K U ∧ Reversal.E2 K U
  set G : (Fin (2 * n) → Bool) → Prop := fun U => |YB n s K (fun _ => 1) U| ≤ c ∧ |YB n s K (wW n) U| ≤ c
  have hspl := prob_split n s E G
  -- ¬G ∧ E is covered by the four Markov events
  have hcov : prob n s (fun U => ¬ G U ∧ E U) ≤
      prob n s (fun U => YB n s K (fun _ => 1) U > c ∧ E U) + prob n s (fun U => -YB n s K (fun _ => 1) U > c ∧ E U) +
      prob n s (fun U => YB n s K (wW n) U > c ∧ E U) + prob n s (fun U => -YB n s K (wW n) U > c ∧ E U) := by
    calc prob n s (fun U => ¬ G U ∧ E U)
        ≤ prob n s (fun U => ((YB n s K (fun _ => 1) U > c ∧ E U) ∨ (-YB n s K (fun _ => 1) U > c ∧ E U)) ∨
            ((YB n s K (wW n) U > c ∧ E U) ∨ (-YB n s K (wW n) U > c ∧ E U))) := by
          apply prob_mono
          intro U ⟨hG, hE⟩
          simp only [G, not_and_or, not_le, lt_abs] at hG
          rcases hG with (h | h) | (h | h)
          · exact Or.inl (Or.inl ⟨h, hE⟩)
          · exact Or.inl (Or.inr ⟨h, hE⟩)
          · exact Or.inr (Or.inl ⟨h, hE⟩)
          · exact Or.inr (Or.inr ⟨h, hE⟩)
      _ ≤ _ := by
          have a1 := prob_or n s (fun U => (YB n s K (fun _ => 1) U > c ∧ E U) ∨ (-YB n s K (fun _ => 1) U > c ∧ E U))
            (fun U => (YB n s K (wW n) U > c ∧ E U) ∨ (-YB n s K (wW n) U > c ∧ E U))
          have a2 := prob_or n s (fun U => YB n s K (fun _ => 1) U > c ∧ E U) (fun U => -YB n s K (fun _ => 1) U > c ∧ E U)
          have a3 := prob_or n s (fun U => YB n s K (wW n) U > c ∧ E U) (fun U => -YB n s K (wW n) U > c ∧ E U)
          linarith
  linarith

end Staircase.Concentration
