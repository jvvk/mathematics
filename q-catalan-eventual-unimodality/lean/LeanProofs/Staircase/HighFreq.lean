/-
Staircase unimodality, Lemma A for Dyck words and Corollary `cor:highfreq` (Section 8).

`TailBound.height_tail` bounds the number of Dyck words whose walk leaves `[0, h-1]`, and `ExpMoment.exp_moment`
turns a sub-Gaussian tail into an exponential moment. Here the two are joined for the uniform Dyck law:

* `maxH a l` is the maximal height of the walk of `l` from `a`; `confB_iff`: staying in `[0, hi]` means being
  nonnegative with maximal height `≤ hi`;
* `exp_moment_M`: `𝔼 e^{tM} ≤ (1 + C_A) e^{4nt²}` (`C_A = 18432`), the first bound of (eq:exp-moment);
* `two_hs`: `2 ∑_k S_k = 4((L+1)u - W) - L(L+1)` for the walk from 0, so `J ≤ n M` on Dyck words (`J_le_nM`);
* `exp_moment_J`: `𝔼 e^{σJ} ≤ (1 + C_A) e^{4σ²n³}`, the second bound of (eq:exp-moment);
* `high_freq`: Corollary `cor:highfreq` in the form `|φ_s(θ)| ≤ C₃ exp(-(c₂/2) n |θ|^{2/3})` with
  `c₂ = c₁ 2^{-8/3}` and `C₃ = (2^25 (1 + C_A))^{1/2}`, when `4s ≤ |θ| ≤ π` and `16 s² n³ ≤ c₂ n |θ|^{2/3}`
  (with `t = θ n^{3/2}`, `S = s n^{3/2}`: `|t| ≥ 4S` and `|t| ≥ (16S²/c₂)^{3/2}`; `t_pow` gives
  `|t|^{2/3} = n |θ|^{2/3}`).
-/
import Mathlib
import LeanProofs.Staircase.TiltedCF
import LeanProofs.Staircase.TailBound
import LeanProofs.Staircase.ExpMoment

namespace Staircase.HighFreq

open Finset Staircase.ListSwap Staircase.Reflection Staircase.QChain

/-! ## The maximal height -/

/-- Maximal height of the walk of `l` started at `a` (including the start). -/
def maxH : ℤ → List Bool → ℤ
  | a, [] => a
  | a, b :: l => max a (maxH (a + step b) l)

lemma le_maxH (a : ℤ) (l : List Bool) : a ≤ maxH a l := by
  cases l <;> simp [maxH]

lemma maxH_le_len (a : ℤ) (l : List Bool) : maxH a l ≤ a + l.length := by
  induction l generalizing a with
  | nil => simp [maxH]
  | cons b l ih =>
    simp only [maxH, List.length_cons]; push_cast
    refine max_le (by linarith) ?_
    have := ih (a + step b)
    have : step b ≤ 1 := by unfold step; split_ifs <;> norm_num
    linarith

/-- Staying in `[0, hi]` = nonnegative with maximal height `≤ hi`. -/
lemma confB_iff (hi a : ℤ) (l : List Bool) :
    confB 0 hi a l = true ↔ nnB a l = true ∧ maxH a l ≤ hi := by
  induction l generalizing a with
  | nil => simp [confB, nnB, maxH]
  | cons b l ih =>
    simp only [confB, nnB, maxH, Bool.and_eq_true, decide_eq_true_eq, ih, max_le_iff]
    tauto

/-- The height `M(l)` as a natural number. -/
def M (l : List Bool) : ℕ := (maxH 0 l).toNat

lemma M_cast (l : List Bool) : (M l : ℤ) = maxH 0 l := Int.toNat_of_nonneg (le_maxH 0 l)

lemma M_lt (n : ℕ) (l : List Bool) (hl : l ∈ QCompare.DL n) : M l < 2 * n + 1 := by
  have hlen : l.length = 2 * n := (mem_words _ _).1 (mem_filter.1 hl).1
  have h := maxH_le_len 0 l
  rw [hlen] at h
  have := M_cast l
  omega

/-! ## Counting Dyck words by height -/

lemma card_DL_cnt (n : ℕ) : (QCompare.DL n).card = cnt 0 n (2 * n) 0 0 := by
  have h1 : (QCompare.DL n).card = cnt 0 (2 * n) (2 * n) 0 0 := by
    unfold QCompare.DL cnt
    congr 1
    refine filter_congr fun l hl => ?_
    rw [confB_eq_nnB _ l 0 (by rw [(mem_words _ _).1 hl]; push_cast; omega)]
  have h2 := dyck_count n (2 * n) (by omega)
  have h3 := dyck_count n n le_rfl
  have h4 : (cnt 0 (2 * n) (2 * n) 0 0 : ℤ) = cnt 0 n (2 * n) 0 0 := h2.trans h3.symm
  rw [h1]
  exact_mod_cast h4

/-- The Dyck words with `M ≤ k - 1` are counted by `cnt 0 (k-1)`. -/
lemma card_M_le (n k : ℕ) :
    ((QCompare.DL n).filter (fun l => M l < k)).card = cnt 0 ((k : ℤ) - 1) (2 * n) 0 0 := by
  unfold QCompare.DL cnt
  rw [filter_filter]
  congr 1
  refine filter_congr fun l _ => ?_
  rw [confB_iff, M]
  have := le_maxH 0 l
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨⟨h1, ?_⟩, h2⟩; omega
  · rintro ⟨⟨h1, h3⟩, h2⟩; refine ⟨⟨h1, h2⟩, ?_⟩; omega

/-! ## Exponential moment of the height -/

/-- `𝔼 e^{tM} ≤ (1 + C_A) e^{4nt²}` for the uniform Dyck law, `C_A = 18432`. -/
theorem exp_moment_M (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (∑ l ∈ QCompare.DL n, Real.exp (t * M l)) / (QCompare.DL n).card ≤
      (1 + 18432) * Real.exp (4 * n * t ^ 2) := by
  set D : ℝ := ((QCompare.DL n).card : ℝ) with hD
  have hDpos : 0 < D := TiltedCF.card_pos n
  set q : ℕ → ℝ := fun h => ((QCompare.DL n).filter (fun l => M l = h)).card / D with hq
  have hmaps : ∀ l ∈ QCompare.DL n, M l ∈ range (2 * n + 1) := fun l hl => mem_range.2 (M_lt n l hl)
  have hfib : ∀ g : ℕ → ℝ, ∑ l ∈ QCompare.DL n, g (M l) =
      ∑ h ∈ range (2 * n + 1), ((QCompare.DL n).filter (fun l => M l = h)).card * g h := by
    intro g
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], sum_const, nsmul_eq_mul]
  have hsum : ∑ h ∈ range (2 * n + 1), q h = 1 := by
    have := hfib (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    simp only [hq, ← sum_div]
    rw [← this]; exact div_self hDpos.ne'
  have htail : ∀ k, 1 ≤ k → ∑ h ∈ Ico k (2 * n + 1), q h ≤ 18432 * Real.exp (-(k : ℝ) ^ 2 / (8 * n)) := by
    intro k hk
    -- ∑_{h ≥ k} q_h = (D - #{M < k}) / D
    have hsplit : ∑ h ∈ range (2 * n + 1), q h =
        ∑ h ∈ range (2 * n + 1), (if h < k then q h else 0) + ∑ h ∈ Ico k (2 * n + 1), q h := by
      rw [← sum_filter, ← sum_filter_add_sum_filter_not (range (2 * n + 1)) (fun h => h < k)]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext h; simp only [mem_filter, mem_range, mem_Ico, not_lt]; omega
    have hlow : ∑ h ∈ range (2 * n + 1), (if h < k then q h else 0) =
        ((QCompare.DL n).filter (fun l => M l < k)).card / D := by
      have := hfib (fun h => if h < k then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at this
      simp only [hq]
      rw [this, sum_div]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hsum, hlow, card_M_le n k] at hsplit
    have ht := TailBound.height_tail n k hn hk
    rw [← card_DL_cnt] at ht
    have : ∑ h ∈ Ico k (2 * n + 1), q h = (D - cnt 0 ((k : ℤ) - 1) (2 * n) 0 0) / D := by
      have hS : ∑ h ∈ Ico k (2 * n + 1), q h = 1 - (cnt 0 ((k : ℤ) - 1) (2 * n) 0 0 : ℝ) / D := by linarith
      rw [hS]; field_simp
    rw [this, div_le_iff₀ hDpos]
    linarith
  have hm := ExpMoment.exp_moment n hn (2 * n + 1) q (fun h => by positivity) hsum 18432 (by norm_num) htail t ht
  have : (∑ l ∈ QCompare.DL n, Real.exp (t * M l)) / D = ∑ h ∈ range (2 * n + 1), q h * Real.exp (t * h) := by
    rw [hfib (fun h => Real.exp (t * h)), sum_div]
    refine sum_congr rfl fun h _ => ?_
    simp only [hq]; ring
  rw [this]; exact hm

/-! ## `J ≤ n M` -/

/-- Sum of the heights `S_1 + ⋯ + S_L` of the walk of `l` from `a`. -/
def hs : ℤ → List Bool → ℤ
  | _, [] => 0
  | a, b :: l => (a + step b) + hs (a + step b) l

lemma two_hs (a : ℤ) (l : List Bool) :
    2 * hs a l = 2 * l.length * a + 4 * ((l.length + 1) * ups l - W l) - l.length * (l.length + 1) := by
  induction l generalizing a with
  | nil => simp [hs, ups, W]
  | cons b l ih =>
    simp only [hs, W, List.length_cons]
    have hu : ups (b :: l) = (if b then 1 else 0) + ups l := by
      simp only [ups, List.count_cons]; cases b <;> simp; omega
    rw [hu, mul_add, ih]
    unfold step
    cases b <;> simp <;> ring

lemma hs_le (a : ℤ) (l : List Bool) : hs a l ≤ l.length * maxH a l := by
  induction l generalizing a with
  | nil => simp [hs]
  | cons b l ih =>
    simp only [hs, maxH, List.length_cons]; push_cast
    have h1 := ih (a + step b)
    have h2 : maxH (a + step b) l ≤ max a (maxH (a + step b) l) := le_max_right _ _
    have h3 := le_maxH (a + step b) l
    have h4 : (l.length : ℤ) * maxH (a + step b) l ≤ l.length * max a (maxH (a + step b) l) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

/-- On Dyck words `J ≤ n M`. -/
theorem J_le_nM (n : ℕ) (l : List Bool) (hl : l ∈ QCompare.DL n) : J n l ≤ n * M l := by
  have hlen : l.length = 2 * n := (mem_words _ _).1 (mem_filter.1 hl).1
  have hend : endpt 0 l = 0 := (mem_filter.1 hl).2.2
  -- ups l = n from the endpoint
  have hups : (ups l : ℤ) = n := by
    have := QJump.endpt_shift 0 l
    rw [hend] at this
    have hX : QJump.X l = 2 * ups l - l.length := by
      clear hend this hlen hl
      induction l with
      | nil => simp [QJump.X, endpt, ups]
      | cons b l ih =>
        have := QJump.endpt_shift (step b) l
        simp only [QJump.X, endpt, List.length_cons] at this ⊢
        rw [show (0 : ℤ) + step b = step b by ring, this]
        simp only [QJump.X] at ih
        rw [ih]; simp only [ups, List.count_cons]; unfold step; cases b <;> simp <;> ring
    rw [hX, hlen] at this; push_cast at this; linarith
  have h1 := two_hs 0 l
  have h2 := hs_le 0 l
  rw [hlen, hups] at h1
  rw [hlen] at h2
  rw [← M_cast] at h2
  unfold J
  push_cast at h1 h2 ⊢
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith

/-- `𝔼 e^{σJ} ≤ (1 + C_A) e^{4σ²n³}` for `σ ≥ 0`. -/
theorem exp_moment_J (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ : 0 ≤ σ) :
    (∑ l ∈ QCompare.DL n, Real.exp (σ * J n l)) / (QCompare.DL n).card ≤
      (1 + 18432) * Real.exp (4 * σ ^ 2 * n ^ 3) := by
  have hD := TiltedCF.card_pos n
  have hm := exp_moment_M n hn (σ * n) (by positivity)
  calc (∑ l ∈ QCompare.DL n, Real.exp (σ * J n l)) / (QCompare.DL n).card
      ≤ (∑ l ∈ QCompare.DL n, Real.exp (σ * n * M l)) / (QCompare.DL n).card := by
        apply div_le_div_of_nonneg_right _ hD.le
        apply sum_le_sum; intro l hl
        apply Real.exp_le_exp.2
        have := J_le_nM n l hl
        have : (J n l : ℝ) ≤ n * M l := by exact_mod_cast this
        nlinarith
    _ ≤ (1 + 18432) * Real.exp (4 * n * (σ * n) ^ 2) := hm
    _ = (1 + 18432) * Real.exp (4 * σ ^ 2 * n ^ 3) := by ring_nf

/-! ## Corollary `cor:highfreq` -/

/-- `c₂ = c₁ 2^{-8/3}`. -/
noncomputable def c₂ : ℝ := TiltedCF.c₁ * (2 : ℝ) ^ (-(8 : ℝ) / 3)

/-- `|t|^{2/3} = n |θ|^{2/3}` for `t = θ n^{3/2}`. -/
lemma t_pow (n : ℕ) (θ : ℝ) : (|θ| * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = n * |θ| ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (abs_nonneg θ) (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num; ring

/-- `n (|θ|/2)^{2/3} / 4 = c₂-scale`: `c₁ n (|θ|/2)^{2/3}/4 = c₂ n |θ|^{2/3}`. -/
lemma scale (n : ℕ) (θ : ℝ) :
    TiltedCF.c₁ * n * (|θ| / 2) ^ ((2 : ℝ) / 3) / 4 = c₂ * n * |θ| ^ ((2 : ℝ) / 3) := by
  rw [Real.div_rpow (abs_nonneg θ) (by norm_num)]
  unfold c₂
  have h1 : (2 : ℝ) ^ (-(8 : ℝ) / 3) = 1 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * 4) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num), one_div,
      ← Real.rpow_neg (by norm_num)]
    norm_num
  rw [h1]
  field_simp

/-- **Corollary `cor:highfreq`.** For `n ≥ 1`, `s > 0`, `4s ≤ |θ| ≤ π` and `16 s² n³ ≤ c₂ n |θ|^{2/3}`,
`|φ_s(θ)| ≤ C₃ exp(-(c₂/2) n |θ|^{2/3})`, `C₃ = (2^25 (1 + C_A))^{1/2}`. -/
theorem high_freq (n : ℕ) (hn : 1 ≤ n) {s θ : ℝ} (hs : 0 < s) (h4 : 4 * s ≤ |θ|) (hθπ : |θ| ≤ Real.pi)
    (hS : 16 * s ^ 2 * n ^ 3 ≤ c₂ * n * |θ| ^ ((2 : ℝ) / 3)) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp (((s : ℂ) + θ * Complex.I) * (J n l : ℂ))‖ /
        ∑ l ∈ QCompare.DL n, Real.exp (s * J n l) ≤
      Real.sqrt (2 ^ 25 * (1 + 18432)) * Real.exp (-(c₂ / 2) * n * |θ| ^ ((2 : ℝ) / 3)) := by
  have hB := TiltedCF.lemma_threelines n hn hs h4 hθπ
  have hA := exp_moment_J n hn (2 * s) (by positivity)
  set E2 := (∑ l ∈ QCompare.DL n, Real.exp (2 * s * J n l)) / (QCompare.DL n).card
  have hE2 : 0 ≤ E2 := div_nonneg (sum_nonneg fun l _ => (Real.exp_pos _).le) (TiltedCF.card_pos n).le
  -- √E2 ≤ √(1+C_A) e^{8 s² n³}
  have hsq : Real.sqrt E2 ≤ Real.sqrt (1 + 18432) * Real.exp (8 * s ^ 2 * n ^ 3) := by
    rw [show Real.exp (8 * s ^ 2 * n ^ 3) = Real.sqrt (Real.exp (4 * (2 * s) ^ 2 * n ^ 3)) by
      rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring]
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hA
  have hsc : -(TiltedCF.c₁ * n * (|θ| / 2) ^ ((2 : ℝ) / 3)) / 4 = -(c₂ * n * |θ| ^ ((2 : ℝ) / 3)) := by
    rw [neg_div, scale]
  rw [hsc] at hB
  calc _ ≤ Real.sqrt (2 ^ 25) * Real.sqrt E2 * Real.exp (-(c₂ * n * |θ| ^ ((2 : ℝ) / 3))) := hB
    _ ≤ Real.sqrt (2 ^ 25) * (Real.sqrt (1 + 18432) * Real.exp (8 * s ^ 2 * n ^ 3)) *
          Real.exp (-(c₂ * n * |θ| ^ ((2 : ℝ) / 3))) := by gcongr
    _ = Real.sqrt (2 ^ 25 * (1 + 18432)) *
          Real.exp (8 * s ^ 2 * n ^ 3 - c₂ * n * |θ| ^ ((2 : ℝ) / 3)) := by
        rw [Real.sqrt_mul (by norm_num), sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.sqrt (2 ^ 25 * (1 + 18432)) * Real.exp (-(c₂ / 2) * n * |θ| ^ ((2 : ℝ) / 3)) := by
        gcongr
        linarith

end Staircase.HighFreq
