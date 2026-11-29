import Mathlib

/-!
# The best pure search sequence for two boxes (Bui–Lidbetter–Lin, Conjecture 21)

Two boxes, unit search times, overlook probability `r = 1/m` in each box, `m ≥ 3`.
A pure strategy is a sequence `ξ : ℕ → Bool` (`true` = look at box 1, `false` = box 2).
`c1 ξ s` counts the looks at box 1 among the first `s` positions, and the expected search time
when the object is in box 1 is `∑ₛ r ^ c1 ξ s`; for box 2 it is the same sum for `flip ξ`.
We work with the partial sums `P r ξ N`: "`u₁(ξ) ≤ c`" (in `[0, ∞]`) is `∀ N, P r ξ N ≤ c`.

Main results (paper: Lemmas 2–4 and Theorem 1):
* `tail_unique`: the only tail within the budgets `(Z₁, Z₂)` is `τ = (2^{m-1} 1^{m-1})^∞`;
* `xiStar_hasSum`: both expected times of `ξ* = 1, 2, τ` equal `V`;
* `unique_best`: any `ξ` with both expected times `≤ V` is `ξ*` or its mirror;
* `V_le`: no `ξ` has both expected times `≤ c` with `c < V`;
* `V_closed`: `V = 2 + 1/(m-1) + (m-1)/(m^m - m)`.
-/

namespace PureSearchTwoBoxes

open Finset Filter Topology

/-- Number of looks at box 1 (`true`) among the first `s` positions. -/
def c1 (σ : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => c1 σ s + (if σ s then 1 else 0)

/-- Swap the two boxes. -/
def flip (σ : ℕ → Bool) : ℕ → Bool := fun i => !σ i

/-- The sequence from position `L` on. -/
def shift (σ : ℕ → Bool) (L : ℕ) : ℕ → Bool := fun i => σ (L + i)

/-- Partial sum of the box-1 expected search time. -/
noncomputable def P (r : ℝ) (σ : ℕ → Bool) (N : ℕ) : ℝ := ∑ s ∈ range N, r ^ c1 σ s

@[simp] lemma flip_flip (σ : ℕ → Bool) : flip (flip σ) = σ := by
  funext i; simp [flip]

lemma shift_shift (σ : ℕ → Bool) (a b : ℕ) : shift (shift σ a) b = shift σ (a + b) := by
  funext i; simp [shift, Nat.add_assoc]

lemma flip_shift (σ : ℕ → Bool) (L : ℕ) : flip (shift σ L) = shift (flip σ) L := rfl

lemma c1_le (σ : ℕ → Bool) (s : ℕ) : ∀ t, c1 σ (s + t) ≤ c1 σ s + t
  | 0 => le_rfl
  | t + 1 => by
    have := c1_le σ s t
    change c1 σ (s + t) + (if σ (s + t) then 1 else 0) ≤ c1 σ s + (t + 1)
    split_ifs <;> omega

lemma c1_le_self (σ : ℕ → Bool) (s : ℕ) : c1 σ s ≤ s := by
  simpa [c1] using c1_le σ 0 s

lemma c1_shift (σ : ℕ → Bool) (L : ℕ) : ∀ s, c1 σ (L + s) = c1 σ L + c1 (shift σ L) s
  | 0 => rfl
  | s + 1 => by
    have := c1_shift σ L s
    change c1 σ (L + s) + (if σ (L + s) then 1 else 0)
      = c1 σ L + (c1 (shift σ L) s + (if shift σ L s then 1 else 0))
    rw [this, Nat.add_assoc]; rfl

/-- Splitting a partial sum at position `L`. -/
lemma P_add (r : ℝ) (σ : ℕ → Bool) (L N : ℕ) :
    P r σ (L + N) = P r σ L + r ^ c1 σ L * P r (shift σ L) N := by
  unfold P
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [c1_shift, pow_add]

lemma P_nonneg {r : ℝ} (hr : 0 ≤ r) (σ : ℕ → Bool) (N : ℕ) : 0 ≤ P r σ N :=
  sum_nonneg fun _ _ => pow_nonneg hr _

lemma P_mono {r : ℝ} (hr : 0 ≤ r) (σ : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : P r σ a ≤ P r σ b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => pow_nonneg hr _

/-- Paper, Lemma 2 (tail bound), partial-sum form. -/
lemma P_ge_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (σ : ℕ → Bool) (N : ℕ) :
    ∑ s ∈ range N, r ^ s ≤ P r σ N :=
  sum_le_sum fun s _ => pow_le_pow_of_le_one hr0 hr1 (c1_le_self σ s)

/-- A run of `k` looks at box 1 at the start. -/
lemma run_counts (σ : ℕ → Bool) (k : ℕ) (h : ∀ i < k, σ i = true) :
    ∀ s ≤ k, c1 σ s = s ∧ c1 (flip σ) s = 0
  | 0, _ => ⟨rfl, rfl⟩
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := run_counts σ k h s (by omega)
    have hσ := h s (by omega)
    refine ⟨?_, ?_⟩
    · change c1 σ s + _ = _; simp [hσ, h1]
    · change c1 (flip σ) s + _ = _; simp [flip, hσ, h2]

lemma P_run (r : ℝ) (σ : ℕ → Bool) (k : ℕ) (h : ∀ i < k, σ i = true) :
    P r σ k = ∑ s ∈ range k, r ^ s ∧ P r (flip σ) k = k := by
  refine ⟨sum_congr rfl fun s hs => ?_, ?_⟩
  · rw [(run_counts σ k h s (by simp at hs; omega)).1]
  · unfold P
    rw [sum_congr rfl fun s hs => by rw [(run_counts σ k h s (by simp at hs; omega)).2]]
    simp

/-- `k` looks at box 1, then one at box 2: the box-1 partial sums from then on. -/
lemma run_then_switch {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (σ : ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, σ i = true) (hk : σ k = false) (N : ℕ) :
    ∑ s ∈ range (k + 1), r ^ s + r ^ k * ∑ t ∈ range N, r ^ t ≤ P r σ (k + 1 + N) := by
  rw [P_add]
  have hc : c1 σ (k + 1) = k := by
    change c1 σ k + _ = _; simp [hk, (run_counts σ k h k le_rfl).1]
  have hP : P r σ (k + 1) = ∑ s ∈ range (k + 1), r ^ s := by
    unfold P; rw [sum_range_succ, sum_range_succ, (run_counts σ k h k le_rfl).1]
    congr 1; exact (P_run r σ k h).1
  rw [hc, hP]
  gcongr
  exact P_ge_geom hr0 hr1 _ N

/-- Passing to the limit in `N`. -/
lemma limit_le {r A B Z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ N, A + B * ∑ t ∈ range N, r ^ t ≤ Z) : A + B * (1 - r)⁻¹ ≤ Z := by
  have ht : Tendsto (fun N => A + B * ∑ t ∈ range N, r ^ t) atTop (𝓝 (A + B * (1 - r)⁻¹)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat)
  exact le_of_tendsto' ht h

lemma geom_closed {r : ℝ} (hr1 : r < 1) (k : ℕ) :
    ∑ s ∈ range (k + 1), r ^ s + r ^ k * (1 - r)⁻¹ = (1 - r)⁻¹ + r ^ k := by
  have h : (1 : ℝ) - r ≠ 0 := by linarith
  have hg : ∑ s ∈ range (k + 1), r ^ s = (1 - r ^ (k + 1)) / (1 - r) := by
    exact eq_div_of_mul_eq h (geom_sum_mul_neg r (k + 1))
  rw [hg]; field_simp; ring

section Budget

variable (m : ℕ)

/-- Overlook probability. -/
noncomputable def r : ℝ := 1 / (m : ℝ)
/-- Half-period length `m - 1`. -/
def L : ℕ := m - 1
/-- `ρ = r^(m-1)`, the scale factor of one period. -/
noncomputable def ρ : ℝ := r m ^ L m
/-- The common slack `δ = (m-1) ρ / (1 - ρ)`. -/
noncomputable def δ : ℝ := ((m : ℝ) - 1) * ρ m / (1 - ρ m)
/-- Budget for box 1. -/
noncomputable def Z1 : ℝ := ((m : ℝ) - 1) + (1 - r m)⁻¹ + δ m
/-- Budget for box 2. -/
noncomputable def Z2 : ℝ := (1 - r m)⁻¹ + δ m
/-- The conjectured value. -/
noncomputable def V : ℝ := 1 + r m + r m * Z1 m

/-- The repeating tail `(2^{m-1} 1^{m-1})^∞`. -/
def tau (s : ℕ) : Bool := decide (L m ≤ s % (L m + L m))

/-- `ξ* = 1, 2, τ`. -/
def xiStar (s : ℕ) : Bool := if s = 0 then true else if s = 1 then false else tau m (s - 2)

/-- A tail within both budgets. -/
def Feasible (σ : ℕ → Bool) : Prop :=
  ∀ N, P (r m) σ N ≤ Z1 m ∧ P (r m) (flip σ) N ≤ Z2 m

/-- `σ` begins with one period of `τ`. -/
def Blk (σ : ℕ → Bool) : Prop :=
  (∀ i < L m, σ i = false) ∧ (∀ i < L m, σ (L m + i) = true)

variable {m}

lemma r_pos (hm : 3 ≤ m) : 0 < r m := by unfold r; positivity
lemma r_lt_one (hm : 3 ≤ m) : r m < 1 := by
  unfold r; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < m)
lemma L_pos (hm : 3 ≤ m) : 2 ≤ L m := by unfold L; omega
lemma ρ_pos (hm : 3 ≤ m) : 0 < ρ m := pow_pos (r_pos hm) _
lemma ρ_lt_one (hm : 3 ≤ m) : ρ m < 1 :=
  pow_lt_one₀ (r_pos hm).le (r_lt_one hm) (by have := L_pos hm; omega)

/-- `r^(m-2) = m ρ < 1`. -/
lemma mρ_lt_one (hm : 3 ≤ m) : (m : ℝ) * ρ m < 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) * ρ m = r m ^ (m - 2) := by
    unfold ρ L r
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    field_simp
  rw [h1]
  exact pow_lt_one₀ (r_pos hm).le (r_lt_one hm) (by omega)

lemma pow_ge_mρ (hm : 3 ≤ m) {j : ℕ} (hj : j < L m) : (m : ℝ) * ρ m ≤ r m ^ j := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) * ρ m = r m ^ (m - 2) := by
    unfold ρ L r
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    field_simp
  rw [h1]
  exact pow_le_pow_of_le_one (r_pos hm).le (r_lt_one hm).le (by unfold L at hj; omega)

/-- The whole proof: the cheapest deviation `r^j ≥ m ρ` exceeds the slack `δ`. -/
lemma δ_lt (hm : 3 ≤ m) {j : ℕ} (hj : j < L m) : δ m < r m ^ j := by
  refine lt_of_lt_of_le ?_ (pow_ge_mρ hm hj)
  have h1 := ρ_lt_one hm
  have h0 := ρ_pos hm
  have h2 := mρ_lt_one hm
  unfold δ
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Deviation (a): box 1 too early. -/
lemma not_early_one (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ) :
    ∀ i < L m, σ i = false := by
  by_contra hcon
  push Not at hcon
  have hex : ∃ j, j < L m ∧ σ j = true := by
    obtain ⟨i, hi, h⟩ := hcon; exact ⟨i, hi, by simpa using h⟩
  classical
  let j := Nat.find hex
  have hj : j < L m ∧ σ j = true := Nat.find_spec hex
  have hbefore : ∀ i < j, (flip σ) i = true := fun i hi => by
    have := Nat.find_min hex hi
    simp only [not_and] at this
    have hi' : i < L m := lt_trans hi hj.1
    simpa [flip] using this hi'
  have hsw : (flip σ) j = false := by simp [flip, hj.2]
  have hr0 := (r_pos hm).le
  have hr1 := r_lt_one hm
  have hb : ∀ N, ∑ s ∈ range (j + 1), r m ^ s + r m ^ j * ∑ t ∈ range N, r m ^ t ≤ Z2 m :=
    fun N => (run_then_switch hr0 hr1.le _ j hbefore hsw N).trans (hF (j + 1 + N)).2
  have hlim := limit_le hr0 hr1 hb
  rw [geom_closed hr1] at hlim
  have := δ_lt hm hj.1
  unfold Z2 at hlim
  linarith

/-- Deviation (b): box 2 too early. -/
lemma not_early_two (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ)
    (h0 : ∀ i < L m, σ i = false) : ∀ i < L m, σ (L m + i) = true := by
  by_contra hcon
  push Not at hcon
  have hex : ∃ k, k < L m ∧ σ (L m + k) = false := by
    obtain ⟨i, hi, h⟩ := hcon; exact ⟨i, hi, by simpa using h⟩
  classical
  let k := Nat.find hex
  have hk : k < L m ∧ σ (L m + k) = false := Nat.find_spec hex
  let σ' := shift σ (L m)
  have hbefore : ∀ i < k, σ' i = true := fun i hi => by
    have := Nat.find_min hex hi
    simp only [not_and] at this
    simpa [σ', shift] using this (lt_trans hi hk.1)
  have hsw : σ' k = false := hk.2
  have hr0 := (r_pos hm).le
  have hr1 := r_lt_one hm
  -- the first `L` positions: box 2 only
  have hpre := P_run (r m) (flip σ) (L m) (fun i hi => by simp [flip, h0 i hi])
  have hc0 : c1 σ (L m) = 0 := by
    have := (run_counts (flip σ) (L m) (fun i hi => by simp [flip, h0 i hi]) (L m) le_rfl).2
    simpa using this
  rw [flip_flip] at hpre
  have hb : ∀ N, ((L m : ℝ) + ∑ s ∈ range (k + 1), r m ^ s) + r m ^ k * ∑ t ∈ range N, r m ^ t
      ≤ Z1 m := fun N => by
    have h1 := run_then_switch hr0 hr1.le σ' k hbefore hsw N
    have h2 := (hF (L m + (k + 1 + N))).1
    rw [P_add, hpre.2, hc0, pow_zero, one_mul] at h2
    linarith
  have hlim := limit_le hr0 hr1 hb
  rw [add_assoc, geom_closed hr1] at hlim
  have := δ_lt hm hk.1
  have hL : (L m : ℝ) = (m : ℝ) - 1 := by
    unfold L; rw [Nat.cast_sub (by omega)]; simp
  unfold Z1 at hlim
  linarith

/-- Paper, Lemma 4, first half: a tail within budget begins with one period of `τ`. -/
lemma blk_of_feasible (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ) : Blk m σ :=
  ⟨not_early_one hm σ hF, not_early_two hm σ hF (not_early_one hm σ hF)⟩

/-- Partial sums across one period of `τ`. -/
lemma P_period (hm : 3 ≤ m) (σ : ℕ → Bool) (hB : Blk m σ) (N : ℕ) :
    P (r m) σ (L m + L m + N) = (1 - ρ m) * Z1 m + ρ m * P (r m) (shift σ (L m + L m)) N ∧
    P (r m) (flip σ) (L m + L m + N)
      = (1 - ρ m) * Z2 m + ρ m * P (r m) (flip (shift σ (L m + L m))) N := by
  obtain ⟨h0, h1⟩ := hB
  have hrun2 : ∀ i < L m, (flip σ) i = true := fun i hi => by simp [flip, h0 i hi]
  have hrun1 : ∀ i < L m, (shift σ (L m)) i = true := fun i hi => h1 i hi
  have hA := P_run (r m) (flip σ) (L m) hrun2
  rw [flip_flip] at hA
  have hc0 : c1 σ (L m) = 0 := by simpa using (run_counts _ _ hrun2 (L m) le_rfl).2
  have hc2 : c1 (flip σ) (L m) = L m := (run_counts _ _ hrun2 (L m) le_rfl).1
  have hB1 := P_run (r m) (shift σ (L m)) (L m) hrun1
  have hc1 : c1 (shift σ (L m)) (L m) = L m := (run_counts _ _ hrun1 (L m) le_rfl).1
  have hc3 : c1 (flip (shift σ (L m))) (L m) = 0 := (run_counts _ _ hrun1 (L m) le_rfl).2
  have hr1 := r_lt_one hm
  have hρ1 := ρ_lt_one hm
  have hg : ∑ s ∈ range (L m), r m ^ s = (1 - ρ m) / (1 - r m) := by
    have : (1 : ℝ) - r m ≠ 0 := by linarith
    exact eq_div_of_mul_eq this (geom_sum_mul_neg (r m) (L m))
  have hL : (L m : ℝ) = (m : ℝ) - 1 := by
    unfold L; rw [Nat.cast_sub (by omega)]; simp
  have hne : (1 : ℝ) - ρ m ≠ 0 := by linarith
  have hne' : (1 : ℝ) - r m ≠ 0 := by linarith
  constructor
  · rw [Nat.add_assoc, P_add, hA.2, hc0, pow_zero, one_mul, P_add, hB1.1, hc1, shift_shift, hg]
    unfold Z1 δ; rw [hL]; unfold ρ at *; field_simp; ring
  · rw [Nat.add_assoc, P_add, hA.1, hc2, flip_shift, P_add, ← flip_shift, hB1.2, hc3, pow_zero,
      one_mul, ← flip_shift, shift_shift, hg]
    simp only [flip_shift] at *
    unfold Z2 δ ρ at *; rw [hL]; field_simp; ring

/-- Paper, Lemma 4, second half: within budget again after one period. -/
lemma feasible_shift (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ) :
    Feasible m (shift σ (L m + L m)) := by
  intro N
  have hB := blk_of_feasible hm σ hF
  obtain ⟨e1, e2⟩ := P_period hm σ hB N
  obtain ⟨f1, f2⟩ := hF (L m + L m + N)
  have hρ := ρ_pos hm
  rw [e1] at f1; rw [e2] at f2
  constructor
  · nlinarith
  · nlinarith

lemma feasible_iter (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ) :
    ∀ q, Feasible m (shift σ (q * (L m + L m)))
  | 0 => by rw [zero_mul, show shift σ 0 = σ from funext fun i => by simp [shift]]; exact hF
  | q + 1 => by
    have := feasible_shift hm _ (feasible_iter hm σ hF q)
    rwa [shift_shift, show q * (L m + L m) + (L m + L m) = (q + 1) * (L m + L m) by ring] at this

/-- Paper, Lemma 4 (budget lemma): a tail within both budgets is `τ`. -/
theorem tail_unique (hm : 3 ≤ m) (σ : ℕ → Bool) (hF : Feasible m σ) : σ = tau m := by
  funext s
  have hp : 0 < L m + L m := by have := L_pos hm; omega
  set q := s / (L m + L m)
  set t := s % (L m + L m)
  have hs : s = q * (L m + L m) + t := by
    simp only [q, t]; rw [mul_comm]; exact (Nat.div_add_mod s _).symm
  have ht : t < L m + L m := Nat.mod_lt _ hp
  obtain ⟨h0, h1⟩ := blk_of_feasible hm _ (feasible_iter hm σ hF q)
  unfold tau
  rw [← show t = s % (L m + L m) from rfl]
  by_cases htL : L m ≤ t
  · have := h1 (t - L m) (by omega)
    simp only [shift] at this
    rw [show q * (L m + L m) + (L m + (t - L m)) = s by omega] at this
    simp [this, htL]
  · have := h0 t (by omega)
    simp only [shift] at this
    rw [← hs] at this
    simp [this, htL]

/-! ## The value of `τ` and of `ξ*` -/

lemma tau_shift : shift (tau m) (L m + L m) = tau m := by
  funext s; simp [shift, tau, Nat.add_mod_left]

lemma tau_blk : Blk m (tau m) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp [tau, Nat.mod_eq_of_lt (by omega : i < L m + L m), hi]
  · simp [tau, Nat.mod_eq_of_lt (by omega : L m + i < L m + L m)]

lemma P_tau_mul (hm : 3 ≤ m) : ∀ q, P (r m) (tau m) (q * (L m + L m)) = (1 - ρ m ^ q) * Z1 m ∧
    P (r m) (flip (tau m)) (q * (L m + L m)) = (1 - ρ m ^ q) * Z2 m
  | 0 => by simp [P]
  | q + 1 => by
    obtain ⟨a, b⟩ := P_tau_mul hm q
    obtain ⟨e1, e2⟩ := P_period hm (tau m) tau_blk (q * (L m + L m))
    rw [tau_shift] at e1 e2
    rw [show (q + 1) * (L m + L m) = L m + L m + q * (L m + L m) by ring, e1, e2, a, b]
    constructor <;> ring

lemma Z1_pos (hm : 3 ≤ m) : 0 < Z1 m := by
  have := ρ_pos hm; have := ρ_lt_one hm; have := r_lt_one hm
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Z1 δ
  have : 0 < (1 - r m)⁻¹ := inv_pos.mpr (by linarith)
  have : 0 ≤ ((m : ℝ) - 1) * ρ m / (1 - ρ m) := div_nonneg (by nlinarith) (by linarith)
  linarith

lemma Z2_pos (hm : 3 ≤ m) : 0 < Z2 m := by
  have := ρ_pos hm; have := ρ_lt_one hm; have := r_lt_one hm
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Z2 δ
  have : 0 < (1 - r m)⁻¹ := inv_pos.mpr (by linarith)
  have : 0 ≤ ((m : ℝ) - 1) * ρ m / (1 - ρ m) := div_nonneg (by nlinarith) (by linarith)
  linarith

/-- Monotone partial sums that converge to `Z` along multiples of the period converge to `Z`. -/
lemma tendsto_of_period (hm : 3 ≤ m) (σ : ℕ → Bool) (Z : ℝ) (hZ : 0 < Z)
    (h : ∀ q, P (r m) σ (q * (L m + L m)) = (1 - ρ m ^ q) * Z) :
    Tendsto (P (r m) σ) atTop (𝓝 Z) := by
  have hr0 := (r_pos hm).le
  have hp : 1 ≤ L m + L m := by have := L_pos hm; omega
  have hbd : ∀ N, P (r m) σ N ≤ Z := fun N => by
    calc P (r m) σ N ≤ P (r m) σ (N * (L m + L m)) := P_mono hr0 σ (by nlinarith)
      _ = (1 - ρ m ^ N) * Z := h N
      _ ≤ Z := by have := pow_pos (ρ_pos hm) N; nlinarith
  have hsum : Summable (fun s => r m ^ c1 σ s) :=
    summable_of_sum_range_le (fun _ => pow_nonneg hr0 _) hbd
  have h1 : Tendsto (P (r m) σ) atTop (𝓝 (∑' s, r m ^ c1 σ s)) := hsum.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun q => q * (L m + L m)) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega) |>.congr (fun _ => rfl)
  have h2 : Tendsto (fun q => P (r m) σ (q * (L m + L m))) atTop (𝓝 Z) := by
    simp_rw [h]
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (ρ_pos hm).le
      (ρ_lt_one hm)).const_sub 1).mul_const Z
    simpa using this
  have h3 := tendsto_nhds_unique (h1.comp hsub) h2
  rwa [h3] at h1

lemma tau_tendsto (hm : 3 ≤ m) :
    Tendsto (P (r m) (tau m)) atTop (𝓝 (Z1 m)) ∧
    Tendsto (P (r m) (flip (tau m))) atTop (𝓝 (Z2 m)) :=
  ⟨tendsto_of_period hm _ _ (Z1_pos hm) fun q => (P_tau_mul hm q).1,
   tendsto_of_period hm _ _ (Z2_pos hm) fun q => (P_tau_mul hm q).2⟩

/-- Paper, Lemma 3: `τ` meets both budgets (with equality in the limit). -/
lemma tau_feasible (hm : 3 ≤ m) : Feasible m (tau m) := fun N => by
  have hr0 := (r_pos hm).le
  obtain ⟨t1, t2⟩ := tau_tendsto hm
  exact ⟨ge_of_tendsto t1 (eventually_atTop.2 ⟨N, fun n hn => P_mono hr0 _ hn⟩),
    ge_of_tendsto t2 (eventually_atTop.2 ⟨N, fun n hn => P_mono hr0 _ hn⟩)⟩

lemma xiStar_shift : shift (xiStar m) 2 = tau m := by
  funext s; simp only [shift, xiStar]
  have a : ¬ (2 + s = 0) := by omega
  have b : ¬ (2 + s = 1) := by omega
  simp only [a, b, ↓reduceIte, Nat.add_sub_cancel_left]

lemma Z_diff (hm : 3 ≤ m) : 1 + r m + r m * Z1 m = 2 + r m * Z2 m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hrm : r m * m = 1 := by unfold r; field_simp
  unfold Z1 Z2; linear_combination hrm

/-- The first two positions of a sequence that starts `1, 2`. -/
lemma P_two (σ : ℕ → Bool) (h0 : σ 0 = true) (h1 : σ 1 = false) (r' : ℝ) (N : ℕ) :
    P r' σ (2 + N) = 1 + r' + r' * P r' (shift σ 2) N ∧
    P r' (flip σ) (2 + N) = 2 + r' * P r' (flip (shift σ 2)) N := by
  have c1a : c1 σ 2 = 1 := by simp [c1, h0, h1]
  have c1b : c1 (flip σ) 2 = 1 := by simp [c1, flip, h0, h1]
  constructor
  · rw [P_add, c1a, pow_one]; simp [P, c1, sum_range_succ, h0]
  · rw [P_add, c1b, pow_one, flip_shift]; simp [P, c1, sum_range_succ, flip, h0]; ring

/-- Both expected search times of `ξ*` equal `V`. -/
theorem xiStar_hasSum (hm : 3 ≤ m) :
    HasSum (fun s => r m ^ c1 (xiStar m) s) (V m) ∧
    HasSum (fun s => r m ^ c1 (flip (xiStar m)) s) (V m) := by
  have hr0 := (r_pos hm).le
  have h0 : xiStar m 0 = true := by simp [xiStar]
  have h1 : xiStar m 1 = false := by simp [xiStar]
  obtain ⟨t1, t2⟩ := tau_tendsto hm
  constructor
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => pow_nonneg hr0 _)]
    refine (tendsto_add_atTop_iff_nat 2).1 ?_
    have := ((t1.const_mul (r m)).const_add (1 + r m))
    refine this.congr fun N => ?_
    change _ = P (r m) (xiStar m) (N + 2)
    rw [add_comm N 2, (P_two _ h0 h1 _ N).1, xiStar_shift]
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => pow_nonneg hr0 _)]
    refine (tendsto_add_atTop_iff_nat 2).1 ?_
    have := ((t2.const_mul (r m)).const_add 2)
    rw [V, Z_diff hm]
    refine this.congr fun N => ?_
    change _ = P (r m) (flip (xiStar m)) (N + 2)
    rw [add_comm N 2, (P_two _ h0 h1 _ N).2, xiStar_shift]

lemma V_lt_three (hm : 3 ≤ m) : V m < 3 := by
  have hρ := ρ_pos hm; have hρ1 := ρ_lt_one hm; have hmρ := mρ_lt_one hm
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  -- r Z2 = 1/(m-1) + (m-1) ρ / (m (1-ρ)) < 1/2 + 1/2
  have hδ : δ m < 1 := by
    unfold δ; rw [div_lt_one (by linarith)]; nlinarith
  rw [V, Z_diff hm]
  unfold Z2
  have hr : r m = 1 / m := rfl
  have hinv : (1 - r m)⁻¹ = (m : ℝ) / (m - 1) := by
    rw [hr]; field_simp
  rw [hinv]
  have hδ0 : 0 ≤ δ m := by unfold δ; exact div_nonneg (by nlinarith) (by linarith)
  rw [hr]
  have : (1 : ℝ) / m * ((m : ℝ) / (m - 1) + δ m) = 1 / (m - 1) + δ m / m := by
    field_simp
  rw [this]
  have h1 : (1 : ℝ) / (m - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : δ m / m < 1 / 2 := by
    rw [div_lt_iff₀ hm0]; linarith
  linarith

/-- Paper, Theorem 1 (uniqueness): a sequence with both expected search times at most `V`
is `ξ*` or its mirror image. -/
theorem unique_best (hm : 3 ≤ m) (ξ : ℕ → Bool)
    (h1 : ∀ N, P (r m) ξ N ≤ V m) (h2 : ∀ N, P (r m) (flip ξ) N ≤ V m) :
    ξ = xiStar m ∨ ξ = flip (xiStar m) := by
  -- the case where the first look is at box 1
  have key : ∀ η : ℕ → Bool, η 0 = true → (∀ N, P (r m) η N ≤ V m) →
      (∀ N, P (r m) (flip η) N ≤ V m) → η = xiStar m := by
    intro η e0 g1 g2
    have e1 : η 1 = false := by
      by_contra hne
      have e1' : η 1 = true := by simpa using hne
      have h3 : P (r m) (flip η) 3 = 3 := by simp [P, c1, flip, sum_range_succ, e0, e1']; norm_num
      have := g2 3
      have := V_lt_three hm
      linarith
    have hr := r_pos hm
    have hF : Feasible m (shift η 2) := fun N => by
      obtain ⟨a, b⟩ := P_two η e0 e1 (r m) N
      have ga := g1 (2 + N); have gb := g2 (2 + N)
      rw [a] at ga; rw [b] at gb
      have hV2 : V m = 2 + r m * Z2 m := Z_diff hm
      constructor
      · unfold V at ga; nlinarith
      · rw [hV2] at gb; rw [flip_shift] at gb ⊢; nlinarith
    have ht := tail_unique hm _ hF
    funext s
    rcases s with _ | _ | s
    · simp [xiStar, e0]
    · simp [xiStar, e1]
    · show η (s + 1 + 1) = xiStar m (s + 1 + 1)
      have h3 := congrFun ht s
      have h4 := congrFun (xiStar_shift (m := m)) s
      simp only [shift] at h3 h4
      rw [show s + 1 + 1 = 2 + s by omega, h3, h4]
  cases hξ : ξ 0
  · right
    have := key (flip ξ) (by simp [flip, hξ]) (by simpa using h2) (by simpa using h1)
    rw [← this, flip_flip]
  · left; exact key ξ hξ h1 h2

/-- Paper, Theorem 1 (value): no sequence keeps both expected search times at most `c < V`. -/
theorem V_le (hm : 3 ≤ m) (ξ : ℕ → Bool) (c : ℝ)
    (h1 : ∀ N, P (r m) ξ N ≤ c) (h2 : ∀ N, P (r m) (flip ξ) N ≤ c) : V m ≤ c := by
  by_contra hc
  push Not at hc
  obtain ⟨s1, s2⟩ := xiStar_hasSum hm
  rcases unique_best hm ξ (fun N => (h1 N).trans hc.le) (fun N => (h2 N).trans hc.le) with h | h
  · subst h
    exact absurd (le_of_tendsto' s1.tendsto_sum_nat h1) (not_le.2 hc)
  · subst h
    rw [flip_flip] at h2
    exact absurd (le_of_tendsto' s1.tendsto_sum_nat h2) (not_le.2 hc)

/-- The value in closed form, as stated in the paper. -/
theorem V_closed (hm : 3 ≤ m) :
    V m = 2 + 1 / ((m : ℝ) - 1) + ((m : ℝ) - 1) / ((m : ℝ) ^ m - m) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ1 := ρ_lt_one hm
  have hρ0 := ρ_pos hm
  have hpow : (m : ℝ) ^ m = m * (1 / ρ m) := by
    unfold ρ L r
    rw [one_div_pow, one_div_one_div, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [V, Z_diff hm, hpow]
  unfold Z2 δ r
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (1 : ℝ) - ρ m ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h3 : (m : ℝ) * (1 / ρ m) - m ≠ 0 := by
    have e : (m : ℝ) * (1 / ρ m) - m = m * (1 - ρ m) / ρ m := by field_simp
    rw [e]
    have : 0 < 1 - ρ m := by linarith
    positivity
  have h4 : (1 : ℝ) - 1 / m ≠ 0 := by
    rw [sub_ne_zero]; intro h; field_simp at h; linarith
  field_simp
  ring

end Budget

end PureSearchTwoBoxes
