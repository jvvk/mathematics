import LeanProofs.AlignmentKSet.Realize

/-!
# The two-level strategies and their optimality

For levels `0 ≤ s ≤ t` the Hider puts `1/2 - s/(2 c_i)` on items with `c_i > t` and a share of the
    rest on items
with `c_i = t`; the Searcher puts `1/2 - t/(2 c_i)` on items with `c_i > t`, nothing on `s < c_i ≤
    t`, a share on
`c_i = s` and `1` on `c_i < s`. Under the level conditions `Levels` these marginals sum to `k` and
meet the
complementary slackness conditions of `certificate`.
-/

open Finset

namespace AlignmentKSet

variable {n : ℕ} (c : Fin n → ℝ) (k : ℕ)

/-- `φ(t) = ∑ (c_i - t)^+ / (2 c_i)`, the Searcher's level mass. -/
noncomputable def phi (t : ℝ) : ℝ := ∑ i, max (c i - t) 0 / (2 * c i)

/-- Hider level mass on `c_i > t`. -/
noncomputable def hgt (s t : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => t < c i), (1 / 2 - s / (2 * c i))

/-- Hider level mass on `c_i ≥ t`. -/
noncomputable def hge (s t : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => t ≤ c i), (1 / 2 - s / (2 * c i))

/-- Number of items cheaper than `s`, and at most `s`. -/
noncomputable def nlt (s : ℝ) : ℕ := (univ.filter fun i => c i < s).card
noncomputable def nle (s : ℝ) : ℕ := (univ.filter fun i => c i ≤ s).card
noncomputable def neq (v : ℝ) : ℕ := (univ.filter fun i => c i = v).card

/-- The level conditions (H) and (S). -/
structure Levels (s t : ℝ) : Prop where
  s0 : 0 ≤ s
  st : s ≤ t
  H1 : hgt c s t ≤ k
  H2 : (k : ℝ) ≤ hge c s t
  S1 : (nlt c s : ℝ) ≤ k - phi c t
  S2 : (k : ℝ) - phi c t ≤ nle c s

/-- The Hider's two-level marginals. -/
noncomputable def yS (s t : ℝ) (i : Fin n) : ℝ :=
  if t < c i then 1 / 2 - s / (2 * c i)
  else if c i = t then (k - hgt c s t) / neq c t else 0

/-- The Searcher's two-level marginals. -/
noncomputable def xS (s t : ℝ) (i : Fin n) : ℝ :=
  if t < c i then 1 / 2 - t / (2 * c i)
  else if s < c i then 0
  else if c i = s then (k - phi c t - nlt c s) / neq c s else 1

variable {c k}

lemma sum_filter_ite {p : Fin n → Prop} [DecidablePred p] (f : Fin n → ℝ) :
    ∑ i, (if p i then f i else 0) = ∑ i ∈ univ.filter p, f i := by
  rw [Finset.sum_filter]

lemma hge_eq (s t : ℝ) : hge c s t = hgt c s t + neq c t * (1 / 2 - s / (2 * t)) := by
  unfold hge hgt neq
  have hu : univ.filter (fun i => t ≤ c i) =
      univ.filter (fun i => t < c i) ∪ univ.filter (fun i => c i = t) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun h => h.lt_or_eq.imp id Eq.symm, fun h => h.elim le_of_lt ge_of_eq⟩
  have hd : Disjoint (univ.filter (fun i => t < c i)) (univ.filter (fun i => c i = t)) := by
    rw [Finset.disjoint_filter]; intro i _ h h'; rw [h'] at h; exact lt_irrefl _ h
  rw [hu, Finset.sum_union hd]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => 1 / 2 - s / (2 * t)) (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi; rw [hi])]
  simp; ring

lemma nle_eq (s : ℝ) : (nle c s : ℝ) = nlt c s + neq c s := by
  unfold nle nlt neq
  have hu : univ.filter (fun i => c i ≤ s) =
      univ.filter (fun i => c i < s) ∪ univ.filter (fun i => c i = s) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun h => h.lt_or_eq, fun h => h.elim le_of_lt le_of_eq⟩
  have hd : Disjoint (univ.filter (fun i => c i < s)) (univ.filter (fun i => c i = s)) := by
    rw [Finset.disjoint_filter]; intro i _ h h'; rw [h'] at h; exact lt_irrefl _ h
  rw [hu, Finset.card_union_of_disjoint hd]; push_cast; ring

lemma phi_eq (hc : ∀ i, 0 < c i) (t : ℝ) :
    phi c t = ∑ i ∈ univ.filter (fun i => t < c i), (1 / 2 - t / (2 * c i)) := by
  unfold phi
  rw [← sum_filter_ite]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc i
  split_ifs with h
  · rw [max_eq_left (by linarith)]; field_simp
  · rw [max_eq_right (by linarith)]; simp

/-- A share `r / m` of a total `r ∈ [0, m b]` lies in `[0, b]` whenever `m ≥ 1`. -/
lemma share_bounds {r b : ℝ} {m : ℕ} (hm : 1 ≤ m) (h0 : 0 ≤ r) (h1 : r ≤ m * b) :
    0 ≤ r / m ∧ r / m ≤ b := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨div_nonneg h0 this.le, by rw [div_le_iff₀ this]; linarith⟩

lemma neq_pos {v : ℝ} {i : Fin n} (h : c i = v) : 1 ≤ neq c v := by
  unfold neq; exact Finset.card_pos.mpr ⟨i, by simp [h]⟩

lemma sum_share (v r : ℝ) (hr : neq c v = 0 → r = 0) :
    ∑ i, (if c i = v then r / neq c v else 0) = r := by
  rw [sum_filter_ite, Finset.sum_const]
  change (neq c v) • (r / neq c v) = r
  rw [nsmul_eq_mul]
  by_cases h : neq c v = 0
  · rw [hr h]; simp
  · field_simp

lemma lvl {v ci : ℝ} (h : 0 < ci) : ci * (1 - 2 * (1 / 2 - v / (2 * ci))) = v := by
  field_simp; ring

lemma lvl_bounds {v ci : ℝ} (h0 : 0 ≤ v) (h : v ≤ ci) (hc : 0 < ci) :
    0 ≤ 1 / 2 - v / (2 * ci) ∧ 1 / 2 - v / (2 * ci) ≤ 1 := by
  have h1 : v / (2 * ci) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 0 ≤ v / (2 * ci) := div_nonneg h0 (by linarith)
  constructor <;> linarith

/-- The Hider's share on items with `c_i = t` lies in `[0, 1/2 - s/(2t)]`. -/
lemma shareT {s t : ℝ} (hL : Levels c k s t) {i : Fin n} (hi : c i = t) :
    0 ≤ (k - hgt c s t) / neq c t ∧ (k - hgt c s t) / neq c t ≤ 1 / 2 - s / (2 * t) := by
  apply share_bounds (neq_pos hi) (by linarith [hL.H1])
  have := hge_eq (c := c) s t; linarith [hL.H2]

/-- The Searcher's share on items with `c_i = s` lies in `[0, 1]`. -/
lemma shareS {s t : ℝ} (hL : Levels c k s t) {i : Fin n} (hi : c i = s) :
    0 ≤ (k - phi c t - nlt c s) / neq c s ∧ (k - phi c t - nlt c s) / neq c s ≤ 1 := by
  apply share_bounds (neq_pos hi) (by linarith [hL.S1])
  have := nle_eq (c := c) s; linarith [hL.S2]

variable (hc : ∀ i, 0 < c i)
include hc

omit hc in
lemma sum_yS {s t : ℝ} (hL : Levels c k s t) : ∑ i, yS c k s t i = k := by
  have hsplit : ∀ i, yS c k s t i = (if t < c i then 1 / 2 - s / (2 * c i) else 0)
      + (if c i = t then (k - hgt c s t) / neq c t else 0) := by
    intro i; unfold yS
    by_cases h : t < c i
    · simp [h, h.ne']
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, sum_filter_ite, sum_share]
  · unfold hgt; ring
  · intro h0
    have := hge_eq (c := c) s t; rw [h0] at this
    have := hL.H1; have := hL.H2; push_cast at *; linarith

lemma sum_xS {s t : ℝ} (hL : Levels c k s t) : ∑ i, xS c k s t i = k := by
  have hsplit : ∀ i, xS c k s t i = (if t < c i then 1 / 2 - t / (2 * c i) else 0)
      + (if c i = s then (k - phi c t - nlt c s) / neq c s else 0) + (if c i < s then 1 else 0) :=
          by
    intro i; unfold xS
    have hst := hL.st
    by_cases h : t < c i
    · simp [h, show c i ≠ s by intro e; linarith, show ¬ c i < s by intro e; linarith]
    by_cases h2 : s < c i
    · simp [h, h2, h2.ne', show ¬ c i < s by intro e; linarith]
    by_cases h3 : c i = s
    · simp [h3, show ¬ t < s by intro e; linarith]
    · have h4 : c i < s := lt_of_le_of_ne (not_lt.mp h2) h3
      simp [h, h2, h3, h4]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_filter_ite, sum_share, sum_filter_ite, ← phi_eq hc]
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; unfold nlt; ring
  · intro h0
    have := nle_eq (c := c) s; rw [h0] at this
    have := hL.S1; have := hL.S2; push_cast at *; linarith

lemma t_pos_of {t : ℝ} {i : Fin n} (hi : c i = t) : 0 < t := hi ▸ hc i

lemma yS_zero_of_eq {s t : ℝ} (hL : Levels c k s t) {i : Fin n} (hi : c i = t) (hst : s = t) :
    yS c k s t i = 0 := by
  have h := shareT hL hi
  have ht := t_pos_of hc hi
  have : 1 / 2 - s / (2 * t) = 0 := by rw [hst]; field_simp; ring
  unfold yS; rw [ite_eq_right (by rw [hi]; exact lt_irrefl _), ite_eq_left hi]
  linarith [h.1, h.2]

lemma yS_box {s t : ℝ} (hL : Levels c k s t) (i : Fin n) : 0 ≤ yS c k s t i ∧ yS c k s t i ≤ 1 := by
  unfold yS
  split_ifs with h1 h2
  · exact lvl_bounds hL.s0 (hL.st.trans h1.le) (hc i)
  · have h := shareT hL h2
    have := lvl_bounds hL.s0 hL.st (t_pos_of hc h2)
    exact ⟨h.1, h.2.trans this.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma xS_box {s t : ℝ} (hL : Levels c k s t) (i : Fin n) : 0 ≤ xS c k s t i ∧ xS c k s t i ≤ 1 := by
  unfold xS
  split_ifs with h1 h2 h3
  · exact lvl_bounds (hL.s0.trans hL.st) h1.le (hc i)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact shareS hL h3
  · exact ⟨zero_le_one, le_rfl⟩

lemma a_le {s t : ℝ} (hL : Levels c k s t) (i : Fin n) : c i * (1 - 2 * xS c k s t i) ≤ t := by
  have hci := hc i; have h0 := hL.s0; have hst := hL.st
  unfold xS
  split_ifs with h1 h2 h3
  · rw [lvl hci]
  · simp only [mul_zero, sub_zero, mul_one]; exact not_lt.mp h1
  · have := (shareS hL h3).1; nlinarith
  · linarith

lemma slack_a0 {s t : ℝ} (hL : Levels c k s t) (i : Fin n) (h : c i * (1 - 2 * xS c k s t i) < t) :
    yS c k s t i = 0 := by
  have hst := hL.st
  by_cases h1 : t < c i
  · unfold xS at h; rw [ite_eq_left h1, lvl (hc i)] at h; exact absurd h (lt_irrefl _)
  by_cases h2 : c i = t
  · by_cases h3 : s = t
    · exact yS_zero_of_eq hc hL h2 h3
    · have h4 : s < c i := by rw [h2]; exact lt_of_le_of_ne hst h3
      unfold xS at h; rw [ite_eq_right h1, ite_eq_left h4] at h; simp only [mul_zero, sub_zero,
          mul_one] at h
      rw [h2] at h; exact absurd h (lt_irrefl _)
  · unfold yS; rw [ite_eq_right h1, ite_eq_right h2]

lemma slack_b0 {s t : ℝ} (hL : Levels c k s t) (i : Fin n) (h : s < c i * (1 - 2 * yS c k s t i)) :
    xS c k s t i = 0 := by
  have hst := hL.st
  by_cases h1 : t < c i
  · unfold yS at h; rw [ite_eq_left h1, lvl (hc i)] at h; exact absurd h (lt_irrefl _)
  by_cases h2 : s < c i
  · unfold xS; rw [ite_eq_right h1, ite_eq_left h2]
  exfalso
  have hle : c i ≤ s := not_lt.mp h2
  by_cases h3 : c i = t
  · have : s = t := le_antisymm hst (h3 ▸ hle)
    rw [yS_zero_of_eq hc hL h3 this] at h; linarith
  · unfold yS at h; rw [ite_eq_right h1, ite_eq_right h3] at h; linarith

lemma slack_b1 {s t : ℝ} (hL : Levels c k s t) (i : Fin n) (h : c i * (1 - 2 * yS c k s t i) < s) :
    xS c k s t i = 1 := by
  have hst := hL.st
  by_cases h1 : t < c i
  · unfold yS at h; rw [ite_eq_left h1, lvl (hc i)] at h; exact absurd h (lt_irrefl _)
  by_cases h3 : c i = t
  · exfalso
    have ht := t_pos_of hc h3
    have hsh := (shareT hL h3).2
    unfold yS at h; rw [ite_eq_right h1, ite_eq_left h3, h3] at h
    have : t * (1 - 2 * (1 / 2 - s / (2 * t))) = s := lvl ht
    nlinarith
  have hy : yS c k s t i = 0 := by unfold yS; rw [ite_eq_right h1, ite_eq_right h3]
  rw [hy] at h; simp only [mul_zero, sub_zero, mul_one] at h
  unfold xS; rw [ite_eq_right h1, ite_eq_right (by linarith), ite_eq_right h.ne]

/-- **Part (b): the two-level strategies are optimal.** Under the level conditions, the Searcher's
marginals
`xS` hold every Hider `k`-set to at most `E xS yS`, and the Hider's `yS` make every Searcher
`k`-set pay at
least `E xS yS`; moreover `E xS yS = c · xS + k t`. -/
theorem levels_optimal {s t : ℝ} (hL : Levels c k s t) :
    (∀ H : Finset (Fin n), H.card = k → E c (xS c k s t) (ind H) ≤ E c (xS c k s t) (yS c k s t)) ∧
    (∀ S : Finset (Fin n), S.card = k → E c (xS c k s t) (yS c k s t) ≤ E c (ind S) (yS c k s t)) :=
  certificate c _ _ k t s (sum_xS hc hL) (sum_yS hL)
    (fun i h => absurd (a_le hc hL i) (not_le.mpr h)) (slack_a0 hc hL) (slack_b0 hc hL) (slack_b1
        hc hL)

/-- The value: `E xS yS = ∑ c_i xS_i + k t`. -/
theorem value_eq {s t : ℝ} (hL : Levels c k s t) :
    E c (xS c k s t) (yS c k s t) = ∑ i, c i * xS c k s t i + k * t := by
  have h : ∀ i, c i * (xS c k s t i + yS c k s t i - 2 * xS c k s t i * yS c k s t i)
      = c i * xS c k s t i + t * yS c k s t i := by
    intro i
    by_cases hy : yS c k s t i = 0
    · rw [hy]; ring
    · have ha : c i * (1 - 2 * xS c k s t i) = t := by
        rcases (a_le hc hL i).lt_or_eq with h' | h'
        · exact absurd (slack_a0 hc hL i h') hy
        · exact h'
      linear_combination yS c k s t i * ha
  unfold E; rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_yS hL]
  ring

end AlignmentKSet
