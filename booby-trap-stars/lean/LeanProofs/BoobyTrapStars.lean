import Mathlib

/-!
# The partition strategy is optimal on every star (booby trap conjecture of Lidbetter and Lin)

Formalises `booby-trap-stars/paper/boobytrap.tex` (Jandhyala, preprint v1, 29 Nov 2026).

**Setting.** A star with arcs `a : Fin n → ℝ`, `a j > 0`, `Σ a j = 1`, every `a j < 1/2` (the
paper's `a_1 < 1/2` for the longest arc). For a nonempty set `S` of arcs,
`W(S) = (n - |S|) / (Σ_{j ∉ S} 1/a_j + 1/a(S))`; `W*` is the greatest `W(S)`.
The defender's strategy is described by `B W a_j y`, the probability that the trap lies on arc `j`
beyond distance `y` from the centre: `1 - W/(a_j - y)` for `y < a_j - W`, else `0`
(`B_eq_integral`: this is the integral of the paper's density `W/(a_j - t)²`).

**Formalised (`booby_value`).** With `W = W*`:
* (attacker) the partition strategy of a maximising `S` pays exactly `W*` whichever box holds the
  trap (`partition_pays_arc`, `partition_pays_centre`, probabilities summing to `1`);
* (defender) its arc masses are in `[0, 1]` and sum to at most `1` (fact F2, the centre takes the
  rest); every interval inside an arc pays at most `W*` (Lemma 2, `interval_le`, with the repair
  credited to Codex in the paper); every connected set through the centre pays at most `W*`
  (`(*)` and Lemma 3, `centre_le`, `lemma_L`).

**Not formalised.** The game itself as a zero-sum game over all mixed strategies (measures on the
star and on connected sets) and its value: we formalise the two guarantees that make up the value,
with payoffs written through the escape probabilities `B`. The case `a_1 ≥ 1/2` (Lidbetter-Lin
Lemma 4, cited by the paper) is not covered.

**Simplification recorded (Lemma 3).** The paper minimises the convex `Φ` (compactness, first-order
conditions). The formal proof splits on whether some arc has `a_j ≥ 1/(r+1)`: if so, Cauchy-Schwarz
(Sedrakyan) gives `Φ ≥ (r+1)²` directly; if not, tangent lines at `c₀ = 1 - a(E)` give
`Φ(b) ≥ Φ(a|_E)`, the guarantee `W(S)` of `S = complement of E`. No minimiser is needed.
-/

open Finset

namespace BoobyTrapStars

variable {n : ℕ} (a : Fin n → ℝ)

/-- Total length of the arcs in `S`. -/
def aS (S : Finset (Fin n)) : ℝ := ∑ j ∈ S, a j

/-- `W(S)`, the guarantee of the partition into the arcs outside `S` and the rest. -/
noncomputable def Wset (S : Finset (Fin n)) : ℝ :=
  ((n : ℝ) - S.card) / (∑ j ∈ univ \ S, 1 / a j + 1 / aS a S)

/-- The defender: probability that the trap lies on an arc of length `al` beyond distance `y`. -/
noncomputable def B (W al y : ℝ) : ℝ := if y < al - W then 1 - W / (al - y) else 0

/-- A star with every arc shorter than `1/2`. -/
structure Star : Prop where
  pos : ∀ j, 0 < a j
  sum_one : ∑ j, a j = 1
  half : ∀ j, a j < 1 / 2

variable {a}

lemma Star.exists_ne (hs : Star a) (j : Fin n) : ∃ j', j' ≠ j := by
  by_contra h
  push Not at h
  have : ∑ i, a i = a j := by
    rw [Finset.sum_eq_single j (fun b _ hb => absurd (h b) hb) (by simp)]
  have := hs.half j
  linarith [hs.sum_one]

lemma Star.card_pos (hs : Star a) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := hs.sum_one; simp at this
  · exact h

lemma card_sdiff_cast (S : Finset (Fin n)) : ((univ \ S).card : ℝ) = n - S.card := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
    Nat.cast_sub (by simpa using card_le_univ S)]

lemma aS_compl (hs : Star a) (E : Finset (Fin n)) : aS a (univ \ E) = 1 - ∑ j ∈ E, a j := by
  rw [aS, ← hs.sum_one, sum_sdiff_eq_sub (subset_univ E)]

/-- `W(all arcs but j) = a_j (1 - a_j)`. -/
lemma Wset_erase (hs : Star a) (j : Fin n) : Wset a (univ.erase j) = a j * (1 - a j) := by
  have hj := hs.pos j
  have h1 : 1 - a j > 0 := by linarith [hs.half j]
  have hc : ((univ.erase j).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := hs.card_pos; omega), Nat.cast_one]
  have hsd : univ \ univ.erase j = {j} := by ext i; by_cases h : i = j <;> simp [h]
  have ha : aS a (univ.erase j) = 1 - a j := by
    rw [aS, sum_erase_eq_sub (mem_univ j), hs.sum_one]
  rw [Wset, hc, hsd, ha, sum_singleton]
  field_simp
  ring

/-- **Fact F1** (for every arc): `a_j (1 - a_j) ≤ W*`, hence `a_j ≤ 2 W*`. -/
lemma F1 (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W)
    (j : Fin n) : a j * (1 - a j) ≤ W ∧ a j ≤ 2 * W := by
  obtain ⟨j', hj'⟩ := hs.exists_ne j
  have h := hW (univ.erase j) ⟨j', by simp [hj']⟩
  rw [Wset_erase hs] at h
  have := hs.half j
  have := hs.pos j
  exact ⟨h, by nlinarith⟩

lemma W_pos (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W) :
    0 < W := by
  have j : Fin n := ⟨0, hs.card_pos⟩
  have := (F1 hs hW j).1
  have := hs.half j
  have := hs.pos j
  nlinarith

/-! ### Lemma 3: no connected partition beats the partition strategy -/

/-- `x(1-x)` increases on `[0, 1/2]`. -/
lemma xx_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1 / 2) : x * (1 - x) ≤ y * (1 - y) := by
  nlinarith

/-- **Lemma 3.** For a nonempty set `E` of arcs and `b_j ∈ (0, a_j]` with `Σ_E b_j < 1`:
`|E| / (Σ_E 1/b_j + 1/(1 - Σ_E b_j)) ≤ W*`. -/
theorem lemma_L (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W)
    (E : Finset (Fin n)) (hE : E.Nonempty) (b : Fin n → ℝ) (hb : ∀ j ∈ E, 0 < b j ∧ b j ≤ a j)
    (hsum : ∑ j ∈ E, b j < 1) :
    (E.card : ℝ) / (∑ j ∈ E, 1 / b j + 1 / (1 - ∑ j ∈ E, b j)) ≤ W := by
  set r : ℝ := (E.card : ℝ) with hr_def
  set sb := ∑ j ∈ E, b j with hsb
  set c := 1 - sb with hc_def
  have hr : 0 < r := by rw [hr_def]; exact_mod_cast hE.card_pos
  have hc : 0 < c := by rw [hc_def]; linarith
  have hsb_pos : 0 < sb := Finset.sum_pos (fun j hj => (hb j hj).1) hE
  have hinv_pos : 0 < ∑ j ∈ E, 1 / b j :=
    Finset.sum_pos (fun j hj => one_div_pos.2 (hb j hj).1) hE
  set Φ := ∑ j ∈ E, 1 / b j + 1 / c with hΦ
  have hΦ_pos : 0 < Φ := by positivity
  by_cases hA : ∃ j, 1 / (r + 1) ≤ a j
  · -- a long arc exists: `Φ ≥ (r+1)²` and `r/(r+1)² ≤ a_j (1 - a_j) ≤ W`
    obtain ⟨j, hj⟩ := hA
    have hsed := sq_sum_div_le_sum_sq_div E (fun _ => (1 : ℝ)) (fun i hi => (hb i hi).1)
    simp only [sum_const, nsmul_eq_mul, mul_one, one_pow] at hsed
    rw [← hr_def, ← hsb] at hsed
    have htwo : (r + 1) ^ 2 ≤ r ^ 2 / sb + 1 / c := by
      rw [div_add_div _ _ hsb_pos.ne' hc.ne', le_div_iff₀ (by positivity)]
      have hsc : sb + c = 1 := by rw [hc_def]; ring
      nlinarith [sq_nonneg (r * c - sb)]
    have hΦge : (r + 1) ^ 2 ≤ Φ := by rw [hΦ]; linarith
    have h1 : r / Φ ≤ r / (r + 1) ^ 2 := div_le_div_of_nonneg_left hr.le (by positivity) hΦge
    have hx : r / (r + 1) ^ 2 = (1 / (r + 1)) * (1 - 1 / (r + 1)) := by field_simp; ring
    have h2 : (1 / (r + 1)) * (1 - 1 / (r + 1)) ≤ a j * (1 - a j) :=
      xx_mono (by positivity) hj (hs.half j)
    linarith [(F1 hs hW j).1]
  · -- all arcs short: tangent lines at `c₀ = 1 - a(E)` give `Φ(b) ≥ Φ(a|_E)`
    push Not at hA
    set c₀ := 1 - ∑ j ∈ E, a j with hc₀
    have haE : ∑ j ∈ E, a j < r * (1 / (r + 1)) := by
      have := Finset.sum_lt_sum_of_nonempty hE (fun j _ => hA j)
      simpa [hr_def] using this
    have hc₀gt : 1 / (r + 1) < c₀ := by
      rw [hc₀]
      have : r * (1 / (r + 1)) = 1 - 1 / (r + 1) := by field_simp; ring
      linarith
    have hc₀pos : 0 < c₀ := lt_trans (by positivity) hc₀gt
    have hac₀ : ∀ j, a j ≤ c₀ := fun j => (hA j).le.trans hc₀gt.le
    have htan : ∀ j ∈ E, 1 / a j + (a j - b j) / c₀ ^ 2 ≤ 1 / b j := by
      intro j hj
      obtain ⟨hbp, hba⟩ := hb j hj
      have hap := hs.pos j
      have hab : a j * b j ≤ c₀ ^ 2 := by nlinarith [hac₀ j]
      rw [div_add_div _ _ hap.ne' (by positivity), div_le_div_iff₀ (by positivity) hbp]
      nlinarith [mul_nonneg (sub_nonneg.2 hba) (sub_nonneg.2 hab)]
    have htanc : 1 / c₀ + (c₀ - c) / c₀ ^ 2 ≤ 1 / c := by
      rw [div_add_div _ _ hc₀pos.ne' (by positivity), div_le_div_iff₀ (by positivity) hc]
      nlinarith [sq_nonneg (c - c₀), hc₀pos]
    have hsumtan := Finset.sum_le_sum htan
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at hsumtan
    have hcancel : (∑ j ∈ E, a j - sb) / c₀ ^ 2 + (c₀ - c) / c₀ ^ 2 = 0 := by
      rw [← add_div, hc_def, hc₀]; ring_nf
    have hΦa : ∑ j ∈ E, 1 / a j + 1 / c₀ ≤ Φ := by rw [hΦ]; linarith
    have hΦa_pos : 0 < ∑ j ∈ E, 1 / a j + 1 / c₀ := by
      have : 0 < ∑ j ∈ E, 1 / a j := Finset.sum_pos (fun j _ => one_div_pos.2 (hs.pos j)) hE
      positivity
    -- the guarantee of `S = complement of E`
    have hSne : (univ \ E).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
      have : ∑ j ∈ E, a j = 1 := by
        rw [← hs.sum_one]; exact (Finset.sum_subset (subset_univ E) (fun x _ hx => absurd (hne (mem_univ x)) hx))
      rw [hc₀, this, sub_self] at hc₀pos
      exact lt_irrefl _ hc₀pos
    have hWS : Wset a (univ \ E) = r / (∑ j ∈ E, 1 / a j + 1 / c₀) := by
      rw [Wset, card_sdiff_cast, aS_compl hs, sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
      congr 1
      ring
    calc r / Φ ≤ r / (∑ j ∈ E, 1 / a j + 1 / c₀) := div_le_div_of_nonneg_left hr.le hΦa_pos hΦa
      _ = Wset a (univ \ E) := hWS.symm
      _ ≤ W := hW _ hSne

/-! ### Sets through the centre -/

/-- **Sets through the centre (`(*)` + Lemma 3).** A connected set covering depth `y_j` of each
arc has length `Σ y_j` and misses the trap with probability `Σ_j B(y_j)`; its payoff is at most
`W*`. -/
theorem centre_le (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ a j) :
    (∑ j, y j) * (∑ j, B W (a j) (y j)) ≤ W := by
  have hWp := W_pos hs hW
  set E := univ.filter fun j => y j < a j - W with hE
  have hBsum : ∑ j, B W (a j) (y j) = ∑ j ∈ E, (1 - W / (a j - y j)) := by
    rw [hE, sum_filter]; rfl
  have hy0 : 0 ≤ ∑ j, y j := sum_nonneg fun j _ => (hy j).1
  rcases E.eq_empty_or_nonempty with hEe | hEne
  · rw [hBsum, hEe, sum_empty, mul_zero]; exact hWp.le
  set b : Fin n → ℝ := fun j => a j - y j with hb_def
  have hbE : ∀ j ∈ E, W < b j := fun j hj => by
    have := (mem_filter.1 hj).2; simp only [hb_def]; linarith
  have hT : 0 ≤ ∑ j ∈ E, (1 - W / (a j - y j)) := sum_nonneg fun j hj => by
    have h := hbE j hj
    have hbp : 0 < b j := lt_trans hWp h
    have : W / b j < 1 := (div_lt_one hbp).2 h
    simp only [hb_def] at this; linarith
  have hlen : ∑ j, y j ≤ 1 - ∑ j ∈ E, b j := by
    have h1 : ∑ j ∈ E, b j ≤ ∑ j, b j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ E) fun j _ _ => by
        simp only [hb_def]; linarith [(hy j).2]
    have h2 : ∑ j, b j = 1 - ∑ j, y j := by
      simp only [hb_def, sum_sub_distrib, hs.sum_one]
    linarith
  rw [hBsum]
  by_cases hlt : ∑ j ∈ E, b j < 1
  · have hL := lemma_L hs hW E hEne b (fun j hj => ⟨lt_trans hWp (hbE j hj), by
      simp only [hb_def]; linarith [(hy j).1]⟩) hlt
    set c := 1 - ∑ j ∈ E, b j with hc
    have hcp : 0 < c := by rw [hc]; linarith
    have hT' : ∑ j ∈ E, (1 - W / (a j - y j)) = E.card - W * ∑ j ∈ E, 1 / b j := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by simp only [hb_def]; ring
    have hinv : 0 < ∑ j ∈ E, 1 / b j :=
      sum_pos (fun j hj => one_div_pos.2 (lt_trans hWp (hbE j hj))) hEne
    have hΦ : 0 < ∑ j ∈ E, 1 / b j + 1 / c := by positivity
    rw [div_le_iff₀ hΦ] at hL
    -- `c (r - W Σ 1/b) ≤ W` from `r ≤ W Φ`
    have key : c * ∑ j ∈ E, (1 - W / (a j - y j)) ≤ W := by
      rw [hT']
      have : c * (1 / c) = 1 := by field_simp
      nlinarith
    calc (∑ j, y j) * ∑ j ∈ E, (1 - W / (a j - y j))
        ≤ c * ∑ j ∈ E, (1 - W / (a j - y j)) := mul_le_mul_of_nonneg_right hlen hT
      _ ≤ W := key
  · push Not at hlt
    have : ∑ j, y j ≤ 0 := by linarith
    have : (∑ j, y j) * ∑ j ∈ E, (1 - W / (a j - y j)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg this hT
    linarith

/-! ### Lemma 2: sets inside an arc -/

lemma B_le_one {W al y : ℝ} (hW : 0 < W) : B W al y ≤ 1 := by
  unfold B; split_ifs with h
  · have : 0 < W / (al - y) := div_pos hW (by linarith)
    linarith
  · norm_num

lemma B_nonneg {W al y : ℝ} (hW : 0 < W) : 0 ≤ B W al y := by
  unfold B; split_ifs with h
  · have hp : 0 < al - y := by linarith
    rw [sub_nonneg, div_le_one hp]; linarith
  · exact le_rfl

lemma B_anti {W al x z : ℝ} (hW : 0 < W) (hxz : x ≤ z) : B W al z ≤ B W al x := by
  unfold B
  split_ifs with hz hx hx
  · have h1 : 0 < al - z := by linarith
    have : W / (al - x) ≤ W / (al - z) := div_le_div_of_nonneg_left hW.le h1 (by linarith)
    linarith
  · exact absurd (lt_of_le_of_lt hxz hz) hx
  · have hp : 0 < al - x := by linarith
    rw [sub_nonneg, div_le_one hp]; linarith
  · exact le_rfl

/-- **Lemma 2 (sets inside an arc).** An interval `(x, z]` of arc `j` (`0 ≤ x ≤ z ≤ a_j`) has
length `z - x` and holds the trap with probability `B(x) - B(z)`; its payoff is at most `W*`. -/
theorem interval_le (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W)
    (j : Fin n) {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ a j) :
    (z - x) * (1 - (B W (a j) x - B W (a j) z)) ≤ W := by
  have hWp := W_pos hs hW
  have hF1 := (F1 hs hW j).2
  set t := a j - W with ht
  have hmass : 0 ≤ B W (a j) x - B W (a j) z := sub_nonneg.2 (B_anti hWp hxz)
  have hmass1 : 1 - (B W (a j) x - B W (a j) z) ≤ 1 := by linarith
  by_cases hzx : z - x ≤ t
  · -- a short interval pays at most its length `≤ t ≤ W`
    calc (z - x) * (1 - (B W (a j) x - B W (a j) z)) ≤ (z - x) * 1 :=
          mul_le_mul_of_nonneg_left hmass1 (by linarith)
      _ ≤ W := by linarith
  · push Not at hzx
    have hBz : B W (a j) z = 0 := by unfold B; rw [if_neg (by linarith)]
    by_cases hxt : x < t
    · -- the interval holds all the arc's mass beyond `x`
      have hBx : B W (a j) x = 1 - W / (a j - x) := by unfold B; rw [if_pos hxt]
      have hp : 0 < a j - x := by linarith
      rw [hBz, hBx, sub_zero, sub_sub_cancel]
      rw [mul_div_assoc', div_le_iff₀ hp]
      nlinarith
    · -- no mass, and length at most `a_j - t = W`
      have hBx : B W (a j) x = 0 := by unfold B; rw [if_neg hxt]
      rw [hBz, hBx]; push Not at hxt; nlinarith

/-! ### The defender is a distribution (F2), and its density -/

/-- **Fact F2.** The arc masses `m_j = B(0) = (1 - W/a_j)⁺` sum to at most `1`. -/
theorem mass_le_one (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W) :
    ∑ j, B W (a j) 0 ≤ 1 := by
  have hWp := W_pos hs hW
  set P := univ.filter fun j => (0 : ℝ) < a j - W with hP
  have hsum : ∑ j, B W (a j) 0 = ∑ j ∈ P, (1 - W / a j) := by
    rw [hP, sum_filter]; exact sum_congr rfl fun j _ => by simp [B]
  rw [hsum]
  rcases P.eq_empty_or_nonempty with hPe | ⟨j0, hj0⟩
  · rw [hPe, sum_empty]; norm_num
  -- `S = (arcs outside P) ∪ {j0}`
  set S := insert j0 (univ \ P) with hS
  have hj0S : j0 ∉ univ \ P := by simp [hj0]
  have hcardS : (S.card : ℝ) = n - P.card + 1 := by
    rw [hS, card_insert_of_notMem hj0S, Nat.cast_add, Nat.cast_one,
      card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ P)]
  have hcompl : univ \ S = P.erase j0 := by
    ext i; by_cases h : i = j0 <;> simp [hS, h]
  have haS : a j0 ≤ aS a S :=
    single_le_sum (fun i _ => (hs.pos i).le) (mem_insert_self j0 _)
  have hWS := hW S ⟨j0, mem_insert_self _ _⟩
  rw [Wset, hcardS, hcompl] at hWS
  have hpos : ∀ i, 0 < a i := hs.pos
  have hden : ∑ i ∈ P.erase j0, 1 / a i + 1 / aS a S ≤ ∑ i ∈ P, 1 / a i := by
    rw [← add_sum_erase P _ hj0, add_comm]
    have : 1 / aS a S ≤ 1 / a j0 := one_div_le_one_div_of_le (hpos j0) haS
    linarith
  have hden_pos : 0 < ∑ i ∈ P.erase j0, 1 / a i + 1 / aS a S := by
    have : 0 < aS a S := lt_of_lt_of_le (hpos j0) haS
    have : 0 ≤ ∑ i ∈ P.erase j0, 1 / a i := sum_nonneg fun i _ => (one_div_pos.2 (hpos i)).le
    positivity
  have hP1 : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.2 ⟨j0, hj0⟩
  -- `W Σ_P 1/a ≥ |P| - 1`
  have hkey : (P.card : ℝ) - 1 ≤ W * ∑ i ∈ P, 1 / a i := by
    have h1 : ((n : ℝ) - (n - P.card + 1)) = P.card - 1 := by ring
    rw [h1, div_le_iff₀ hden_pos] at hWS
    nlinarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have : ∑ i ∈ P, W / a i = W * ∑ i ∈ P, 1 / a i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  linarith

/-- The arc masses `B(0)` lie in `[0, 1]`. -/
lemma mass_mem (hs : Star a) {W : ℝ} (hW : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W)
    (j : Fin n) : 0 ≤ B W (a j) 0 ∧ B W (a j) 0 ≤ 1 :=
  ⟨B_nonneg (W_pos hs hW), B_le_one (W_pos hs hW)⟩

/-- The escape probabilities come from the paper's density: for `y ≤ a_j - W`,
`B(y) = ∫_y^{a_j - W} W/(a_j - t)² dt`. -/
theorem B_eq_integral {W al y : ℝ} (hW : 0 < W) (hy : y ≤ al - W) :
    B W al y = ∫ t in y..(al - W), W / (al - t) ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc y (al - W), HasDerivAt (fun t => W / (al - t)) (W / (al - t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have hne : al - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun t => al - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub al
    convert (hasDerivAt_const t W).div h1 hne using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · unfold B
    split_ifs with h
    · rw [show al - (al - W) = W by ring, div_self hW.ne']
    · have : y = al - W := le_antisymm hy (not_lt.1 h)
      rw [this]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have : 0 < al - t := by linarith [ht.2]
    positivity

/-! ### The partition strategy (Lidbetter-Lin, Section 4) -/

/-- The attacker's partition strategy for `S`: box `i ∉ S` (arc `i`) with probability
`(1/a_i)/D`, the box `S ∪ centre` with probability `(1/a(S))/D`. If the trap is on arc `j ∉ S`,
the payoff is `W(S)`. -/
theorem partition_pays_arc (hs : Star a) (S : Finset (Fin n)) (hS : S.Nonempty) (j : Fin n)
    (hj : j ∈ univ \ S) :
    let D := ∑ i ∈ univ \ S, 1 / a i + 1 / aS a S
    ∑ i ∈ (univ \ S).erase j, (1 / a i) / D * a i + (1 / aS a S) / D * aS a S = Wset a S := by
  intro D
  have hpos := hs.pos
  have haS : 0 < aS a S := sum_pos (fun i _ => hpos i) hS
  have hD : 0 < D := by
    have : 0 ≤ ∑ i ∈ univ \ S, 1 / a i := sum_nonneg fun i _ => (one_div_pos.2 (hpos i)).le
    positivity
  have hterm : ∀ i ∈ (univ \ S).erase j, (1 / a i) / D * a i = 1 / D := fun i _ => by
    field_simp [(hpos i).ne']
  have hc : (((univ \ S).card - 1 : ℕ) : ℝ) = n - S.card - 1 := by
    rw [Nat.cast_sub (card_pos.2 ⟨j, hj⟩), card_sdiff_cast, Nat.cast_one]
  have hlast : (1 / aS a S) / D * aS a S = 1 / D := by field_simp
  rw [sum_congr rfl hterm, sum_const, card_erase_of_mem hj, nsmul_eq_mul, hc, hlast, Wset]
  change ((n : ℝ) - S.card - 1) * (1 / D) + 1 / D = ((n : ℝ) - S.card) / D
  ring

/-- If the trap is in the box `S ∪ centre`, the payoff is again `W(S)`. -/
theorem partition_pays_centre (hs : Star a) (S : Finset (Fin n)) (hS : S.Nonempty) :
    let D := ∑ i ∈ univ \ S, 1 / a i + 1 / aS a S
    ∑ i ∈ univ \ S, (1 / a i) / D * a i = Wset a S := by
  intro D
  have hpos := hs.pos
  have hterm : ∀ i ∈ univ \ S, (1 / a i) / D * a i = 1 / D := fun i _ => by
    field_simp [(hpos i).ne']
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_sdiff_cast, Wset]
  ring

/-- The partition strategy's probabilities sum to `1`. -/
theorem partition_probs (hs : Star a) (S : Finset (Fin n)) (hS : S.Nonempty) :
    let D := ∑ i ∈ univ \ S, 1 / a i + 1 / aS a S
    ∑ i ∈ univ \ S, (1 / a i) / D + (1 / aS a S) / D = 1 := by
  intro D
  have hpos := hs.pos
  have haS : 0 < aS a S := sum_pos (fun i _ => hpos i) hS
  have hD : 0 < D := by
    have : 0 ≤ ∑ i ∈ univ \ S, 1 / a i := sum_nonneg fun i _ => (one_div_pos.2 (hpos i)).le
    positivity
  rw [← sum_div, ← add_div, div_self hD.ne']

/-! ### The theorem -/

/-- `W*` exists: the guarantees `W(S)` over nonempty `S` have a greatest element. -/
theorem Wstar_exists (hs : Star a) :
    ∃ W, IsGreatest {w | ∃ S : Finset (Fin n), S.Nonempty ∧ Wset a S = w} W := by
  have hn : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hs.card_pos⟩, mem_univ _⟩
  have hne : (univ.filter fun S : Finset (Fin n) => S.Nonempty).Nonempty :=
    ⟨univ, mem_filter.2 ⟨mem_univ _, hn⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ (Wset a) hne
  refine ⟨Wset a S, ⟨S, (mem_filter.1 hS).2, rfl⟩, ?_⟩
  rintro w ⟨T, hT, rfl⟩
  exact hmax T (mem_filter.2 ⟨mem_univ _, hT⟩)

/-- **Theorem 1 (Jandhyala; star case of the Lidbetter-Lin conjecture).** On a star with every
arc shorter than `1/2`, let `W* = max_S W(S)`. Then
1. (attacker) for a maximising `S`, the partition strategy pays exactly `W*` whichever box holds
   the trap;
2. (defender) the defender's arc masses lie in `[0, 1]` with total at most `1` (the centre takes
   the rest), every interval inside an arc pays at most `W*`, and every connected set through the
   centre pays at most `W*`.
So `W*` is the value, the partition strategy is optimal, and so is the defender. -/
theorem booby_value (hs : Star a) {W : ℝ}
    (hW : IsGreatest {w | ∃ S : Finset (Fin n), S.Nonempty ∧ Wset a S = w} W) :
    (∃ S : Finset (Fin n), S.Nonempty ∧ Wset a S = W ∧
      (∀ j ∈ univ \ S, ∑ i ∈ (univ \ S).erase j,
          (1 / a i) / (∑ i ∈ univ \ S, 1 / a i + 1 / aS a S) * a i +
          (1 / aS a S) / (∑ i ∈ univ \ S, 1 / a i + 1 / aS a S) * aS a S = W) ∧
      ∑ i ∈ univ \ S, (1 / a i) / (∑ i ∈ univ \ S, 1 / a i + 1 / aS a S) * a i = W) ∧
    (∀ j, 0 ≤ B W (a j) 0 ∧ B W (a j) 0 ≤ 1) ∧ ∑ j, B W (a j) 0 ≤ 1 ∧
    (∀ j, ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ a j → (z - x) * (1 - (B W (a j) x - B W (a j) z)) ≤ W) ∧
    (∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ a j) → (∑ j, y j) * (∑ j, B W (a j) (y j)) ≤ W) := by
  have hle : ∀ S : Finset (Fin n), S.Nonempty → Wset a S ≤ W :=
    fun S hS => hW.2 ⟨S, hS, rfl⟩
  obtain ⟨S, hS, hSW⟩ := hW.1
  refine ⟨⟨S, hS, hSW, fun j hj => ?_, ?_⟩, mass_mem hs hle, mass_le_one hs hle,
    fun j x z hx hxz hz => interval_le hs hle j hx hxz hz, fun y hy => centre_le hs hle y hy⟩
  · rw [← hSW]; exact partition_pays_arc hs S hS j hj
  · rw [← hSW]; exact partition_pays_centre hs S hS

/-- The opening example: arcs `1/4, 1/4, 1/5, 1/5, 1/10`; the three-box partition
(`S` = the arcs `1/5, 1/5, 1/10`) guarantees `1/5`. -/
example : Wset ![(1 : ℝ) / 4, 1 / 4, 1 / 5, 1 / 5, 1 / 10] {2, 3, 4} = 1 / 5 := by
  rw [Wset, aS]
  have : (univ \ {2, 3, 4} : Finset (Fin 5)) = {0, 1} := by decide
  rw [this]
  simp [Finset.sum_pair, Finset.sum_insert]
  norm_num

end BoobyTrapStars

#print axioms BoobyTrapStars.lemma_L
#print axioms BoobyTrapStars.centre_le
#print axioms BoobyTrapStars.interval_le
#print axioms BoobyTrapStars.mass_le_one
#print axioms BoobyTrapStars.B_eq_integral
#print axioms BoobyTrapStars.partition_pays_arc
#print axioms BoobyTrapStars.Wstar_exists
#print axioms BoobyTrapStars.booby_value
