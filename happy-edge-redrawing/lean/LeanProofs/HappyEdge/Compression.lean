import Mathlib

/-!
# The compression map of the happy-edge paper

Section 4 of "A happy edge is never redrawn in a shortest redrawing sequence" uses, for `0 < b ≤ 1/4`,
the map `φ_b : ℝ → (0,1)` that is the identity on `[b, 1-b]` and squeezes the two half-lines beyond it
into layers of width `b`:

* `φ_b y = b / (1 + b - y)` for `y < b`,
* `φ_b y = y` for `b ≤ y ≤ 1 - b`,
* `φ_b y = 1 - b / (y + b)` for `y > 1 - b`.

We define `φ` by one closed formula built from `min` and `max` (so that joint continuity in `(b, y)` is
immediate), prove the three piecewise descriptions, the range `(0,1)`, strict monotonicity, and the
explicit inverse `ψ` with its continuity.
-/

namespace HappyEdge

/-- The compression `φ_b y`, written as a sum of three monotone pieces. -/
noncomputable def phi (b y : ℝ) : ℝ :=
  b / (1 + b - min y b) + (max b (min y (1 - b)) - b) + (b - b / (max y (1 - b) + b))

/-- The explicit inverse `ψ_b w` of `φ_b` on `(0,1)`. -/
noncomputable def psi (b w : ℝ) : ℝ :=
  (1 + b - b / min w b) + (max b (min w (1 - b)) - b) + (b / (1 - max w (1 - b)) - 1)

variable {b y w : ℝ}

lemma phi_of_lt (hb : 0 < b) (hb4 : b ≤ 1 / 4) (hy : y < b) : phi b y = b / (1 + b - y) := by
  have h1 : min y b = y := min_eq_left hy.le
  have h2 : min y (1 - b) = y := min_eq_left (by linarith)
  have h3 : max y (1 - b) = 1 - b := max_eq_right (by linarith)
  have h4 : max b y = b := max_eq_left hy.le
  simp only [phi, h1, h2, h3, h4]
  have : (1 - b + b) = 1 := by ring
  rw [this]; ring

lemma phi_of_mid (_hb4 : b ≤ 1 / 4) (hy1 : b ≤ y) (hy2 : y ≤ 1 - b) : phi b y = y := by
  have h1 : min y b = b := min_eq_right hy1
  have h2 : min y (1 - b) = y := min_eq_left hy2
  have h3 : max y (1 - b) = 1 - b := max_eq_right hy2
  have h4 : max b y = y := max_eq_right hy1
  simp only [phi, h1, h2, h3, h4]
  have e1 : (1 + b - b) = 1 := by ring
  have e2 : (1 - b + b) = 1 := by ring
  rw [e1, e2]; ring

lemma phi_of_gt (hb4 : b ≤ 1 / 4) (hy : 1 - b < y) : phi b y = 1 - b / (y + b) := by
  have h1 : min y b = b := min_eq_right (by linarith)
  have h2 : min y (1 - b) = 1 - b := min_eq_right hy.le
  have h3 : max y (1 - b) = y := max_eq_left hy.le
  have h4 : max b (1 - b) = 1 - b := max_eq_right (by linarith)
  simp only [phi, h1, h2, h3, h4]
  have e1 : (1 + b - b) = 1 := by ring
  rw [e1]; ring

/-- `φ_b` is the identity on the band `[b, 1-b]`: the curves that avoid the slit do not move. -/
theorem phi_eq_self (hb4 : b ≤ 1 / 4) (hy1 : b ≤ y) (hy2 : y ≤ 1 - b) : phi b y = y :=
  phi_of_mid hb4 hy1 hy2

/-- `φ_b` takes values in the open interval `(0,1)`. -/
theorem phi_mem_Ioo (hb : 0 < b) (hb4 : b ≤ 1 / 4) (y : ℝ) : phi b y ∈ Set.Ioo 0 1 := by
  rcases lt_or_ge y b with hy | hy
  · rw [phi_of_lt hb hb4 hy]
    have hd : 0 < 1 + b - y := by linarith
    refine ⟨div_pos hb hd, ?_⟩
    rw [div_lt_one hd]; linarith
  rcases le_or_gt y (1 - b) with hy' | hy'
  · rw [phi_of_mid hb4 hy hy']; constructor <;> linarith
  · rw [phi_of_gt hb4 hy']
    have hd : 0 < y + b := by linarith
    refine ⟨?_, by have := div_pos hb hd; linarith⟩
    have : b / (y + b) < 1 := by rw [div_lt_one hd]; linarith
    linarith

/-- `φ_b` is strictly increasing, so it is injective at each height. -/
theorem phi_strictMono (hb : 0 < b) (hb4 : b ≤ 1 / 4) : StrictMono (phi b) := by
  intro y₁ y₂ h
  have key1 : ∀ y, y < b → phi b y < b := by
    intro y hy; rw [phi_of_lt hb hb4 hy]
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have key3 : ∀ y, 1 - b < y → 1 - b < phi b y := by
    intro y hy; rw [phi_of_gt hb4 hy]
    have hd : 0 < y + b := by linarith
    have : b / (y + b) < b := by rw [div_lt_iff₀ hd]; nlinarith
    linarith
  rcases lt_or_ge y₂ b with h2 | h2
  · have h1 : y₁ < b := lt_trans h h2
    rw [phi_of_lt hb hb4 h1, phi_of_lt hb hb4 h2]
    apply div_lt_div_of_pos_left hb (by linarith) (by linarith)
  rcases le_or_gt y₂ (1 - b) with h2' | h2'
  · rw [phi_of_mid hb4 h2 h2']
    rcases lt_or_ge y₁ b with h1 | h1
    · exact lt_of_lt_of_le (key1 y₁ h1) h2
    · rw [phi_of_mid hb4 h1 (by linarith)]; exact h
  · rcases le_or_gt y₁ (1 - b) with h1 | h1
    · have : phi b y₁ ≤ 1 - b := by
        rcases lt_or_ge y₁ b with h0 | h0
        · linarith [key1 y₁ h0]
        · rw [phi_of_mid hb4 h0 h1]; exact h1
      exact lt_of_le_of_lt this (key3 y₂ h2')
    · rw [phi_of_gt hb4 h1, phi_of_gt hb4 h2']
      have := div_lt_div_of_pos_left hb (by linarith : 0 < y₁ + b) (by linarith : y₁ + b < y₂ + b)
      linarith

lemma psi_of_lt (hb : 0 < b) (hb4 : b ≤ 1 / 4) (hw0 : 0 < w) (hw : w < b) :
    psi b w = 1 + b - b / w := by
  have h1 : min w b = w := min_eq_left hw.le
  have h2 : min w (1 - b) = w := min_eq_left (by linarith)
  have h3 : max w (1 - b) = 1 - b := max_eq_right (by linarith)
  have h4 : max b w = b := max_eq_left hw.le
  simp only [psi, h1, h2, h3, h4]
  have : (1 - (1 - b)) = b := by ring
  rw [this, div_self hb.ne']; ring

lemma psi_of_mid (hb : 0 < b) (_hb4 : b ≤ 1 / 4) (hw1 : b ≤ w) (hw2 : w ≤ 1 - b) : psi b w = w := by
  have h1 : min w b = b := min_eq_right hw1
  have h2 : min w (1 - b) = w := min_eq_left hw2
  have h3 : max w (1 - b) = 1 - b := max_eq_right hw2
  have h4 : max b w = w := max_eq_right hw1
  have e : (1 - (1 - b)) = b := by ring
  simp only [psi, h1, h2, h3, h4, e, div_self hb.ne']; ring

lemma psi_of_gt (hb : 0 < b) (hb4 : b ≤ 1 / 4) (hw : 1 - b < w) : psi b w = b / (1 - w) - b := by
  have h1 : min w b = b := min_eq_right (by linarith)
  have h2 : min w (1 - b) = 1 - b := min_eq_right hw.le
  have h3 : max w (1 - b) = w := max_eq_left hw.le
  have h4 : max b (1 - b) = 1 - b := max_eq_right (by linarith)
  simp only [psi, h1, h2, h3, h4]
  rw [div_self hb.ne']; ring

/-- `ψ_b` is a right inverse of `φ_b` on `(0,1)`, so `φ_b` maps `ℝ` onto `(0,1)`. -/
theorem phi_psi (hb : 0 < b) (hb4 : b ≤ 1 / 4) (hw : w ∈ Set.Ioo 0 1) : phi b (psi b w) = w := by
  obtain ⟨hw0, hw1⟩ := hw
  rcases lt_or_ge w b with h | h
  · rw [psi_of_lt hb hb4 hw0 h]
    have hlt : 1 + b - b / w < b := by
      have : 1 < b / w := by rw [lt_div_iff₀ hw0]; linarith
      linarith
    rw [phi_of_lt hb hb4 hlt]
    have : 1 + b - (1 + b - b / w) = b / w := by ring
    rw [this]; field_simp
  rcases le_or_gt w (1 - b) with h' | h'
  · rw [psi_of_mid hb hb4 h h', phi_of_mid hb4 h h']
  · rw [psi_of_gt hb hb4 h']
    have hd : 0 < 1 - w := by linarith
    have hgt : 1 - b < b / (1 - w) - b := by
      have : 1 < b / (1 - w) - b + b := by
        simp only [sub_add_cancel]; rw [lt_div_iff₀ hd]; linarith
      linarith
    rw [phi_of_gt hb4 hgt]
    have : b / (1 - w) - b + b = b / (1 - w) := by ring
    rw [this]; field_simp; ring

/-- `ψ_b` is a left inverse of `φ_b`. -/
theorem psi_phi (hb : 0 < b) (hb4 : b ≤ 1 / 4) (y : ℝ) : psi b (phi b y) = y :=
  (phi_strictMono hb hb4).injective (phi_psi hb hb4 (phi_mem_Ioo hb hb4 y))

/-- `φ` is jointly continuous in `(b, y)` on the whole plane (both denominators are at least `1`). -/
theorem continuous_phi : Continuous (fun p : ℝ × ℝ => phi p.1 p.2) := by
  unfold phi
  have hmin : Continuous (fun p : ℝ × ℝ => min p.2 p.1) := continuous_snd.min continuous_fst
  have hmax : Continuous (fun p : ℝ × ℝ => max p.2 (1 - p.1)) :=
    continuous_snd.max (continuous_const.sub continuous_fst)
  refine ((continuous_fst.div (continuous_const.add continuous_fst |>.sub hmin) ?_).add
    ((continuous_fst.max (continuous_snd.min (continuous_const.sub continuous_fst))).sub
      continuous_fst)).add (continuous_fst.sub (continuous_fst.div (hmax.add continuous_fst) ?_))
  · intro p; show (1 : ℝ) + p.1 - min p.2 p.1 ≠ 0
    have := min_le_right p.2 p.1; linarith
  · intro p; show max p.2 (1 - p.1) + p.1 ≠ 0
    have := le_max_right p.2 (1 - p.1); linarith

/-- The inverse `ψ` is jointly continuous on `{(b, w) : 0 < b, 0 < w < 1}`. -/
theorem continuousOn_psi :
    ContinuousOn (fun p : ℝ × ℝ => psi p.1 p.2) {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1} := by
  unfold psi
  apply ContinuousOn.add
  · apply ContinuousOn.add
    · apply ContinuousOn.sub (continuous_const.add continuous_fst).continuousOn
      apply ContinuousOn.div continuous_fst.continuousOn (continuous_snd.min continuous_fst).continuousOn
      rintro p ⟨h1, h2, -⟩; exact (lt_min h2 h1).ne'
    · exact ((continuous_fst.max (continuous_snd.min (continuous_const.sub continuous_fst))).sub
        continuous_fst).continuousOn
  · apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div continuous_fst.continuousOn
      (continuous_const.sub (continuous_snd.max (continuous_const.sub continuous_fst))).continuousOn
    rintro p ⟨h1, -, h3⟩
    have : max p.2 (1 - p.1) < 1 := max_lt h3 (by linarith)
    show (1 : ℝ) - max p.2 (1 - p.1) ≠ 0
    linarith

end HappyEdge
