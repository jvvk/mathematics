/-
Thin rings (MathOverflow 398390): the paired-gap segment system.

For `0 ≤ b ≤ 1/2` put `f t = √(1 - t²)`, `g t = √(2t - t²)`, `a = 1 + f b`, `X = 1 + a + g b`.
The system consists of
* horizontal segments of half-length 1 centred at `(j X, j + 2k)`, and
* vertical segments of half-length `b` centred at `(j X ± a, j + 4k + 1)`,
for all integers `j, k`. Main theorem `covers`: every point of the plane is at distance exactly 1
from some point of the system. This is the construction of Codex's report (construction.md),
proof followed step by step; the concavity of `f t + f (1 - t)` is replaced by the identity
`(f t + g t)² = 1 + 2w + 2√(w (2 + w))` with `w = t (1 - t)`, which is monotone in `w`.
-/
import Mathlib

namespace ThinRings

open Real

noncomputable def f (t : ℝ) : ℝ := √(1 - t ^ 2)
noncomputable def g (t : ℝ) : ℝ := √(2 * t - t ^ 2)
noncomputable def a (b : ℝ) : ℝ := 1 + f b
noncomputable def X (b : ℝ) : ℝ := 1 + a b + g b

/-- A point on a horizontal segment: centre `(j X, j + 2k)`, half-length 1. -/
def OnHoriz (b : ℝ) (s : ℝ × ℝ) : Prop :=
  ∃ j k : ℤ, |s.1 - j * X b| ≤ 1 ∧ s.2 = j + 2 * k

/-- A point on a vertical segment: centre `(j X ± a, j + 4k + 1)`, half-length `b`. -/
def OnVert (b : ℝ) (s : ℝ × ℝ) : Prop :=
  ∃ j k : ℤ, (s.1 = j * X b + a b ∨ s.1 = j * X b - a b) ∧ |s.2 - (j + 4 * k + 1)| ≤ b

def OnSystem (b : ℝ) (s : ℝ × ℝ) : Prop := OnHoriz b s ∨ OnVert b s

/-! ### Facts about `f` and `g` -/

lemma f_nonneg (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
lemma g_nonneg (t : ℝ) : 0 ≤ g t := Real.sqrt_nonneg _

lemma f_sq {t : ℝ} (h : t ^ 2 ≤ 1) : f t ^ 2 = 1 - t ^ 2 := by
  unfold f; rw [Real.sq_sqrt]; linarith

lemma g_sq {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : g t ^ 2 = 2 * t - t ^ 2 := by
  unfold g; rw [Real.sq_sqrt]; nlinarith

lemma f_le_one (t : ℝ) : f t ≤ 1 := by
  unfold f; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t]

lemma g_le_one (t : ℝ) : g t ≤ 1 := by
  unfold g; rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (t - 1)]

/-- `f (1 - t) = g t`. -/
lemma f_one_sub (t : ℝ) : f (1 - t) = g t := by
  unfold f g; congr 1; ring

/-- `f` is antitone on `[0, ∞)`. -/
lemma f_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f t ≤ f s := by
  unfold f; apply Real.sqrt_le_sqrt; nlinarith

/-- `f (g c) = 1 - c` for `0 ≤ c ≤ 1`. -/
lemma f_g {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : f (g c) = 1 - c := by
  unfold f
  rw [g_sq h0 (by linarith)]
  rw [show 1 - (2 * c - c ^ 2) = (1 - c) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- Subadditivity used in (3): `g b - g t ≤ g (b - t)` for `0 ≤ t ≤ b ≤ 1`. -/
lemma g_sub_le {b t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hb : b ≤ 1) :
    g b - g t ≤ g (b - t) := by
  have h1 := g_sq ht (by linarith)
  have h2 := g_sq (show 0 ≤ b - t by linarith) (by linarith)
  have h3 := g_sq (show 0 ≤ b by linarith) (by linarith)
  have hP := g_nonneg t
  have hQ := g_nonneg (b - t)
  have hR := g_nonneg b
  -- (g t + g (b - t))² ≥ g b², and all are nonnegative
  have key : g b ^ 2 ≤ (g t + g (b - t)) ^ 2 := by
    nlinarith [mul_nonneg hP hQ, mul_nonneg ht (show 0 ≤ b - t by linarith)]
  have : g b ≤ g t + g (b - t) := by
    nlinarith [sq_nonneg (g b - (g t + g (b - t))), sq_nonneg (g b + (g t + g (b - t)))]
  linarith

/-- The width bound behind (2): for `b ≤ t ≤ 1 - b`, `f b + g b ≤ f t + g t`. -/
lemma width_mono {b t : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ t) (htb : t ≤ 1 - b) :
    f b + g b ≤ f t + g t := by
  have ht0 : 0 ≤ t := le_trans hb0 hbt
  have ht1 : t ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  set w := t * (1 - t) with hw
  set w0 := b * (1 - b) with hw0
  have hww : w0 ≤ w := by nlinarith
  have hw00 : 0 ≤ w0 := by nlinarith
  have hfs := f_sq (t := t) (by nlinarith)
  have hgs := g_sq ht0 (by linarith)
  have hfs0 := f_sq (t := b) (by nlinarith)
  have hgs0 := g_sq hb0 (by linarith)
  -- products: f t * g t = √(w (2 + w))
  have hprod : f t * g t = √(w * (2 + w)) := by
    unfold f g; rw [← Real.sqrt_mul (by nlinarith)]; congr 1; rw [hw]; ring
  have hprod0 : f b * g b = √(w0 * (2 + w0)) := by
    unfold f g; rw [← Real.sqrt_mul (by nlinarith)]; congr 1; rw [hw0]; ring
  have hpm : f b * g b ≤ f t * g t := by
    rw [hprod, hprod0]; apply Real.sqrt_le_sqrt; nlinarith
  have hsq : (f b + g b) ^ 2 ≤ (f t + g t) ^ 2 := by
    nlinarith
  have := f_nonneg t; have := g_nonneg t; have := f_nonneg b; have := g_nonneg b
  nlinarith [sq_nonneg (f b + g b - (f t + g t)), sq_nonneg (f b + g b + (f t + g t))]

/-! ### The two local witnesses -/

/-- Horizontal witness: a point at height offset `t ≤ 1` and horizontal offset `|x - c| ≤ 1 + f t`
from the centre `(c, L)` of a horizontal segment is at distance 1 from the segment. -/
lemma horiz_witness {c L x y t : ℝ} (ht : |y - L| = t) (ht1 : t ≤ 1)
    (hx : |x - c| ≤ 1 + f t) :
    ∃ u : ℝ, |u - c| ≤ 1 ∧ (x - u) ^ 2 + (y - L) ^ 2 = 1 := by
  have ht0 : 0 ≤ t := ht ▸ abs_nonneg _
  have hf := f_sq (t := t) (by nlinarith)
  have hf0 := f_nonneg t
  have hf1 := f_le_one t
  have hyL : (y - L) ^ 2 = t ^ 2 := by rw [← ht, sq_abs]
  rcases le_total c x with hcx | hxc
  · refine ⟨x - f t, ?_, ?_⟩
    · rw [abs_le] at hx ⊢; constructor <;> linarith
    · rw [hyL]; nlinarith
  · refine ⟨x + f t, ?_, ?_⟩
    · rw [abs_le] at hx ⊢; constructor <;> linarith
    · rw [hyL]; nlinarith

/-- Vertical witness, in local coordinates: horizontal offset `d` from the column, `a ≤ d`,
`d - a ≤ g (b - t)`, vertical offset `t < b` from the level. Then `r = f (d - a)` satisfies
`(d - a)² + r² = 1` and `1 - b + t ≤ r ≤ 1`. -/
lemma vert_radius {b d t : ℝ} (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (htb : t < b)
    (hd1 : a b ≤ d) (hd2 : d - a b ≤ g (b - t)) :
    (d - a b) ^ 2 + f (d - a b) ^ 2 = 1 ∧ 1 - b + t ≤ f (d - a b) := by
  have hg1 := g_le_one (b - t)
  have hdd : (d - a b) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by rw [f_sq hdd]; ring, ?_⟩
  have := f_anti (s := d - a b) (t := g (b - t)) (by linarith) hd2
  rw [f_g (by linarith) (by linarith)] at this
  linarith

/-- Every integer level of the right parity has a vertical segment directly above or below it. -/
lemma level_parity {j L : ℤ} (h : Even (L - j)) :
    ∃ k : ℤ, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ L + σ = j + 4 * k + 1 := by
  obtain ⟨e, he⟩ := h
  rcases Int.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, 1, Or.inl rfl, by omega⟩
  · exact ⟨k, -1, Or.inr rfl, by omega⟩

/-- Vertical witness in plane coordinates. -/
lemma vert_witness {b x y : ℝ} {j L : ℤ} (hb1 : b ≤ 1) (hpar : Even (L - j))
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {t : ℝ} (ht : |y - L| = t) (htb : t < b)
    (hd1 : a b ≤ ρ * (x - j * X b)) (hd2 : ρ * (x - j * X b) - a b ≤ g (b - t)) :
    ∃ s : ℝ × ℝ, OnVert b s ∧ (x - s.1) ^ 2 + (y - s.2) ^ 2 = 1 := by
  have ht0 : 0 ≤ t := ht ▸ abs_nonneg _
  obtain ⟨k, σ, hσ, hLσ⟩ := level_parity hpar
  set d := ρ * (x - j * X b)
  obtain ⟨hr1, hr2⟩ := vert_radius hb1 ht0 htb hd1 hd2
  set r := f (d - a b)
  have hr0 : r ≤ 1 := f_le_one _
  have hρ2 : ρ * ρ = 1 := by rcases hρ with h | h <;> subst h <;> norm_num
  have hσ2 : ((σ : ℝ)) * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have hLσR : (L : ℝ) + σ = j + 4 * k + 1 := by exact_mod_cast hLσ
  refine ⟨(j * X b + ρ * a b, y + σ * r), ⟨j, k, ?_, ?_⟩, ?_⟩
  · rcases hρ with h | h <;> subst h
    · left; simp
    · right; simp; ring
  · simp only
    rw [← hLσR]
    have : y + σ * r - (L + σ) = (y - L) + σ * (r - 1) := by ring
    rw [this]
    calc |(y - L) + σ * (r - 1)| ≤ |y - L| + |(σ : ℝ) * (r - 1)| := abs_add_le _ _
      _ = t + (1 - r) := by
          rw [ht, abs_mul]
          have : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
          rw [this, abs_of_nonpos (by linarith)]; ring
      _ ≤ b := by linarith
  · simp only
    have hx : x - (j * X b + ρ * a b) = ρ * (d - a b) := by
      simp only [d]; linear_combination (-(x - ↑j * X b)) * hρ2
    rw [hx, show y - (y + σ * r) = -(σ * r) by ring]
    have : (ρ * (d - a b)) ^ 2 + (-(σ * r)) ^ 2
        = (ρ * ρ) * (d - a b) ^ 2 + ((σ : ℝ) * σ) * r ^ 2 := by ring
    rw [this, hρ2, hσ2]; linarith

/-! ### The levels around a point -/

/-- Around any height `y` and column index `j` there are levels `L` (parity of `j`) and `L'`
(parity of `j + 1`) at vertical distances `t` and `1 - t`, with `0 ≤ t ≤ 1`. -/
lemma levels (j : ℤ) (y : ℝ) :
    ∃ L L' : ℤ, ∃ t : ℝ, Even (L - j) ∧ Even (L' - (j + 1)) ∧ 0 ≤ t ∧ t ≤ 1 ∧
      |y - L| = t ∧ |y - L'| = 1 - t := by
  set m := ⌊y⌋
  have h1 : (m : ℝ) ≤ y := Int.floor_le y
  have h2 : y < m + 1 := Int.lt_floor_add_one y
  rcases Int.even_or_odd (m - j) with he | ho
  · refine ⟨m, m + 1, y - m, he, ?_, by linarith, by linarith, ?_, ?_⟩
    · rw [show m + 1 - (j + 1) = m - j by ring]; exact he
    · rw [abs_of_nonneg (by linarith)]
    · push_cast; rw [abs_of_nonpos (by linarith)]; ring
  · refine ⟨m + 1, m, m + 1 - y, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
    · rw [show m + 1 - j = (m - j) + 1 by ring]; exact ho.add_one
    · rw [show m - (j + 1) = (m - j) - 1 by ring]; exact ho.sub_odd odd_one
    · push_cast; rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring

/-! ### Main theorem -/

lemma X_eq (b : ℝ) : X b = 2 + f b + g b := by unfold X a; ring

lemma X_pos (b : ℝ) : 0 < X b := by
  rw [X_eq]; have := f_nonneg b; have := g_nonneg b; linarith

/-- **Coverage.** For `0 ≤ b ≤ 1/2` every point of the plane is at distance exactly 1 from a
point of the paired-gap segment system. -/
theorem covers {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (p : ℝ × ℝ) :
    ∃ s : ℝ × ℝ, OnSystem b s ∧ (p.1 - s.1) ^ 2 + (p.2 - s.2) ^ 2 = 1 := by
  obtain ⟨x, y⟩ := p
  simp only
  have hX := X_pos b
  set j := ⌊x / X b⌋ with hj
  -- horizontal offset from column j, in [0, X)
  have hx0 : (j : ℝ) * X b ≤ x := by
    have := Int.floor_le (x / X b); rw [← hj] at this
    calc (j : ℝ) * X b ≤ x / X b * X b := by gcongr
      _ = x := by field_simp
  have hx1 : x < (j + 1) * X b := by
    have := Int.lt_floor_add_one (x / X b); rw [← hj] at this
    calc x = x / X b * X b := by field_simp
      _ < (j + 1) * X b := by gcongr
  obtain ⟨L, L', t, hL, hL', ht0, ht1, hyL, hyL'⟩ := levels j y
  have hft := f_nonneg t
  -- case 1: covered by the left horizontal
  by_cases c1 : x - j * X b ≤ 1 + f t
  · obtain ⟨u, hu, hd⟩ := horiz_witness (x := x) (c := j * X b) hyL ht1
      (by rw [abs_of_nonneg (by linarith)]; exact c1)
    exact ⟨(u, L), Or.inl ⟨j, (L - j) / 2, hu, by
      obtain ⟨e, he⟩ := hL
      have : (L - j) / 2 = e := by omega
      rw [this]; simp only; push_cast
      have : (L : ℝ) - j = e + e := by exact_mod_cast he
      linarith⟩, hd⟩
  -- case 2: covered by the right horizontal
  by_cases c2 : (j + 1) * X b - x ≤ 1 + f (1 - t)
  · obtain ⟨u, hu, hd⟩ := horiz_witness (x := x) (c := (j + 1) * X b) (L := L') hyL' (by linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
    exact ⟨(u, L'), Or.inl ⟨j + 1, (L' - (j + 1)) / 2, by push_cast; exact hu, by
      obtain ⟨e, he⟩ := hL'
      have : (L' - (j + 1)) / 2 = e := by omega
      rw [this]; simp only; push_cast
      have : (L' : ℝ) - (j + 1) = e + e := by exact_mod_cast he
      linarith⟩, hd⟩
  push Not at c1 c2
  have hb1 : b ≤ 1 := by linarith
  rw [f_one_sub] at c2
  have hsplit : (j + 1) * X b = j * X b + X b := by ring
  have hXe : X b = 1 + a b + g b := rfl
  have hXe2 := X_eq b
  have hgt : f t = g (1 - t) := by unfold f g; congr 1; ring
  -- the gap forces t < b or 1 - t < b
  have hgap : t < b ∨ 1 - t < b := by
    by_contra hcon
    push Not at hcon
    have := width_mono hb0 hcon.1 (by linarith [hcon.2])
    linarith
  rcases hgap with htb | htb
  · -- vertical to the right of column j
    have hfb := f_anti ht0 htb.le
    have h3 := g_sub_le ht0 htb.le hb1
    exact (vert_witness (x := x) (j := j) (L := L) hb1 hL (Or.inl rfl) hyL htb
      (by rw [one_mul]; unfold a; linarith)
      (by rw [one_mul]; linarith)).imp fun s hs => ⟨Or.inr hs.1, hs.2⟩
  · -- vertical to the left of column j + 1
    have ht' : 0 ≤ 1 - t := by linarith
    have hfb := f_anti ht' htb.le
    rw [f_one_sub] at hfb
    have h3 := g_sub_le ht' htb.le hb1
    obtain ⟨s, hs, hd⟩ := vert_witness (x := x) (j := j + 1) (L := L') hb1 hL' (ρ := -1) (Or.inr rfl)
      hyL' htb
      (by push_cast; unfold a; linarith)
      (by push_cast; linarith)
    exact ⟨s, Or.inr hs, hd⟩

end ThinRings
