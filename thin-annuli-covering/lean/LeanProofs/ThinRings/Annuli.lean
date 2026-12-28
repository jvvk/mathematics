/-
Thin rings (MathOverflow 398390): from the segment system to thin annuli, and the numbers.

* `annuli_cover`: scale the system by `λ = 1 - ε/2` and sample each segment at spacing at most `ε`;
  every point of the plane then lies in the closed annulus of radii `1 - ε, 1` about a sample.
* `centres_periodic`, `card_F_le`: the samples are a finite set `F` translated by the lattice
  `λ ℤ(X, 1) + λ ℤ(0, 4)` of covolume `4 X λ²`, with `|F| ≤ (4 + 4b) λ / ε + 8`.
* `density_bound`: `|F| · area(annulus) / (4 X λ²) ≤ 2π(1 + b)/X + 4πε/(Xλ)`.
* `value_at_b`, `beats_conjecture`: at `b = 1/22` the leading term is `46π/(44 + √483 + √43)`,
  which is below the conjectured `π √(51√17 - 107) / 16`.
The density of a periodic family of annuli is, by definition, (annuli per fundamental cell) times
(annulus area) divided by (cell area); `density_bound` bounds that quantity (counting with
multiplicity, so no distinctness of the samples is needed).
-/
import LeanProofs.ThinRings.Cover

namespace ThinRings

open Real

/-- Euclidean distance on `ℝ × ℝ`, written out. -/
noncomputable def ed (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

lemma ed_eq_dist (p q : ℝ × ℝ) :
    ed p q = dist (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) !₂[q.1, q.2] := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [ed, Real.dist_eq, sq_abs]

lemma ed_triangle (p q r : ℝ × ℝ) : ed p r ≤ ed p q + ed q r := by
  rw [ed_eq_dist, ed_eq_dist, ed_eq_dist]; exact dist_triangle _ _ _

lemma ed_comm (p q : ℝ × ℝ) : ed p q = ed q p := by
  unfold ed; congr 1; ring

/-- Scale factor `λ = 1 - ε/2`. -/
noncomputable def lam (ε : ℝ) : ℝ := 1 - ε / 2

/-- Number of sampling intervals on a horizontal segment. -/
noncomputable def nH (ε : ℝ) : ℕ := ⌈2 * lam ε / ε⌉₊
/-- Number of sampling intervals on a vertical segment. -/
noncomputable def nV (b ε : ℝ) : ℕ := ⌈2 * lam ε * b / ε⌉₊

/-- The annulus centres: scaled samples of the segment system. -/
def Centres (b ε : ℝ) : Set (ℝ × ℝ) :=
  {c | ∃ j k i : ℤ, 0 ≤ i ∧ i ≤ nH ε ∧
      c = (lam ε * (j * X b - 1 + 2 * i / nH ε), lam ε * (j + 2 * k))} ∪
  {c | ∃ j k i : ℤ, ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ 0 ≤ i ∧ i ≤ nV b ε ∧
      c = (lam ε * (j * X b + ρ * a b), lam ε * (j + 4 * k + 1 - b + 2 * i * b / nV b ε))}

/-- Grid approximation: every `u ∈ [-1, 1]` is within `1/n` of a grid point `-1 + 2i/n`. -/
lemma grid {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : |u| ≤ 1) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ |u - (-1 + 2 * i / n)| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at hu
  set z := (u + 1) * n / 2 with hz
  have hz0 : 0 ≤ z := by rw [hz]; apply div_nonneg _ (by norm_num); nlinarith
  have hzn : z ≤ n := by rw [hz, div_le_iff₀ (by norm_num)]; nlinarith
  refine ⟨round z, ?_, ?_, ?_⟩
  · rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
  · rw [round_eq]
    have : ⌊z + 1 / 2⌋ < (n : ℤ) + 1 := by
      rw [Int.floor_lt]; push_cast; linarith
    omega
  · have hr := abs_sub_round z
    have : u - (-1 + 2 * (round z : ℝ) / n) = 2 / n * (z - round z) := by
      rw [hz]; field_simp; ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 2 / (n : ℝ) * |z - round z| ≤ 2 / n * (1 / 2) := by gcongr
      _ = 1 / n := by ring

lemma lam_pos {ε : ℝ} (hε1 : ε ≤ 1) : 0 < lam ε := by unfold lam; linarith

/-- `λ / n ≤ ε / 2` whenever `n ≥ 2λ/ε`. -/
lemma spacing {ε c : ℝ} {n : ℕ} (hε : 0 < ε) (_hc : 0 ≤ c) (hn : 2 * c / ε ≤ n) :
    c / n ≤ ε / 2 ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · right; exact h
  left
  have hn' : (0 : ℝ) < n := by exact_mod_cast h
  rw [div_le_iff₀ hn']
  rw [div_le_iff₀ hε] at hn
  nlinarith

lemma nH_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 < nH ε := by
  unfold nH; apply Nat.ceil_pos.mpr; have := lam_pos hε1; positivity

lemma nV_pos {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 < nV b ε := by
  unfold nV; apply Nat.ceil_pos.mpr; have := lam_pos hε1; positivity

/-- Every point of the scaled system is within `ε/2` of a centre. -/
lemma near_centre {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℝ × ℝ}
    (hs : OnSystem b s) : ∃ c ∈ Centres b ε, ed (lam ε * s.1, lam ε * s.2) c ≤ ε / 2 := by
  have hl := lam_pos hε1
  rcases hs with ⟨j, k, hu, hy⟩ | ⟨j, k, hx, hv⟩
  · obtain ⟨i, hi0, hin, hi⟩ := grid (nH_pos hε hε1) (u := s.1 - j * X b) hu
    refine ⟨_, Or.inl ⟨j, k, i, hi0, hin, rfl⟩, ?_⟩
    have hnH := nH_pos hε hε1
    have hsp : lam ε / nH ε ≤ ε / 2 := by
      rcases spacing hε hl.le (Nat.le_ceil (2 * lam ε / ε)) with h | h
      · exact h
      · exact absurd h (Nat.pos_iff_ne_zero.mp hnH)
    unfold ed; simp only
    rw [hy, show lam ε * (j + 2 * k) - lam ε * (j + 2 * k) = 0 by ring,
      show lam ε * s.1 - lam ε * (j * X b - 1 + 2 * i / nH ε)
        = lam ε * (s.1 - j * X b - (-1 + 2 * i / nH ε)) by ring]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos hl]
    calc lam ε * |s.1 - j * X b - (-1 + 2 * i / nH ε)| ≤ lam ε * (1 / nH ε) := by gcongr
      _ = lam ε / nH ε := by ring
      _ ≤ ε / 2 := hsp
  · have hnV := nV_pos hb hε hε1
    have hv' : |(s.2 - (j + 4 * k + 1)) / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb, div_le_one hb]; exact hv
    obtain ⟨i, hi0, hin, hi⟩ := grid hnV hv'
    obtain ⟨ρ, hρ, hxρ⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ s.1 = j * X b + ρ * a b := by
      rcases hx with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    refine ⟨_, Or.inr ⟨j, k, i, ρ, hρ, hi0, hin, rfl⟩, ?_⟩
    have hsp : lam ε * b / nV b ε ≤ ε / 2 := by
      rcases spacing (c := lam ε * b) hε (mul_nonneg hl.le hb.le)
          (by rw [show 2 * (lam ε * b) / ε = 2 * lam ε * b / ε by ring]; exact Nat.le_ceil _)
          with h | h
      · exact h
      · exact absurd h (Nat.pos_iff_ne_zero.mp hnV)
    unfold ed; simp only
    rw [hxρ, sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq_eq_abs]
    have : lam ε * s.2 - lam ε * (j + 4 * k + 1 - b + 2 * i * b / nV b ε)
        = lam ε * b * ((s.2 - (j + 4 * k + 1)) / b - (-1 + 2 * i / nV b ε)) := by
      field_simp; ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc lam ε * b * |(s.2 - (j + 4 * k + 1)) / b - (-1 + 2 * i / nV b ε)|
        ≤ lam ε * b * (1 / nV b ε) := by gcongr
      _ = lam ε * b / nV b ε := by ring
      _ ≤ ε / 2 := hsp

/-- **Covering by thin annuli.** For `0 < b ≤ 1/2` and `0 < ε ≤ 1`, every point of the plane lies
in the closed annulus of radii `1 - ε` and `1` about some centre. -/
theorem annuli_cover {b ε : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : ℝ × ℝ) : ∃ c ∈ Centres b ε, 1 - ε ≤ ed p c ∧ ed p c ≤ 1 := by
  have hl := lam_pos hε1
  obtain ⟨s, hs, hd⟩ := covers hb0.le hb (p.1 / lam ε, p.2 / lam ε)
  obtain ⟨c, hc, hsc⟩ := near_centre hb0 hε hε1 hs
  set q : ℝ × ℝ := (lam ε * s.1, lam ε * s.2)
  have hpq : ed p q = lam ε := by
    unfold ed; simp only [q]
    have : (p.1 - lam ε * s.1) ^ 2 + (p.2 - lam ε * s.2) ^ 2
        = lam ε ^ 2 * ((p.1 / lam ε - s.1) ^ 2 + (p.2 / lam ε - s.2) ^ 2) := by
      field_simp
    rw [this, hd, mul_one, Real.sqrt_sq hl.le]
  refine ⟨c, hc, ?_, ?_⟩
  · have := ed_triangle p c q
    rw [ed_comm c q] at this
    unfold lam at hpq; linarith
  · have := ed_triangle p q c
    unfold lam at hpq; linarith

/-! ### Periodicity and the count per cell -/

/-- The finite set of centres in one period. -/
noncomputable def F (b ε : ℝ) : Finset (ℝ × ℝ) :=
  ((Finset.range 2 ×ˢ Finset.range (nH ε + 1)).image fun e =>
      (lam ε * (-1 + 2 * (e.2 : ℝ) / nH ε), lam ε * (2 * (e.1 : ℝ)))) ∪
  ((Finset.range 2 ×ˢ Finset.range (nV b ε + 1)).image fun e =>
      (lam ε * ((if e.1 = 0 then 1 else -1) * a b),
        lam ε * (1 - b + 2 * (e.2 : ℝ) * b / nV b ε)))

lemma card_F_le (b ε : ℝ) : ((F b ε).card : ℝ) ≤ 2 * (nH ε + 1) + 2 * (nV b ε + 1) := by
  have h := Finset.card_union_le
    ((Finset.range 2 ×ˢ Finset.range (nH ε + 1)).image fun e =>
      (lam ε * (-1 + 2 * (e.2 : ℝ) / nH ε), lam ε * (2 * (e.1 : ℝ))))
    ((Finset.range 2 ×ˢ Finset.range (nV b ε + 1)).image fun e =>
      (lam ε * ((if e.1 = 0 then 1 else -1) * a b),
        lam ε * (1 - b + 2 * (e.2 : ℝ) * b / nV b ε)))
  have h1 := Finset.card_image_le (s := Finset.range 2 ×ˢ Finset.range (nH ε + 1))
    (f := fun e => (lam ε * (-1 + 2 * (e.2 : ℝ) / nH ε), lam ε * (2 * (e.1 : ℝ))))
  have h2 := Finset.card_image_le (s := Finset.range 2 ×ˢ Finset.range (nV b ε + 1))
    (f := fun e => (lam ε * ((if e.1 = 0 then 1 else -1) * a b),
        lam ε * (1 - b + 2 * (e.2 : ℝ) * b / nV b ε)))
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1 h2
  have : (F b ε).card ≤ 2 * (nH ε + 1) + 2 * (nV b ε + 1) := by
    unfold F; omega
  exact_mod_cast this

/-- Every centre is a point of `F` translated by `λ (m X, m + 4n)`. -/
theorem centres_periodic {b ε : ℝ} {c : ℝ × ℝ} (hc : c ∈ Centres b ε) :
    ∃ f ∈ F b ε, ∃ m n : ℤ, c = (f.1 + lam ε * (m * X b), f.2 + lam ε * (m + 4 * n)) := by
  rcases hc with ⟨j, k, i, hi0, hin, rfl⟩ | ⟨j, k, i, ρ, hρ, hi0, hin, rfl⟩
  · obtain ⟨n, e, he, hk⟩ : ∃ n e : ℤ, (e = 0 ∨ e = 1) ∧ k = 2 * n + e :=
      ⟨k / 2, k % 2, by omega, by omega⟩
    refine ⟨(lam ε * (-1 + 2 * ((i.toNat : ℕ) : ℝ) / nH ε), lam ε * (2 * ((e.toNat : ℕ) : ℝ))),
      ?_, j, n, ?_⟩
    · unfold F; apply Finset.mem_union_left; apply Finset.mem_image.mpr
      exact ⟨(e.toNat, i.toNat), by simp; omega, rfl⟩
    · have hi : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi0
      have he' : ((e.toNat : ℕ) : ℝ) = e := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hi, he', hk]; push_cast; ext <;> simp only <;> ring
  · refine ⟨(lam ε * ((if (if ρ = 1 then 0 else 1) = 0 then 1 else -1) * a b),
      lam ε * (1 - b + 2 * ((i.toNat : ℕ) : ℝ) * b / nV b ε)), ?_, j, k, ?_⟩
    · unfold F; apply Finset.mem_union_right; apply Finset.mem_image.mpr
      exact ⟨((if ρ = 1 then 0 else 1), i.toNat), by
        simp only [Finset.mem_product, Finset.mem_range]; constructor
        · split_ifs <;> omega
        · omega, rfl⟩
    · have hi : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi0
      rw [hi]
      rcases hρ with h | h
      · subst h; simp; constructor <;> ring
      · subst h; norm_num; constructor <;> ring

/-- Annulus area `π (1 - (1 - ε)²) = 2π ε λ`. -/
lemma annulus_area (ε : ℝ) : π * (1 - (1 - ε) ^ 2) = 2 * π * ε * lam ε := by
  unfold lam; ring

/-- **Density bound.** Annuli per cell times annulus area, divided by the cell area `4 X λ²`. -/
theorem density_bound {b ε : ℝ} (hb0 : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (F b ε).card * (π * (1 - (1 - ε) ^ 2)) / (4 * X b * lam ε ^ 2)
      ≤ 2 * π * (1 + b) / X b + 4 * π * ε / (X b * lam ε) := by
  have hl := lam_pos hε1
  have hX := X_pos b
  have hc := card_F_le b ε
  have hH : (nH ε : ℝ) < 2 * lam ε / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hV : (nV b ε : ℝ) < 2 * lam ε * b / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcard : ((F b ε).card : ℝ) ≤ (4 + 4 * b) * lam ε / ε + 8 := by
    have : (4 + 4 * b) * lam ε / ε + 8
        = 2 * ((2 * lam ε / ε + 1) + 1) + 2 * ((2 * lam ε * b / ε + 1) + 1) := by ring
    rw [this]; linarith
  rw [annulus_area, div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ 2 * π * ε * lam ε := by have := Real.pi_pos; positivity
  calc ((F b ε).card : ℝ) * (2 * π * ε * lam ε)
      ≤ ((4 + 4 * b) * lam ε / ε + 8) * (2 * π * ε * lam ε) := by gcongr
    _ = (2 * π * (1 + b) / X b + 4 * π * ε / (X b * lam ε)) * (4 * X b * lam ε ^ 2) := by
      field_simp; ring

/-! ### The numbers at `b = 1/22` -/

lemma f_b : f (1 / 22) = √483 / 22 := by
  unfold f
  rw [show (1 : ℝ) - (1 / 22) ^ 2 = 483 / 22 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma g_b : g (1 / 22) = √43 / 22 := by
  unfold g
  rw [show (2 : ℝ) * (1 / 22) - (1 / 22) ^ 2 = 43 / 22 ^ 2 by norm_num,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The leading term at `b = 1/22`. -/
theorem value_at_b : 2 * π * (1 + 1 / 22) / X (1 / 22) = 46 * π / (44 + √483 + √43) := by
  rw [X_eq, f_b, g_b]
  have : 0 < 44 + √483 + √43 := by positivity
  field_simp; ring

/-- The construction beats the conjectured optimum `π √(51√17 - 107) / 16 ≈ 1.99542`. -/
theorem beats_conjecture : 46 * π / (44 + √483 + √43) < π * √(51 * √17 - 107) / 16 := by
  have h483 : (21.977 : ℝ) < √483 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h43 : (6.557 : ℝ) < √43 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h17 : (4.1231 : ℝ) < √17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hin : (10.16 : ℝ) < √(51 * √17 - 107) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hpi := Real.pi_pos
  have hden : 0 < 44 + √483 + √43 := by positivity
  rw [div_lt_iff₀ hden]
  have : 46 * π < 0.635 * π * (44 + √483 + √43) := by nlinarith
  nlinarith

/-- Headline: for `ε ≤ 1` the explicit family at `b = 1/22` has density at most
`46π/(44 + √483 + √43) + 4πε/(Xλ)`, and the leading term is below the conjectured value. -/
theorem headline {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ p : ℝ × ℝ, ∃ c ∈ Centres (1 / 22) ε, 1 - ε ≤ ed p c ∧ ed p c ≤ 1) ∧
    (F (1 / 22) ε).card * (π * (1 - (1 - ε) ^ 2)) / (4 * X (1 / 22) * lam ε ^ 2)
      ≤ 46 * π / (44 + √483 + √43) + 4 * π * ε / (X (1 / 22) * lam ε) ∧
    46 * π / (44 + √483 + √43) < π * √(51 * √17 - 107) / 16 := by
  refine ⟨annuli_cover (by norm_num) (by norm_num) hε hε1, ?_, beats_conjecture⟩
  have := density_bound (b := 1 / 22) (by norm_num) hε hε1
  rwa [value_at_b] at this

end ThinRings
