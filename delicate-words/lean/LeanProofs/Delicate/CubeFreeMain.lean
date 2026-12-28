/-
# Choosing the interval

A place is usable if flipping its letter gives a good context, no long periodic run ends just before
it, and it is not marked for huge periods. Averaging over all positions of an interval of 480 letters
finds one with a usable place near each end.
-/
import LeanProofs.Delicate.CubeFreeLoss
import LeanProofs.Delicate.CubePacking

namespace Delicate.Binary

open Finset

/-- A word as a function. -/
def at' (w : Word) : ℕ → Option Bool := fun i => w[i]?

theorem CubeFree.cf {w : Word} (h : CubeFree w) : CF (at' w) w.length := by
  intro i p hp hn hc
  refine cubeFree_iff.1 h i p ⟨hp, hn, fun k h1 h2 => ?_⟩
  have := hc (k - i) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

/-- A long run of some period ends just before `i`. -/
def Near (w : Word) (i : ℕ) : Prop :=
  ∃ h < 13, ∃ p, lo h ≤ p ∧ p < lo (h + 1) ∧ ∃ z, z + p = i ∧ Hit (at' w) w.length z p (2 * p - dd h)

/-- Least distance in band `h`. -/
def gap (h : ℕ) : ℕ := 5 * lo h + 1 - lo (h + 1) - 2 * dd h

theorem gap_values : ∀ h < 13, gap h + lo (h + 1) + 2 * dd h ≤ 5 * lo h + 1 ∧
    2 * lo (h + 1) + dd h ≤ 4 * lo h + 2 := by decide +kernel

theorem density : ∑ h ∈ range 13, (2 : ℚ) / (gap h + 1 : ℕ) < 105 / 1000 := by decide +kernel

open Classical in
theorem card_near {w : Word} (hw : CubeFree w) :
    (((range w.length).filter (Near w)).card : ℚ) ≤ 105 / 1000 * w.length := by
  set n := w.length with hn
  set P : ℕ → Finset (ℕ × ℕ) := fun h => (range n ×ˢ range n).filter fun u =>
    lo h ≤ u.2 ∧ u.2 < lo (h + 1) ∧ Hit (at' w) n u.1 u.2 (2 * u.2 - dd h) with hP
  have h1 : ∀ h ∈ range 13, ((P h).card : ℚ) ≤ 2 / (gap h + 1 : ℕ) * n := by
    intro h hh
    obtain ⟨a1, a2, -, -⟩ := lo_values.2 h (mem_range.1 hh)
    obtain ⟨b1, b2⟩ := gap_values h (mem_range.1 hh)
    have := cube_band hw.cf a2 b2 b1 a1 (P h) fun u hu => (mem_filter.1 hu).2
    have h' : ((P h).card : ℚ) * (gap h + 1 : ℕ) ≤ 2 * n := by exact_mod_cast this
    have hg : (0 : ℚ) < (gap h + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    exact h'
  have h2 : (range n).filter (Near w) ⊆ (range 13).biUnion fun h => (P h).image fun u => u.1 + u.2 := by
    intro i hi
    obtain ⟨-, h, hh, p, c1, c2, z, rfl, c3⟩ := mem_filter.1 hi
    have := c3.2.1
    exact mem_biUnion.2 ⟨h, mem_range.2 hh, mem_image.2 ⟨(z, p), mem_filter.2
      ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, c1, c2, c3⟩, rfl⟩⟩
  have h3 : ((range n).filter (Near w)).card ≤ ∑ h ∈ range 13, (P h).card :=
    (card_le_card h2).trans (card_biUnion_le.trans (sum_le_sum fun h _ => card_image_le))
  have h3' : (((range n).filter (Near w)).card : ℚ) ≤ ∑ h ∈ range 13, ((P h).card : ℚ) := by
    exact_mod_cast h3
  refine h3'.trans ((sum_le_sum h1).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right density.le (Nat.cast_nonneg _)

/-- Places that cannot be used. -/
def Barred (w : Word) (i : ℕ) : Prop := Near w i ∨ Huge (at' w) w.length i

open Classical in
theorem card_barred {w : Word} (hw : CubeFree w) :
    (((range w.length).filter (Barred w)).card : ℚ) ≤ 108 / 1000 * w.length := by
  have h1 := card_near hw
  have h2 := card_huge hw.cf
  have h2' : (((range w.length).filter (Huge (at' w) w.length)).card : ℚ) * 100000 ≤
      256 * w.length := by exact_mod_cast h2
  have h3 : (((range w.length).filter (Barred w)).card : ℚ) ≤
      ((range w.length).filter (Near w)).card +
      ((range w.length).filter (Huge (at' w) w.length)).card := by
    have : (range w.length).filter (Barred w) ⊆ (range w.length).filter (Near w) ∪
        (range w.length).filter (Huge (at' w) w.length) := by
      intro i hi
      obtain ⟨a1, a2⟩ := mem_filter.1 hi
      rcases a2 with a2 | a2
      · exact mem_union_left _ (mem_filter.2 ⟨a1, a2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨a1, a2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have : (0 : ℚ) ≤ w.length := Nat.cast_nonneg _
  linarith

/-- The context before place `i`, with the letter at `i` flipped. -/
def cut (w : Word) (i : ℕ) : Word := w.take i ++ [!w.getD i false]

theorem cut_length {w : Word} {i : ℕ} (hi : i < w.length) : (cut w i).length = i + 1 := by
  simp [cut]; omega

theorem cut_getElem?_lt {w : Word} {i k : ℕ} (hi : i < w.length) (hk : k < i) :
    (cut w i)[k]? = w[k]? := by
  rw [cut, List.getElem?_append_left (by simp; omega), List.getElem?_take, ite_eq_left hk]

theorem cut_getElem?_eq {w : Word} {i : ℕ} (hi : i < w.length) : (cut w i)[i]? ≠ w[i]? := by
  have h1 : (w.take i).length = i := by simp; omega
  rw [cut, List.getElem?_append_right (by omega), h1, Nat.sub_self, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem _ _ hi]
  simp

variable {E : CEst}

theorem side_cut {w : Word} (hw : CubeFree w) {i : ℕ} (hi : i < w.length) (hG : E.Good (cut w i))
    (hN : ¬ Near w i) : Side E (cut w i) := by
  refine ⟨Or.inr hG, ?_, fun h hh p h1 h2 => ?_⟩
  · rw [cut, List.dropLast_concat]
    exact hw.infix (List.take_prefix _ _).isInfix
  · rintro ⟨s, c1, c2, c3⟩
    obtain ⟨-, d1, d2, -⟩ := lo_values.2 h hh
    rw [cut_length hi] at c1 c2 c3
    refine hN ⟨h, hh, p, h1, h2, i - p, by omega, by omega, by omega, ?_, fun z hz hz' => ?_⟩
    · have := c3 (i - p) (by omega) (by omega)
      rw [show i - p + p = i by omega, cut_getElem?_lt hi (by omega)] at this
      change w[i - p]? ≠ w[i - p + p]?
      rw [show i - p + p = i by omega, this]
      exact cut_getElem?_eq hi
    · have := c3 z (by omega) (by omega)
      rwa [cut_getElem?_lt hi (by omega), cut_getElem?_lt hi (by omega)] at this

theorem getElem?_rev {w : Word} {i : ℕ} (hi : i < w.length) :
    w.reverse[i]? = w[w.length - 1 - i]? := List.getElem?_reverse hi

/-- **Huge periods.** If `y` differs from `w` at `i` and `j` and only between them, a cube of huge period
in `y` marks one of the two places. -/
theorem no_huge {w y : Word} {i j s p : ℕ} (hw : CubeFree w) (hlen : y.length = w.length)
    (hij : i ≤ j) (hj : j < w.length) (hout : ∀ k, k < i ∨ j < k → y[k]? = w[k]?)
    (hi' : y[i]? ≠ w[i]?) (hj' : y[j]? ≠ w[j]?) (hm : j < i + 480) (hp : 100000 ≤ p)
    (hc : CubeAt y s p) :
    Huge (at' w) w.length i ∨ Huge (at' w.reverse) w.reverse.length (w.length - 1 - j) := by
  obtain ⟨h0, h1, h2⟩ := id hc
  rw [hlen] at h1
  by_cases c0 : s + 3 * p ≤ i ∨ j < s
  · exfalso
    refine cubeFree_iff.1 hw s p ⟨h0, h1, fun k hk hk' => ?_⟩
    rw [← hout k (by omega), ← hout (k + p) (by omega)]
    exact h2 k hk hk'
  by_cases c1 : s + 2 * p ≤ i
  · refine Or.inl ⟨p, i - p, p, hp, Or.inr (by omega), by omega, by omega, by omega, ?_,
      fun z hz hz' => ?_⟩
    · have := h2 (i - p) (by omega) (by omega)
      change w[i - p]? ≠ w[i - p + p]?
      rw [show i - p + p = i by omega] at this ⊢
      rw [← hout (i - p) (by omega), this]
      exact hi'
    · change w[z]? = w[z + p]?
      rw [← hout z (by omega), ← hout (z + p) (by omega)]
      exact h2 z (by omega) (by omega)
  by_cases c2 : s + (p + 1) / 2 ≤ i
  · refine Or.inl ⟨p, i, (p + 1) / 2, hp, Or.inl rfl, by omega, by omega, by omega, ?_,
      fun z hz hz' => ?_⟩
    · have := h2 i (by omega) (by omega)
      change w[i]? ≠ w[i + p]?
      rw [← hout (i + p) (by omega), ← this]
      exact hi'.symm
    · change w[z]? = w[z + p]?
      rw [← hout z (by omega), ← hout (z + p) (by omega)]
      exact h2 z (by omega) (by omega)
  · refine Or.inr ⟨p, w.length - 1 - (j + p), (p + 1) / 2, hp, Or.inr (by omega), by omega, by omega,
      by simp; omega, ?_, fun z hz hz' => ?_⟩
    · have := h2 j (by omega) (by omega)
      change w.reverse[w.length - 1 - (j + p)]? ≠ w.reverse[w.length - 1 - (j + p) + p]?
      rw [getElem?_rev (by omega), getElem?_rev (by omega),
        show w.length - 1 - (w.length - 1 - (j + p)) = j + p by omega,
        show w.length - 1 - (w.length - 1 - (j + p) + p) = j by omega,
        ← hout (j + p) (by omega), ← this]
      exact hj'
    · change w.reverse[z]? = w.reverse[z + p]?
      rw [getElem?_rev (by omega), getElem?_rev (by omega)]
      have := h2 (w.length - 1 - (z + p)) (by omega) (by omega)
      rw [show w.length - 1 - (z + p) + p = w.length - 1 - z by omega, hout _ (by omega),
        hout _ (by omega)] at this
      exact this.symm

/-- A place that can be used from the left. -/
def Usable (E : CEst) (w : Word) (i : ℕ) : Prop := E.Good (cut w i) ∧ ¬ Barred w i

open Classical in
theorem block {w : Word} (hw : CubeFree w) {b : ℕ} (hb : b + 120 ≤ w.length)
    (h : ∀ i, b ≤ i → i < b + 120 → ¬ Usable E w i) :
    45 ≤ ((Ico b (b + 120)).filter (Barred w)).card := by
  refine (E.dense w b hw hb).trans (card_le_card fun i hi => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  have h3 := mem_Ico.1 h1
  refine mem_filter.2 ⟨h1, ?_⟩
  by_contra hc
  exact h i h3.1 h3.2 ⟨h2, hc⟩

open Classical in
theorem sum_blocks {w : Word} {m : ℕ} (hm : m + 119 ≤ w.length) :
    ∑ b ∈ range m, ((Ico b (b + 120)).filter (Barred w)).card ≤
      120 * ((range w.length).filter (Barred w)).card := by
  have h1 : ∀ b, ((Ico b (b + 120)).filter (Barred w)).card =
      ∑ r ∈ range 120, if Barred w (b + r) then 1 else 0 := by
    intro b
    rw [card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [h1]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((range w.length).filter (Barred w)).card fun r hr => ?_).trans
    (by simp)
  rw [mem_range] at hr
  rw [← card_filter, ← card_image_of_injective _ (add_left_injective r)]
  refine card_le_card fun i hi => ?_
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hi
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  rw [mem_range] at hb1
  exact mem_filter.2 ⟨mem_range.2 (by omega), hb2⟩

/-- **Two usable places.** -/
theorem exists_pair {w : Word} (hw : CubeFree w) (hn : 1400 ≤ w.length) :
    ∃ b i j, b + 480 ≤ w.length ∧ b ≤ i ∧ i < b + 120 ∧ b + 360 ≤ j ∧ j < b + 480 ∧
      Usable E w i ∧ Usable E w.reverse (w.length - 1 - j) := by
  classical
  by_contra hcon
  push Not at hcon
  set m := w.length - 479 with hm
  have h1 := sum_blocks (w := w) (m := m) (by omega)
  have h2 := sum_blocks (w := w.reverse) (m := m) (by simp; omega)
  have h3 := card_barred hw
  have h4 := card_barred hw.reverse
  rw [← sum_range_reflect] at h2
  have h5 : ∑ b ∈ range m, 45 ≤ ∑ b ∈ range m, (((Ico b (b + 120)).filter (Barred w)).card +
      ((Ico (m - 1 - b) (m - 1 - b + 120)).filter (Barred w.reverse)).card) := by
    refine sum_le_sum fun b hb => ?_
    rw [mem_range] at hb
    by_cases hL : ∃ i, b ≤ i ∧ i < b + 120 ∧ Usable E w i
    · obtain ⟨i, a1, a2, a3⟩ := hL
      refine le_trans (block (E := E) hw.reverse (by simp; omega) fun k hk hk' hu => ?_)
        (Nat.le_add_left _ _)
      refine hcon b i (w.length - 1 - k) (by omega) a1 a2 (by omega) (by omega) a3 ?_
      rwa [show w.length - 1 - (w.length - 1 - k) = k by omega]
    · push Not at hL
      exact le_trans (block (E := E) hw (by omega) hL) (Nat.le_add_right _ _)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h5
  rw [List.length_reverse] at h2 h4
  have h6 : (m : ℚ) * 45 ≤ 120 * ((range w.length).filter (Barred w)).card +
      120 * ((range w.length).filter (Barred w.reverse)).card := by
    exact_mod_cast h5.trans (Nat.add_le_add h1 h2)
  have h7 : (m : ℚ) = w.length - 479 := by rw [hm, Nat.cast_sub (by omega)]; norm_num
  have h8 : (1400 : ℚ) ≤ w.length := by exact_mod_cast hn
  rw [h7] at h6
  linarith

/-- **One usable place among the last 480.** -/
theorem exists_one {w : Word} (hw : CubeFree w) (hn : 480 ≤ w.length) (hn' : w.length < 1400) :
    ∃ i, w.length ≤ i + 480 ∧ i < w.length ∧ Usable E w i := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ r ∈ range 4, 45 ≤ ((Ico (w.length - 480 + 120 * r)
      (w.length - 480 + 120 * r + 120)).filter (Barred w)).card := by
    intro r hr
    rw [mem_range] at hr
    exact block (E := E) hw (by omega) fun i h1 h2 => hcon i (by omega) (by omega)
  have h2 : ∑ r ∈ range 4, ((Ico (w.length - 480 + 120 * r)
      (w.length - 480 + 120 * r + 120)).filter (Barred w)).card ≤
      ((range w.length).filter (Barred w)).card := by
    rw [← card_biUnion]
    · refine card_le_card fun i hi => ?_
      obtain ⟨r, hr, hi⟩ := mem_biUnion.1 hi
      obtain ⟨a1, a2⟩ := mem_filter.1 hi
      rw [mem_range] at hr
      rw [mem_Ico] at a1
      exact mem_filter.2 ⟨mem_range.2 (by omega), a2⟩
    · intro r _ r' _ hrr
      rw [Function.onFun, disjoint_left]
      intro i hi hi'
      have a1 := mem_Ico.1 (mem_filter.1 hi).1
      have a2 := mem_Ico.1 (mem_filter.1 hi').1
      omega
  have h3 := (sum_le_sum h1).trans h2
  have h4 := card_barred hw
  have h5 : (180 : ℚ) ≤ ((range w.length).filter (Barred w)).card := by
    exact_mod_cast (by simpa using h3 : 180 ≤ ((range w.length).filter (Barred w)).card)
  have h6 : (w.length : ℚ) < 1400 := by exact_mod_cast hn'
  linarith

theorem side_nil : Side E [] := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro u hu h; simp at h; exact hu h
  · rintro h hh p h1 h2 ⟨s, a1, a2, -⟩; simp at a2

/-- **Every nonempty cube-free binary word can be changed inside an interval of 480 letters into another
cube-free word.** -/
theorem exists_near (E : CEst) {w : Word} (hw : CubeFree w) (hn : w ≠ []) :
    ∃ v : Word, v.length = w.length ∧ CubeFree v ∧ v ≠ w ∧
      ∃ a, ∀ k, k < a ∨ a + 480 ≤ k → v[k]? = w[k]? := by
  rcases lt_or_ge w.length 480 with h | h
  · refine ⟨w.map (!·), by simp, ?_, ?_, 0, fun k hk => ?_⟩
    · intro u hu hs
      refine hw (u.map (!·)) (by simpa using hu) ?_
      have := hs.map (!·)
      simpa [Function.comp_def] using this
    · cases w with
      | nil => exact absurd rfl hn
      | cons a w => simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  rcases lt_or_ge w.length 1400 with h' | h'
  · obtain ⟨i, h1, h2, h3, h4⟩ := exists_one (E := E) hw h h'
    have hS := side_cut hw h2 h3 fun hh => h4 (Or.inl hh)
    obtain ⟨x, hx, hc⟩ := exists_fill (g := 480) hS (side_nil (E := E)) (by norm_num) le_rfl
      (fun x hx s p hp hc => by
        have := hc.2.1
        simp only [fill, List.length_append, cut_length h2, List.length_reverse, List.length_nil] at this
        omega)
    have hl : (fill (cut w i) [] x).length = i + 1 + 480 := by
      simp [fill, cut_length h2, hx]
    refine ⟨(fill (cut w i) [] x).take w.length, by simp [hl]; omega,
      hc.infix (List.take_prefix _ _).isInfix, fun he => ?_, i, fun k hk => ?_⟩
    · have := congrArg (fun z : Word => z[i]?) he
      simp only [List.getElem?_take, h2, ite_true] at this
      rw [fill_getElem?_left (by rw [cut_length h2]; omega)] at this
      exact cut_getElem?_eq h2 this
    · rcases hk with hk | hk
      · rw [List.getElem?_take, ite_eq_left (by omega),
          fill_getElem?_left (by rw [cut_length h2]; omega), cut_getElem?_lt h2 hk]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · obtain ⟨b, i, j, h1, h2, h3, h4, h5, ⟨u1, u2⟩, u3, u4⟩ := exists_pair (E := E) hw h'
    have hi : i < w.length := by omega
    have hj : w.length - 1 - j < w.reverse.length := by simp; omega
    have hS := side_cut hw hi u1 fun hh => u2 (Or.inl hh)
    have hT := side_cut hw.reverse hj u3 fun hh => u4 (Or.inl hh)
    have hSl := cut_length hi
    have hTl := cut_length hj
    -- the filled word against `w`
    have hlen : ∀ x : Word, x.length = j - i - 1 →
        (fill (cut w i) (cut w.reverse (w.length - 1 - j)) x).length = w.length := by
      intro x hx
      simp only [fill, List.length_append, List.length_reverse, hSl, hTl, hx]; omega
    have hr : ∀ x : Word, x.length = j - i - 1 → ∀ k, j ≤ k → k < w.length →
        (fill (cut w i) (cut w.reverse (w.length - 1 - j)) x)[k]? =
          (cut w.reverse (w.length - 1 - j))[w.length - 1 - k]? := by
      intro x hx k hk hk'
      have := fill_getElem?_right (S := cut w i) (T := cut w.reverse (w.length - 1 - j)) (x := x)
        (m := k - j)
      rw [hSl, hx, show i + 1 + (j - i - 1) + (k - j) = k by omega] at this
      rw [this, List.getElem?_reverse (by omega), hTl]
      congr 1; omega
    have hout : ∀ x : Word, x.length = j - i - 1 → ∀ k, k < i ∨ j < k →
        (fill (cut w i) (cut w.reverse (w.length - 1 - j)) x)[k]? = w[k]? := by
      rintro x hx k (hk | hk)
      · rw [fill_getElem?_left (by omega), cut_getElem?_lt hi hk]
      · rcases lt_or_ge k w.length with c | c
        · rw [hr x hx k hk.le c, cut_getElem?_lt hj (by omega), getElem?_rev (by omega)]
          congr 1; omega
        · rw [List.getElem?_eq_none (by rw [hlen x hx]; exact c), List.getElem?_eq_none c]
    have hi' : ∀ x : Word, (fill (cut w i) (cut w.reverse (w.length - 1 - j)) x)[i]? ≠ w[i]? := by
      intro x
      rw [fill_getElem?_left (by omega)]; exact cut_getElem?_eq hi
    have hj' : ∀ x : Word, x.length = j - i - 1 →
        (fill (cut w i) (cut w.reverse (w.length - 1 - j)) x)[j]? ≠ w[j]? := by
      intro x hx
      rw [hr x hx j le_rfl (by omega)]
      have := cut_getElem?_eq hj
      rwa [getElem?_rev (by omega), show w.length - 1 - (w.length - 1 - j) = j by omega] at this
    obtain ⟨x, hx, hc⟩ := exists_fill (g := j - i - 1) hS hT (by omega) (by omega)
      (fun x hx s p hp hc => by
        rcases no_huge hw (hlen x hx) (by omega) (by omega) (hout x hx) (hi' x) (hj' x hx) (by omega)
          hp hc with hh | hh
        · exact u2 (Or.inr hh)
        · exact u4 (Or.inr hh))
    exact ⟨_, hlen x hx, hc, fun he => hi' x (by rw [he]), i, fun k hk => hout x hx k (by omega)⟩

/-- Every nonempty cube-free binary word has another one of the same length at Hamming distance at
most 480. -/
theorem exists_hammingDist_le (E : CEst) {n : ℕ} (hn : 0 < n) (w : Fin n → Bool)
    (hw : CubeFree (List.ofFn w)) :
    ∃ v : Fin n → Bool, v ≠ w ∧ CubeFree (List.ofFn v) ∧ hammingDist v w ≤ 480 := by
  classical
  obtain ⟨y, h2, h1, h3, i, h4⟩ := exists_near E hw (by
    intro h; have := congrArg List.length h; simp at this; omega)
  rw [List.length_ofFn] at h2
  have hy : List.ofFn (fun k : Fin n => y[k.1]'(by omega)) = y :=
    List.ext_getElem (by simp [h2]) (by simp)
  refine ⟨fun k => y[k.1]'(by omega), ?_, by rwa [hy], ?_⟩
  · intro h
    rw [h] at hy
    exact h3 hy.symm
  · change (univ.filter fun k : Fin n => y[k.1]'(by omega) ≠ w k).card ≤ 480
    have hsub : (univ.filter fun k : Fin n => y[k.1]'(by omega) ≠ w k).image Fin.val ⊆
        Ico i (i + 480) := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
      by_contra hcon
      rw [mem_Ico] at hcon
      have := h4 k.1 (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_ofFn] at this
      simp only [k.2, dite_true, Option.some.injEq] at this
      exact (mem_filter.1 hk).2 this
    have := card_le_card hsub
    rwa [card_image_of_injective _ Fin.val_injective, Nat.card_Ico, Nat.add_sub_cancel_left] at this

/-- `w` is `k`-delicate cube-free: it is nonempty and cube-free, and changing between 1 and `k` of its
letters always creates a cube. -/
def IsDelicate (k : ℕ) {n : ℕ} (w : Fin n → Bool) : Prop :=
  0 < n ∧ CubeFree (List.ofFn w) ∧
    ∀ v : Fin n → Bool, 1 ≤ hammingDist w v → hammingDist w v ≤ k → ¬ CubeFree (List.ofFn v)

/-- No finite binary word is 480-delicate cube-free. -/
theorem not_isDelicate (E : CEst) {n : ℕ} (w : Fin n → Bool) : ¬ IsDelicate 480 w := by
  rintro ⟨hn, hw, h⟩
  obtain ⟨v, h1, h2, h3⟩ := exists_hammingDist_le E hn w hw
  rw [hammingDist_comm] at h3
  exact h v (hammingDist_pos.2 h1.symm) h3 h2

end Delicate.Binary
