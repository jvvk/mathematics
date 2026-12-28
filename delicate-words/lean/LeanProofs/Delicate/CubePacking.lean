/-
# Long near-cubes in a cube-free word are sparse

The packing lemmas for the cube-free case, in the language of `Packing.lean`: a hit at `c` with
displacement `p` is a mismatch between the letters at `c` and `c + p` that follows `k` matches.
-/
import LeanProofs.Delicate.Packing
import LeanProofs.Delicate.SquareFreeWindow

namespace Delicate

open Finset

variable {α : Type*}

/-- `x` has no cube inside `[0, n)`. -/
def CF (x : ℕ → α) (n : ℕ) : Prop :=
  ∀ i p, 1 ≤ p → i + 3 * p ≤ n → ¬ ∀ j < 2 * p, x (i + j) = x (i + j + p)

/-- Two displacements `p < q` that agree on `2 (q - p)` consecutive places give a cube. -/
theorem CF.not_two_shifts {x : ℕ → α} {n a p q : ℕ} (h : CF x n) (hpq : p < q)
    (hn : a + 3 * q ≤ n + 2 * p) (hx : ∀ z, a ≤ z → z < a + 2 * (q - p) → x (z + p) = x (z + q)) :
    False := by
  refine h (a + p) (q - p) (by omega) (by omega) fun j hj => ?_
  have := hx (a + j) (by omega) (by omega)
  rwa [show a + j + p = a + p + j by ring, show a + j + q = a + p + j + (q - p) by omega] at this

/-- The same with the shifts to the left. -/
theorem CF.not_two_shifts_left {x : ℕ → α} {n a p q : ℕ} (h : CF x n) (hpq : p < q)
    (hq : q ≤ a) (hn : a + 2 * (q - p) ≤ n + p)
    (hx : ∀ z, a ≤ z → z < a + 2 * (q - p) → x (z - p) = x (z - q)) : False := by
  refine h (a - q) (q - p) (by omega) (by omega) fun j hj => ?_
  have := hx (a + j) (by omega) (by omega)
  rw [show a + j - p = a - q + j + (q - p) by omega, show a + j - q = a - q + j by omega] at this
  exact this.symm

/-- **Packing.** Hits with `2 p - t` matches, for periods in a band, have centres far apart. The
centre of the hit `(c, p)` is `(2 c - p) / 2`, up to a constant. -/
theorem cube_hit_separated {x : ℕ → α} {n t c e p q : ℕ} (h : CF x n)
    (h1 : Hit x n c p (2 * p - t)) (h2 : Hit x n e q (2 * q - t)) (hpq : p ≤ q) (ht : t ≤ p)
    (hq : 2 * q + t ≤ 4 * p) (hne : (c, p) ≠ (e, q)) :
    c + 2 * p < e + t ∨ e + 3 * p < c + q + t := by
  obtain ⟨hc, hcn, hcx, hcm⟩ := h1
  obtain ⟨he, hen, hex, hem⟩ := h2
  by_contra hcon
  push Not at hcon
  rcases hpq.eq_or_lt with rfl | hlt
  · rcases lt_trichotomy c e with hce | rfl | hce
    · exact hcx (hem c (by omega) hce)
    · exact hne rfl
    · exact hex (hcm e (by omega) hce)
  · rcases le_total c e with hce | hce
    · refine h.not_two_shifts (a := c - 2 * (q - p)) hlt (by omega) fun z hz hz' => ?_
      rw [← hcm z (by omega) (by omega), ← hem z (by omega) (by omega)]
    · refine h.not_two_shifts_left (a := min (c + p) (e + q) - 2 * (q - p)) hlt (by omega) (by omega)
        fun z hz hz' => ?_
      have a1 := hcm (z - p) (by omega) (by omega)
      have a2 := hem (z - q) (by omega) (by omega)
      rw [show z - p + p = z by omega] at a1
      rw [show z - q + q = z by omega] at a2
      rw [a1, a2]

/-- Number of hits with periods in a band. -/
theorem cube_band {x : ℕ → α} {n t a a' B : ℕ} (h : CF x n) (ht : t ≤ a) (ha : 2 * a' + t ≤ 4 * a + 2)
    (hB : B + a' + 2 * t ≤ 5 * a + 1) (haa : a < a') (P : Finset (ℕ × ℕ))
    (hP : ∀ u ∈ P, a ≤ u.2 ∧ u.2 < a' ∧ Hit x n u.1 u.2 (2 * u.2 - t)) :
    P.card * (B + 1) ≤ 2 * n := by
  have sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      2 * u.1 + a' - u.2 + B < 2 * v.1 + a' - v.2 ∨ 2 * v.1 + a' - v.2 + B < 2 * u.1 + a' - u.2 := by
    intro u hu v hv huv
    obtain ⟨a1, a2, a3⟩ := hP u hu
    obtain ⟨b1, b2, b3⟩ := hP v hv
    rcases le_total u.2 v.2 with hle | hle
    · have := cube_hit_separated h a3 b3 hle (by omega) (by omega) huv
      omega
    · have := cube_hit_separated h b3 a3 hle (by omega) (by omega) huv.symm
      omega
  rcases P.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have hinj : Set.InjOn (fun u : ℕ × ℕ => 2 * u.1 + a' - u.2) (P : Set (ℕ × ℕ)) := by
    intro u hu v hv huv
    by_contra hne
    have := sep u hu v hv hne
    simp only at huv
    omega
  have hwn : 3 * a < n + t := by obtain ⟨b1, b2, k1, k2, -⟩ := hP w hw; omega
  rw [← card_image_of_injOn hinj]
  have h1 := card_le_of_separated (S := P.image fun u => 2 * u.1 + a' - u.2) (lo := 3 * a + a' - 2 * t)
    (len := 2 * n + 2 * t - 6 * a) (B := B) (by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
      obtain ⟨b1, b2, k1, k2, -⟩ := hP u hu
      omega) (by
      intro c hc e he hce
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
      obtain ⟨v, hv, rfl⟩ := mem_image.1 he
      have := sep u hu v hv (fun h => by simp [h] at hce)
      omega)
  have h2 := Nat.div_mul_le_self (2 * n + 2 * t - 6 * a - 1) (B + 1)
  calc _ ≤ ((2 * n + 2 * t - 6 * a - 1) / (B + 1) + 1) * (B + 1) := Nat.mul_le_mul_right _ h1
    _ = (2 * n + 2 * t - 6 * a - 1) / (B + 1) * (B + 1) + (B + 1) := by ring
    _ ≤ 2 * n := by omega

/-! ### Huge periods -/

/-- Hits with periods in a short band have later positions more than `D` apart. -/
theorem cube_later_separated {x : ℕ → α} {n D c e p q k l : ℕ} (h : CF x n)
    (h1 : Hit x n c p k) (h2 : Hit x n e q l) (hpq : p ≤ q) (hD : q ≤ p + D)
    (hk : 3 * D ≤ k) (hl : 3 * D ≤ l) (hD1 : 1 ≤ D) (hne : (c, p) ≠ (e, q)) :
    c + p + D < e + q ∨ e + q + D < c + p := by
  obtain ⟨hc, hcn, hcx, hcm⟩ := h1
  obtain ⟨he, hen, hex, hem⟩ := h2
  by_contra hcon
  push Not at hcon
  rcases hpq.eq_or_lt with rfl | hlt
  · rcases lt_trichotomy c e with hce | rfl | hce
    · exact hcx (hem c (by omega) hce)
    · exact hne rfl
    · exact hex (hcm e (by omega) hce)
  · refine h.not_two_shifts_left (a := min (c + p) (e + q) - 2 * (q - p)) hlt (by omega) (by omega)
      fun z hz hz' => ?_
    have a1 := hcm (z - p) (by omega) (by omega)
    have a2 := hem (z - q) (by omega) (by omega)
    rw [show z - p + p = z by omega] at a1
    rw [show z - q + q = z by omega] at a2
    rw [a1, a2]

/-- The place `i` belongs to a mismatch at displacement `p ≥ 100000` after `p / 2` matches. -/
def Huge (x : ℕ → α) (n i : ℕ) : Prop :=
  ∃ p z k, 100000 ≤ p ∧ (z = i ∨ z + p = i) ∧ p ≤ 2 * k ∧ Hit x n z p k

theorem not_huge_of_short {x : ℕ → α} {n i : ℕ} (hn : n ≤ 100000) : ¬ Huge x n i := by
  rintro ⟨p, z, k, hp, -, -, h⟩
  have := h.2.1
  omega


open Classical in
theorem card_huge {x : ℕ → α} {n : ℕ} (hx : CF x n) :
    ((range n).filter (Huge x n)).card * 100000 ≤ 256 * n := by
  set S := (range n ×ˢ range n).filter fun u : ℕ × ℕ =>
    100000 ≤ u.2 ∧ ∃ k, u.2 ≤ 2 * k ∧ Hit x n u.1 u.2 k
  -- one eighth of a dyadic band
  have eighth : ∀ D s, 1 ≤ D → (S.filter fun u =>
      8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D).card * D ≤ n := by
    intro D s hD
    set R := S.filter fun u => 8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D
    have hR : ∀ u ∈ R, 8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D ∧
        ∃ k, u.2 ≤ 2 * k ∧ Hit x n u.1 u.2 k := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hu
      exact ⟨h2, h3, (mem_filter.1 h1).2.2⟩
    have sep : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → u.1 + u.2 + D < v.1 + v.2 ∨ v.1 + v.2 + D < u.1 + u.2 := by
      intro u hu v hv huv
      obtain ⟨a1, a2, k, a3, a4⟩ := hR u hu
      obtain ⟨b1, b2, l, b3, b4⟩ := hR v hv
      rcases le_total u.2 v.2 with hle | hle
      · exact cube_later_separated hx a4 b4 hle (by omega) (by omega) (by omega) hD huv
      · exact (cube_later_separated hx b4 a4 hle (by omega) (by omega) (by omega) hD huv.symm).symm
    rcases R.eq_empty_or_nonempty with he | ⟨w, hw⟩
    · rw [he]; simp
    have hinj : Set.InjOn (fun u : ℕ × ℕ => u.1 + u.2) (R : Set (ℕ × ℕ)) := by
      intro u hu v hv huv
      by_contra hne
      have := sep u hu v hv hne
      simp only at huv
      omega
    rw [← card_image_of_injOn hinj]
    have hbd : ∀ u ∈ R, 8 * D ≤ u.1 + u.2 ∧ u.1 + u.2 < n := by
      intro u hu
      obtain ⟨a1, -, k, -, a4⟩ := hR u hu
      have := a4.2.1
      omega
    have h1 := card_le_of_separated (S := R.image fun u => u.1 + u.2) (lo := 8 * D)
      (len := n - 8 * D) (B := D) (by
        intro c hc
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
        have := hbd u hu
        omega) (by
        intro c hc e he hce
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
        obtain ⟨v, hv, rfl⟩ := mem_image.1 he
        have := sep u hu v hv (fun h => by simp [h] at hce)
        omega)
    have h2 := Nat.div_mul_le_self (n - 8 * D - 1) (D + 1)
    have h3 := hbd w hw
    calc _ ≤ ((n - 8 * D - 1) / (D + 1) + 1) * D := Nat.mul_le_mul_right _ h1
      _ ≤ n := by
        generalize (n - 8 * D - 1) / (D + 1) = m at h2
        have : m * (D + 1) = m * D + m := by ring
        have : (m + 1) * D = m * D + D := by ring
        omega
  have hS : S.card * 100000 ≤ 2 * (64 * n) := by
    refine Ternary.dyadic_count S (fun u => u.2) 100000 (64 * n) (by norm_num)
      (fun u hu => (mem_filter.1 hu).2.1) fun j => ?_
    set D := 12500 * 2 ^ j with hD
    have hD1 : 1 ≤ D := Nat.mul_pos (by norm_num) (by positivity)
    have hB : 100000 * 2 ^ j = 8 * D := by rw [hD]; ring
    rw [hB]
    have hsub : S.filter (fun u => 8 * D ≤ u.2 ∧ u.2 < 2 * (8 * D)) ⊆ (range 8).biUnion fun s =>
        S.filter fun u => 8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hu
      simp only [mem_biUnion, mem_range, mem_filter]
      have h4 : (u.2 - 8 * D) / D < 8 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have h5 := Nat.div_add_mod' (u.2 - 8 * D) D
      have h6 := Nat.mod_lt (u.2 - 8 * D) (show D > 0 by omega)
      exact ⟨_, h4, h1, by omega, by omega⟩
    calc _ ≤ (∑ s ∈ range 8, (S.filter fun u =>
          8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D).card) * (8 * D) :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = 8 * ∑ s ∈ range 8, (S.filter fun u =>
          8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D).card * D := by rw [← sum_mul]; ring
      _ ≤ 8 * ∑ _s ∈ range 8, n := Nat.mul_le_mul_left _ (sum_le_sum fun s _ => eighth D s hD1)
      _ = _ := by simp; ring
  have hM : (range n).filter (Huge x n) ⊆
      S.image (fun u => u.1) ∪ S.image (fun u => u.1 + u.2) := by
    intro i hi
    obtain ⟨-, p, z, k, h1, h2, h3, h4⟩ := mem_filter.1 hi
    have h5 := h4.2.1
    have hmem : (z, p) ∈ S := mem_filter.2 ⟨by simp; omega, h1, k, h3, h4⟩
    rcases h2 with rfl | rfl
    · exact mem_union_left _ (mem_image.2 ⟨_, hmem, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, hmem, rfl⟩)
  have := (card_le_card hM).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add card_image_le card_image_le
  linarith

end Delicate
