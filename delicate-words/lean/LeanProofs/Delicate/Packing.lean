/-
# Long near-repetitions in a square-free word are sparse

The two packing lemmas behind the square-free case of Przybocki's Question 21. A word is a function
on `ℕ` read on `[0, n)`. `Hit x n c p k` says that the letters at `c` and `c + p` differ while the
`k` letters before them agree. Hits with comparable data have centres that are far apart, since two
close ones would give a square whose period is the difference of the two periods.
-/
import Mathlib

namespace Delicate

variable {α : Type*}

/-- `x` has no square inside `[0, n)`. -/
def SF (x : ℕ → α) (n : ℕ) : Prop :=
  ∀ i p, 1 ≤ p → i + 2 * p ≤ n → ¬ ∀ j < p, x (i + j) = x (i + j + p)

/-- The letters at `c`, `c + p` differ and the `k` letters before them agree. -/
def Hit (x : ℕ → α) (n c p k : ℕ) : Prop :=
  k ≤ c ∧ c + p < n ∧ x c ≠ x (c + p) ∧ ∀ z, c - k ≤ z → z < c → x z = x (z + p)

/-- Two displacements `p < q` that agree on `q - p` consecutive places give a square. -/
theorem SF.not_two_shifts {x : ℕ → α} {n a p q : ℕ} (h : SF x n) (hpq : p < q)
    (hn : a + 2 * q ≤ n + p) (hx : ∀ z, a ≤ z → z < a + (q - p) → x (z + p) = x (z + q)) :
    False := by
  refine h (a + p) (q - p) (by omega) (by omega) fun j hj => ?_
  have := hx (a + j) (by omega) (by omega)
  rwa [show a + j + p = a + p + j by ring, show a + j + q = a + p + j + (q - p) by omega] at this

/-- The same with the shifts to the left. -/
theorem SF.not_two_shifts_left {x : ℕ → α} {n a p q : ℕ} (h : SF x n) (hpq : p < q)
    (hq : q ≤ a) (hn : a + (q - p) ≤ n + p)
    (hx : ∀ z, a ≤ z → z < a + (q - p) → x (z - p) = x (z - q)) : False := by
  refine h (a - q) (q - p) (by omega) (by omega) fun j hj => ?_
  have := hx (a + j) (by omega) (by omega)
  rw [show a + j - p = a - q + j + (q - p) by omega, show a + j - q = a - q + j by omega] at this
  exact this.symm

/-- **Packing.** Hits whose match lengths `p - t`, `q - t` lie in `[B, 2B)` have centres more than
`B` apart. -/
theorem hit_separated {x : ℕ → α} {n t B c e p q : ℕ} (h : SF x n) (hB : 1 ≤ B)
    (h1 : Hit x n c p (p - t)) (h2 : Hit x n e q (q - t)) (hpq : p ≤ q)
    (hp : B ≤ p - t) (hq : q - t < 2 * B) (hne : (c, p) ≠ (e, q)) :
    c + B < e ∨ e + B < c := by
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
    · -- the sources overlap in the `q - p` places before `c`
      refine h.not_two_shifts (a := c - (q - p)) hlt (by omega) fun z hz hz' => ?_
      rw [← hcm z (by omega) (by omega), ← hem z (by omega) (by omega)]
    · -- the targets overlap in the `q - p` places before `min (c + p) (e + q)`
      refine h.not_two_shifts_left (a := min (c + p) (e + q) - (q - p)) hlt (by omega) (by omega)
        fun z hz hz' => ?_
      have a1 := hcm (z - p) (by omega) (by omega)
      have a2 := hem (z - q) (by omega) (by omega)
      rw [show z - p + p = z by omega] at a1
      rw [show z - q + q = z by omega] at a2
      rw [a1, a2]

/-- Hits with periods in `[A, A + D]` and matches of length at least `2 * D` (or just `≥ D` beyond
the difference) have later positions more than `D` apart. -/
theorem hit_later_separated {x : ℕ → α} {n D c e p q k l : ℕ} (h : SF x n)
    (h1 : Hit x n c p k) (h2 : Hit x n e q l) (hpq : p ≤ q) (hD : q ≤ p + D)
    (hk : 2 * D ≤ k) (hl : 2 * D ≤ l) (hD1 : 1 ≤ D) (hne : (c, p) ≠ (e, q)) :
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
  · refine h.not_two_shifts_left (a := min (c + p) (e + q) - (q - p)) hlt (by omega) (by omega)
      fun z hz hz' => ?_
    have a1 := hcm (z - p) (by omega) (by omega)
    have a2 := hem (z - q) (by omega) (by omega)
    rw [show z - p + p = z by omega] at a1
    rw [show z - q + q = z by omega] at a2
    rw [a1, a2]

/-- A set of integers in `[lo, lo + len)` with gaps greater than `B` has at most
`(len - 1) / (B + 1) + 1` elements. -/
theorem card_le_of_separated {S : Finset ℕ} {lo len B : ℕ} (hS : ∀ c ∈ S, lo ≤ c ∧ c < lo + len)
    (hsep : ∀ c ∈ S, ∀ e ∈ S, c < e → c + B < e) : S.card ≤ (len - 1) / (B + 1) + 1 := by
  have hinj : Set.InjOn (fun c => (c - lo) / (B + 1)) S := by
    intro c hc e he hce
    have key : ∀ c ∈ S, ∀ e ∈ S, c < e → (c - lo) / (B + 1) ≠ (e - lo) / (B + 1) := by
      intro c hc e he hlt hd
      have h1 := hsep c hc e he hlt
      have h2 := hS c hc
      have h3 : (c - lo) + 1 * (B + 1) ≤ e - lo := by omega
      have h4 := Nat.div_le_div_right (c := B + 1) h3
      rw [Nat.add_mul_div_right _ _ (Nat.succ_pos B)] at h4
      simp only [Nat.succ_eq_add_one] at h4
      rw [hd] at h4
      exact absurd h4 (Nat.not_succ_le_self _)
    rcases lt_trichotomy c e with h | h | h
    · exact absurd hce (key c hc e he h)
    · exact h
    · exact absurd hce.symm (key e he c hc h)
  calc S.card = (S.image fun c => (c - lo) / (B + 1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((len - 1) / (B + 1) + 1)).card := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
        have := hS c hc
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    _ = _ := Finset.card_range _

/-- **Hits per band, with the changed place in a window.** At most `W / B + 2` hits have match
length in `[B, 2B)` and `c + p` in a window of `W` places. -/
theorem band_window {x : ℕ → α} {n t B i₀ W : ℕ} (h : SF x n) (hB : 1 ≤ B) (hW : 1 ≤ W)
    (P : Finset (ℕ × ℕ)) (hP : ∀ u ∈ P, Hit x n u.1 u.2 (u.2 - t) ∧ B ≤ u.2 - t ∧ u.2 - t < 2 * B ∧
      i₀ ≤ u.1 + u.2 ∧ u.1 + u.2 < i₀ + W) : P.card * B ≤ W + 2 * B := by
  have sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 + B < v.1 ∨ v.1 + B < u.1 := by
    intro u hu v hv huv
    obtain ⟨a1, a2, a3, -⟩ := hP u hu
    obtain ⟨b1, b2, b3, -⟩ := hP v hv
    rcases le_total u.2 v.2 with hle | hle
    · exact hit_separated h hB a1 b1 hle a2 b3 huv
    · exact (hit_separated h hB b1 a1 hle b2 a3 huv.symm).symm
  have hinj : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    intro u hu v hv huv
    by_contra hne
    have := sep u hu v hv hne
    omega
  rw [← Finset.card_image_of_injOn hinj]
  have hlen : ∀ c ∈ P.image Prod.fst, (i₀ + 1 - (t + 2 * B)) ≤ c ∧
      c < (i₀ + 1 - (t + 2 * B)) + (W + B) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨⟨k1, k2, -⟩, a2, a3, a4, a5⟩ := hP u hu
    omega
  have := card_le_of_separated (B := B) hlen (by
    intro c hc e he hce
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    have := sep u hu v hv (fun h => by simp [h] at hce)
    omega)
  have h2 := Nat.div_mul_le_self (W + B - 1) (B + 1)
  calc _ ≤ ((W + B - 1) / (B + 1) + 1) * B := Nat.mul_le_mul_right _ this
    _ ≤ W + 2 * B := by
      generalize (W + B - 1) / (B + 1) = m at h2
      have : m * (B + 1) = m * B + m := by ring
      have : (m + 1) * B = m * B + B := by ring
      omega

/-- **Hits per band in the whole word**: at most `n / B`. -/
theorem band_global {x : ℕ → α} {n t B : ℕ} (h : SF x n) (hB : 1 ≤ B)
    (P : Finset (ℕ × ℕ)) (hP : ∀ u ∈ P, Hit x n u.1 u.2 (u.2 - t) ∧ B ≤ u.2 - t ∧
      u.2 - t < 2 * B) : P.card * B ≤ n := by
  have sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 + B < v.1 ∨ v.1 + B < u.1 := by
    intro u hu v hv huv
    obtain ⟨a1, a2, a3⟩ := hP u hu
    obtain ⟨b1, b2, b3⟩ := hP v hv
    rcases le_total u.2 v.2 with hle | hle
    · exact hit_separated h hB a1 b1 hle a2 b3 huv
    · exact (hit_separated h hB b1 a1 hle b2 a3 huv.symm).symm
  rcases P.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have hinj : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    intro u hu v hv huv
    by_contra hne
    have := sep u hu v hv hne
    omega
  have hBn : B < n := by obtain ⟨⟨k1, k2, -⟩, a2, -⟩ := hP w hw; omega
  rw [← Finset.card_image_of_injOn hinj]
  have := card_le_of_separated (S := P.image Prod.fst) (lo := B) (len := n - B) (B := B) (by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨⟨k1, k2, -⟩, a2, a3⟩ := hP u hu
    omega) (by
    intro c hc e he hce
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    have := sep u hu v hv (fun h => by simp [h] at hce)
    omega)
  have h2 := Nat.div_mul_le_self (n - B - 1) (B + 1)
  calc _ ≤ ((n - B - 1) / (B + 1) + 1) * B := Nat.mul_le_mul_right _ this
    _ ≤ n := by
      generalize (n - B - 1) / (B + 1) = m at h2
      have : m * (B + 1) = m * B + m := by ring
      have : (m + 1) * B = m * B + B := by ring
      omega

end Delicate
