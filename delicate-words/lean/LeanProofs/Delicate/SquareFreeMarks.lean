/-
# Marked places are rare
-/
import LeanProofs.Delicate.SquareFreeWindow

namespace Delicate.Ternary

open Finset

/-- One of the two kinds of marks: the matches precede the mismatch. -/
def MarkedB (x : Word) (i : ℕ) : Prop :=
  ∃ p z k, 100000 ≤ p ∧ (z = i ∨ z + p = i) ∧ p ≤ 4 * k ∧ Hit (at' x) x.length z p k

theorem getElem?_rev {x : Word} {i : ℕ} (hi : i < x.length) :
    x.reverse[i]? = x[x.length - 1 - i]? := List.getElem?_reverse hi

theorem Marked.cases {x : Word} {i : ℕ} (h : Marked x i) :
    MarkedB x i ∨ MarkedB x.reverse (x.length - 1 - i) := by
  obtain ⟨p, z, hp, hz, hn, hne, ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩⟩ := h
  · exact Or.inl ⟨p, z, k, hp, hz, h1, h2, hn, hne, h3⟩
  · refine Or.inr ⟨p, x.length - 1 - (z + p), k, hp, by omega, h1, by omega, by simp; omega, ?_, ?_⟩
    · simp only [at']
      rw [getElem?_rev (by omega), getElem?_rev (by omega)]
      rw [show x.length - 1 - (x.length - 1 - (z + p)) = z + p by omega,
        show x.length - 1 - (x.length - 1 - (z + p) + p) = z by omega]
      exact hne.symm
    · intro y hy hy'
      simp only [at']
      rw [getElem?_rev (by omega), getElem?_rev (by omega)]
      have := h3 (x.length - 1 - (y + p)) (by omega) (by omega)
      rw [show x.length - 1 - (y + p) + p = x.length - 1 - y by omega] at this
      exact this.symm

theorem Marked.reverse {x : Word} {i : ℕ} (h : Marked x i) :
    Marked x.reverse (x.length - 1 - i) := by
  obtain ⟨p, z, hp, hz, hn, hne, hk⟩ := h
  refine ⟨p, x.length - 1 - (z + p), hp, by clear hk hne; omega,
    by clear hk hne; simp; omega, ?_, ?_⟩
  · rw [getElem?_rev (by omega), getElem?_rev (by omega)]
    rw [show x.length - 1 - (x.length - 1 - (z + p)) = z + p by omega,
      show x.length - 1 - (x.length - 1 - (z + p) + p) = z by omega]
    exact hne.symm
  · have key : ∀ y, y + p < x.length → x[x.length - 1 - (y + p)]? =
        x[x.length - 1 - (y + p) + p]? → x.reverse[y]? = x.reverse[y + p]? := by
      intro y hy h
      rw [getElem?_rev (by omega), getElem?_rev (by omega), h]
      congr 1; omega
    rcases hk with ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
    · exact Or.inr ⟨k, h1, by simp; omega, fun y hy hy' =>
        key y (by omega) (h3 _ (by omega) (by omega))⟩
    · exact Or.inl ⟨k, h1, by omega, fun y hy hy' => key y (by omega) (h3 _ (by omega) (by omega))⟩

open Classical in
theorem card_markedB {x : Word} (hx : SquareFree x) :
    ((range x.length).filter (MarkedB x)).card * 100000 ≤ 256 * x.length := by
  set n := x.length with hn
  set S := (range n ×ˢ range n).filter fun u : ℕ × ℕ =>
    100000 ≤ u.2 ∧ ∃ k, u.2 ≤ 4 * k ∧ Hit (at' x) x.length u.1 u.2 k
  -- one eighth of a dyadic band
  have eighth : ∀ D s, 1 ≤ D → (S.filter fun u =>
      8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D).card * D ≤ n := by
    intro D s hD
    set R := S.filter fun u => 8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D
    have hR : ∀ u ∈ R, 8 * D + s * D ≤ u.2 ∧ u.2 < 8 * D + s * D + D ∧
        ∃ k, u.2 ≤ 4 * k ∧ Hit (at' x) x.length u.1 u.2 k := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hu
      exact ⟨h2, h3, (mem_filter.1 h1).2.2⟩
    have sep : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → u.1 + u.2 + D < v.1 + v.2 ∨ v.1 + v.2 + D < u.1 + u.2 := by
      intro u hu v hv huv
      obtain ⟨a1, a2, k, a3, a4⟩ := hR u hu
      obtain ⟨b1, b2, l, b3, b4⟩ := hR v hv
      rcases le_total u.2 v.2 with hle | hle
      · exact hit_later_separated hx.sf a4 b4 hle (by omega) (by omega) (by omega) hD huv
      · exact (hit_later_separated hx.sf b4 a4 hle (by omega) (by omega) (by omega) hD huv.symm).symm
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
    refine dyadic_count S (fun u => u.2) 100000 (64 * n) (by norm_num)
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
  have hM : (range n).filter (MarkedB x) ⊆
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

open Classical in
/-- At most `512 n / 100000` places are marked. -/
theorem card_marked {x : Word} (hx : SquareFree x) :
    ((range x.length).filter (Marked x)).card * 100000 ≤ 512 * x.length := by
  have hsub : (range x.length).filter (Marked x) ⊆ (range x.length).filter (MarkedB x) ∪
      ((range x.length).filter (MarkedB x.reverse)).image fun i => x.length - 1 - i := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    rw [mem_range] at h1
    rcases h2.cases with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 h1, h⟩)
    · exact mem_union_right _ (mem_image.2 ⟨x.length - 1 - i,
        mem_filter.2 ⟨mem_range.2 (by omega), h⟩, by omega⟩)
  have h1 := card_markedB hx
  have h2 := card_markedB hx.reverse
  rw [List.length_reverse] at h2
  have := (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left card_image_le _
  linarith

theorem not_marked_of_short {x : Word} (hx : x.length ≤ 100000) (i : ℕ) : ¬ Marked x i := by
  rintro ⟨p, z, hp, -, hn, -⟩; omega

end Delicate.Ternary
