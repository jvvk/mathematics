/-
# Fewer bad fillings than fillings
-/
import LeanProofs.Delicate.CubeFreeFill

namespace Delicate.Binary

open Finset

/-- Bound for the cubes with `2 p` letters in the gap. -/
def lossB : ℚ := ∑ p ∈ Ico 14 241, (if p < 100 then 5553 else 192400) / lam ^ (2 * p)

/-- Bound for the cubes that end soon after the start of the gap. -/
def lossC : ℚ := ∑ h ∈ range 13, ((lo (h + 1) - lo h : ℕ) : ℚ) * 3 / lam ^ dd h

theorem lossB_lt : lossB < 28 / 100 := by
  unfold lossB lam
  decide +kernel

theorem lossC_lt : lossC < 28 / 1000 := by
  unfold lossC lam
  decide +kernel

theorem lossD_lt : (600000000000 : ℚ) / lam ^ 160 < 1 / 1000 := by
  unfold lam
  decide +kernel

theorem ext_nonneg (S : Word) (h : ℕ) : (0 : ℚ) ≤ ext S h := Nat.cast_nonneg _

section
variable {E : CEst} {S T : Word} {g : ℕ}

theorem f_ge (hS : S = [] ∨ E.Good S) : 15 / 100 ≤ E.f S := by
  rcases hS with rfl | h
  · rw [E.f_nil]; norm_num
  · exact E.f_good S h

theorem lam_sub {a b : ℕ} (h : b ≤ a) : lam ^ (a - b) = lam ^ a / lam ^ b := by
  rw [eq_div_iff (pow_pos lam_pos _).ne', ← pow_add, Nat.sub_add_cancel h]

theorem card_A (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480) :
    ((badA S T g 100).card : ℚ) ≤ 9 / 100 * (E.f S * E.f T * lam ^ g) := by
  classical
  have h1 := f_ge hS.good
  have h2 := f_ge hT.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  by_cases h0 : S = []
  · have : badA S T g 100 = ∅ := filter_eq_empty_iff.2 fun x _ hx => hx.1 h0
    rw [this, card_empty]
    have : 0 ≤ E.f S * E.f T * lam ^ g := by positivity
    push_cast; linarith
  · have hG := hS.good.resolve_left h0
    have a1 := E.middle S hG
    have a2 := E.upper T (g - 100) hT.good (by omega) (by omega)
    have a3 := (Nat.cast_le (α := ℚ)).2 (card_badA S T (g := g) (m := 100) (by omega))
    rw [Nat.cast_mul] at a3
    refine a3.trans ((mul_le_mul a1 a2 (ext_nonneg _ _) (by have := lam_pos; positivity)).trans
      (le_of_eq ?_))
    rw [lam_sub (by omega)]
    have := (pow_pos lam_pos 100).ne'
    generalize lam ^ 100 = L at *
    generalize lam ^ g = G at *
    field_simp
    ring

/-- Coefficient of the extension bound. -/
def cc (h : ℕ) : ℚ := if h < 12 then 20 else 3

theorem ext_le (hS : S = [] ∨ E.Good S) {h : ℕ} (hh : h ≤ 500) :
    (ext S h : ℚ) ≤ cc h * E.f S * lam ^ h := by
  unfold cc
  split
  · exact E.upper_short S h hS hh
  · exact E.upper S h hS (by omega) hh

theorem cc_sum {L : ℕ} (hL : 24 ≤ L) (hL' : L ≤ 480) :
    ∑ l ∈ range (L + 1), cc l * cc (L - l) ≤ 5553 := by
  have h1 : ∀ l ∈ range (L + 1), cc l * cc (L - l) ≤
      9 + 51 * (if l < 12 then 1 else 0) + 51 * (if L < l + 12 then 1 else 0) := by
    intro l hl
    rw [mem_range] at hl
    unfold cc
    by_cases c1 : l < 12
    · have c2 : ¬ L - l < 12 := by omega
      have c3 : ¬ L < l + 12 := by omega
      simp only [c1, c2, c3, ite_true, ite_false]; norm_num
    · by_cases c3 : L < l + 12
      · have c2 : L - l < 12 := by omega
        simp only [c1, c2, c3, ite_true, ite_false]; norm_num
      · have c2 : ¬ L - l < 12 := by omega
        simp only [c1, c2, c3, ite_false]; norm_num
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, sum_const,
    card_range, nsmul_eq_mul]
  have h2 : ((range (L + 1)).filter fun l => l < 12).card ≤ 12 := by
    refine (card_le_card (t := range 12) fun l hl => ?_).trans (by simp)
    exact mem_range.2 (mem_filter.1 hl).2
  have h3 : ((range (L + 1)).filter fun l => L < l + 12).card ≤ 12 := by
    refine (card_le_card (t := Ico (L - 11) (L + 1)) fun l hl => ?_).trans (by simp; omega)
    have := mem_filter.1 hl
    have := mem_range.1 this.1
    exact mem_Ico.2 (by omega)
  have h2' : (((range (L + 1)).filter fun l => l < 12).card : ℚ) ≤ 12 := by exact_mod_cast h2
  have h3' : (((range (L + 1)).filter fun l => L < l + 12).card : ℚ) ≤ 12 := by exact_mod_cast h3
  have h4 : (L : ℚ) ≤ 480 := by exact_mod_cast hL'
  push_cast
  linarith

theorem cc_sum' {L : ℕ} (hL' : L ≤ 480) : ∑ l ∈ range (L + 1), cc l * cc (L - l) ≤ 192400 := by
  have h1 : ∀ l ∈ range (L + 1), cc l * cc (L - l) ≤ 400 := by
    intro l _
    unfold cc
    split <;> split <;> norm_num
  refine (sum_le_sum h1).trans ?_
  have h4 : (L : ℚ) ≤ 480 := by exact_mod_cast hL'
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast; linarith

theorem card_B (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480) :
    ((((Ico 14 241).biUnion fun p => (range (g - 2 * p + 1)).biUnion fun l =>
      if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) ≤
      28 / 100 * (E.f S * E.f T * lam ^ g) := by
  classical
  have h1 := f_ge hS.good
  have h2 := f_ge hT.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  have hU : 0 ≤ E.f S * E.f T * lam ^ g := by positivity
  have key : ∀ p ∈ Ico 14 241, ((((range (g - 2 * p + 1)).biUnion fun l =>
      if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) ≤
      (if p < 100 then 5553 else 192400) / lam ^ (2 * p) * (E.f S * E.f T * lam ^ g) := by
    intro p hp
    rw [mem_Ico] at hp
    have hp0 : (0 : ℚ) < lam ^ (2 * p) := pow_pos lam_pos _
    by_cases hpg : 2 * p ≤ g
    swap
    · rw [card_eq_zero.2]
      · have : (0 : ℚ) ≤ (if p < 100 then 5553 else 192400) := by split <;> norm_num
        push_cast; positivity
      · refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨l, _, h⟩ := mem_biUnion.1 hx
        rw [ite_eq_right (by omega)] at h
        simp at h
    have a1 : ∀ l ∈ range (g - 2 * p + 1), (((if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) ≤
        cc l * cc (g - 2 * p - l) * (E.f S * E.f T * lam ^ (g - 2 * p)) := by
      intro l hl
      rw [mem_range] at hl
      rw [ite_eq_left (by omega)]
      have b1 : ((badB S T g p l).card : ℚ) ≤ ext S l * ext T (g - 2 * p - l) := by
        exact_mod_cast card_badB S T (by omega)
      have b2 := ext_le hS.good (h := l) (by omega)
      have b3 := ext_le hT.good (h := g - 2 * p - l) (by omega)
      have b4 : (0 : ℚ) ≤ cc l := by unfold cc; split <;> norm_num
      refine (b1.trans (mul_le_mul b2 b3 (ext_nonneg _ _)
        (by have := lam_pos; positivity))).trans (le_of_eq ?_)
      rw [show lam ^ (g - 2 * p) = lam ^ l * lam ^ (g - 2 * p - l) by rw [← pow_add]; congr 1; omega]
      ring
    have a2 : (((range (g - 2 * p + 1)).biUnion fun l =>
        if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℚ) ≤ ∑ l ∈ range (g - 2 * p + 1),
        (((if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) := by
      exact_mod_cast card_biUnion_le
    refine (a2.trans (sum_le_sum a1)).trans ?_
    rw [← sum_mul, lam_sub hpg]
    have a3 : ∑ l ∈ range (g - 2 * p + 1), cc l * cc (g - 2 * p - l) ≤
        (if p < 100 then 5553 else 192400) := by
      split
      · exact cc_sum (by omega) (by omega)
      · exact cc_sum' (by omega)
    calc _ = (∑ l ∈ range (g - 2 * p + 1), cc l * cc (g - 2 * p - l)) / lam ^ (2 * p) *
          (E.f S * E.f T * lam ^ g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a3 hp0.le) hU
  have a4 : ((((Ico 14 241).biUnion fun p => (range (g - 2 * p + 1)).biUnion fun l =>
      if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) ≤ ∑ p ∈ Ico 14 241,
      ((((range (g - 2 * p + 1)).biUnion fun l =>
        if l + 2 * p ≤ g then badB S T g p l else ∅).card : ℕ) : ℚ) := by
    exact_mod_cast card_biUnion_le
  refine (a4.trans (sum_le_sum key)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right lossB_lt.le hU

theorem card_C (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480) :
    ((((range 13).biUnion fun h => (Ico (lo h) (lo (h + 1))).biUnion fun p =>
      badC S T g p (dd h)).card : ℕ) : ℚ) ≤ 19 / 100 * (E.f S * E.f T * lam ^ g) := by
  classical
  have h1 := f_ge hS.good
  have h2 := f_ge hT.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  have key : ∀ h ∈ range 13, ((((Ico (lo h) (lo (h + 1))).biUnion fun p =>
      badC S T g p (dd h)).card : ℕ) : ℚ) ≤
      ((lo (h + 1) - lo h : ℕ) : ℚ) * 3 / lam ^ dd h * (E.f T * lam ^ g) := by
    intro h hh
    obtain ⟨-, -, -, hd⟩ := lo_values.2 h (mem_range.1 hh)
    have a1 : (((Ico (lo h) (lo (h + 1))).biUnion fun p => badC S T g p (dd h)).card : ℕ) ≤
        (lo (h + 1) - lo h) * ext T (g - dd h) := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (ext T (g - dd h)) fun p _ =>
        card_badC S T (by omega)).trans ?_)
      simp
    have a2 := E.upper T (g - dd h) hT.good (by omega) (by omega)
    have a1' : ((((Ico (lo h) (lo (h + 1))).biUnion fun p => badC S T g p (dd h)).card : ℕ) : ℚ) ≤
        ((lo (h + 1) - lo h : ℕ) : ℚ) * ext T (g - dd h) := by exact_mod_cast a1
    refine a1'.trans ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans (le_of_eq ?_))
    rw [lam_sub (by omega)]; ring
  have a4 : ((((range 13).biUnion fun h => (Ico (lo h) (lo (h + 1))).biUnion fun p =>
      badC S T g p (dd h)).card : ℕ) : ℚ) ≤ ∑ h ∈ range 13,
      ((((Ico (lo h) (lo (h + 1))).biUnion fun p => badC S T g p (dd h)).card : ℕ) : ℚ) := by
    exact_mod_cast card_biUnion_le
  refine (a4.trans (sum_le_sum key)).trans ?_
  rw [← sum_mul]
  have a5 : 0 ≤ E.f T * lam ^ g := by positivity
  refine (mul_le_mul_of_nonneg_right lossC_lt.le a5).trans ?_
  have := mul_le_mul_of_nonneg_right h1 a5
  linarith

theorem card_bad (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480) :
    ((bad S T g).card : ℚ) ≤ 56 / 100 * (E.f S * E.f T * lam ^ g) := by
  classical
  have h1 := f_ge hS.good
  have h2 := f_ge hT.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  have hU : 0 ≤ E.f S * E.f T * lam ^ g := by positivity
  have a1 := card_A hS hT hg hg'
  have a2 := card_B hS hT hg hg'
  have a3 : (((if S = [] then ∅ else (range 13).biUnion fun h =>
      (Ico (lo h) (lo (h + 1))).biUnion fun p => badC S T g p (dd h)) : Finset Word).card : ℚ) ≤
      19 / 100 * (E.f S * E.f T * lam ^ g) := by
    split
    · simp only [card_empty, Nat.cast_zero]; positivity
    · exact card_C hS hT hg hg'
  rw [bad]
  refine (Nat.cast_le.2 ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
  push_cast
  linarith

theorem CubeAt.reverse {y : Word} {s p : ℕ} (h : CubeAt y s p) :
    CubeAt y.reverse (y.length - (s + 3 * p)) p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp; omega, fun k hk hk' => ?_⟩
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
    h3 (y.length - 1 - (k + p)) (by omega) (by omega)]
  congr 1; omega

open Classical in
/-- Cubes of period below `M` that contain the gap. -/
noncomputable def badDs (S T : Word) (g M : ℕ) : Finset Word :=
  (range M).biUnion fun p => (range (3 * p)).biUnion fun r =>
    if g + 2 ≤ 3 * p then badD S T g p (S.length - 1 - r) else ∅

theorem mem_badDs {x : Word} {M s p : ℕ} (hx : x ∈ fills S T g)
    (hp : p < M) (hc : CubeAt (fill S T x) s p) (h' : s < S.length) (h : S.length + g < s + 3 * p) :
    x ∈ badDs S T g M := by
  classical
  refine mem_biUnion.2 ⟨p, mem_range.2 hp, mem_biUnion.2 ⟨S.length - 1 - s, mem_range.2 (by omega), ?_⟩⟩
  rw [ite_eq_left (by omega), show S.length - 1 - (S.length - 1 - s) = s by omega]
  exact mem_filter.2 ⟨hx, hc, h', h⟩

theorem card_badDs (S T : Word) (hg : 240 ≤ g) (M : ℕ) :
    (badDs S T g M).card ≤ M * (3 * M * ext S (g - 160)) := by
  classical
  refine (card_biUnion_le_card_mul _ _ (3 * M * ext S (g - 160)) fun p hp => ?_).trans (by simp)
  rw [mem_range] at hp
  refine (card_biUnion_le_card_mul _ _ (ext S (g - 160)) fun r _ => ?_).trans ?_
  · split
    · exact card_badD S T hg (by omega)
    · simp
  · rw [card_range]; exact Nat.mul_le_mul_right _ (by omega)

theorem arith_D {c e F G H L M : ℚ} (hM : 0 ≤ M) (h1 : c ≤ M * (3 * M * e))
    (h2 : e ≤ 20 * F * (G / L)) (h3 : 60 * M ^ 2 / L < 1 / 1000) (hF : 0 ≤ F * G)
    (hH : 15 / 100 ≤ H) : c ≤ 1 / 100 * (F * H * G) := by
  have a1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * M ^ 2 by positivity)
  have a2 := mul_le_mul_of_nonneg_right h3.le hF
  have a3 := mul_le_mul_of_nonneg_right hH hF
  have a4 : 3 * M ^ 2 * (20 * F * (G / L)) = 60 * M ^ 2 / L * (F * G) := by ring
  linarith

theorem card_D (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480) :
    ((badDs S T g 100000).card : ℚ) ≤ 1 / 100 * (E.f S * E.f T * lam ^ g) := by
  have h1 := f_ge hS.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  have a2 := E.upper_short S (g - 160) hS.good (by omega)
  rw [lam_sub (by omega)] at a2
  have a1 := (Nat.cast_le (α := ℚ)).2 (card_badDs S T hg 100000)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at a1
  exact arith_D (by norm_num) a1 a2 (by have := lossD_lt; norm_num at this ⊢; exact this)
    (by positivity) (f_ge hT.good)

/-- **A cube-free filling exists.** -/
theorem exists_fill (hS : Side E S) (hT : Side E T) (hg : 240 ≤ g) (hg' : g ≤ 480)
    (huge : ∀ x : Word, x.length = g → ∀ s p, 100000 ≤ p → ¬ CubeAt (fill S T x) s p) :
    ∃ x : Word, x.length = g ∧ CubeFree (fill S T x) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ : ∃ M, M = 100000 := ⟨_, rfl⟩
  set D := if S = [] ∨ T = [] then ∅ else badDs S T g M with hD
  have cover : fills S T g ⊆ (bad S T g ∪ (bad T S g).image List.reverse) ∪ D := by
    intro x hx
    obtain ⟨hxl, hxL⟩ := mem_fills.1 hx
    have hlen : (fill S T x).length = S.length + g + T.length := by
      simp [fill, hxl, add_assoc]
    have := hcon x hxl
    rw [cubeFree_iff] at this
    push Not at this
    obtain ⟨s, p, hc⟩ := this
    have hp : p < 100000 := by by_contra h; exact huge x hxl s p (by omega) hc
    obtain ⟨c1, c2, c3⟩ := id hc
    rw [hlen] at c2
    rcases le_or_gt (s + 3 * p) (S.length + g) with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_bad hS hg hg' hx hc hp h))
    rcases le_or_gt S.length s with h' | h'
    · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨x.reverse, ?_, by simp⟩))
      have hc' := hc.reverse
      rw [fill_reverse, hlen] at hc'
      refine mem_bad hT hg hg' (mem_fills.2 ⟨by simpa using hxl, ?_⟩) hc' hp (by omega)
      rw [← fill_reverse]; exact hxL.reverse
    · refine mem_union_right _ ?_
      have hS0 : S ≠ [] := by rintro rfl; simp at h'
      have hT0 : T ≠ [] := by rintro rfl; simp at c2; omega
      rw [hD, ite_eq_right (by tauto)]
      exact mem_badDs hx (hM ▸ hp) hc h' h
  have h1 := f_ge hS.good
  have h2 := f_ge hT.good
  have h3 : 0 < lam ^ g := pow_pos lam_pos _
  have hU : 0 < E.f S * E.f T * lam ^ g := by positivity
  have hDc : (D.card : ℚ) ≤ 1 / 100 * (E.f S * E.f T * lam ^ g) := by
    rw [hD]
    split
    · simp only [card_empty, Nat.cast_zero]; positivity
    · rw [hM]; exact card_D hS hT hg hg'
  have b1 := card_bad hS hT hg hg'
  have b2 := card_bad hT hS hg hg'
  have b3 := E.lower S T g hS.good hT.good hg hg'
  have b4 : ((fills S T g).card : ℚ) ≤ (bad S T g).card + (bad T S g).card + D.card := by
    exact_mod_cast (card_le_card cover).trans <| (card_union_le _ _).trans <|
      Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _
  have b5 : 277 / 100 * (E.f S * E.f T * lam ^ g) ≤ ((fills S T g).card : ℚ) := by
    refine le_trans (le_of_eq (by ring)) b3
  rw [mul_comm (E.f T)] at b2
  linarith

end
end Delicate.Binary
