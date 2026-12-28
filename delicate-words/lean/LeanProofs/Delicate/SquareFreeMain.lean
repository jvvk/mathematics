/-
# Every long square-free word has another one close to it

From the finite estimates `Est` alone: a square-free word over three letters of length at least 1600
can be changed to another square-free word inside an interval of at most 1082 letters.
-/
import LeanProofs.Delicate.SquareFreeFill
import LeanProofs.Delicate.SquareFreeMarks

namespace Delicate.Ternary

open Finset

section
variable (E : Est)

open Classical in
/-- Far cost plus the mark. -/
noncomputable def extra (x : Word) (i : ℕ) : ℚ := farCost x i + if Marked x i then 1 else 0

theorem farCost_nonneg (x : Word) (i : ℕ) : 0 ≤ farCost x i :=
  sum_nonneg fun t _ => mul_nonneg (drop'_nonneg t) (by positivity)

theorem cost_nonneg (x : Word) (i : ℕ) : 0 ≤ cost x i :=
  sum_nonneg fun t _ => mul_nonneg (drop'_nonneg t) (by positivity)

theorem extra_nonneg (x : Word) (i : ℕ) : 0 ≤ extra x i := by
  have := farCost_nonneg x i
  unfold extra; split_ifs <;> linarith

/-- Total of `extra` over all windows. -/
theorem total_extra {x : Word} (hx : SquareFree x) (hn : 1600 ≤ x.length) :
    300 * ∑ i ∈ range x.length, extra x i < 3 * ((x.length : ℚ) - 1281) := by
  classical
  have h1 := total_far hx
  have h2 : ∑ i ∈ range x.length, extra x i = ∑ i ∈ range x.length, farCost x i +
      ((range x.length).filter (Marked x)).card := by
    simp only [extra, sum_add_distrib, sum_boole]
  have hn' : (1600 : ℚ) ≤ x.length := by exact_mod_cast hn
  rw [h2]
  by_cases hs : x.length ≤ 100000
  · rw [filter_eq_empty_iff.2 fun i _ => not_marked_of_short hs i]
    simp only [card_empty, Nat.cast_zero, add_zero]
    linarith
  · have h3 : (((range x.length).filter (Marked x)).card : ℚ) * 100000 ≤ 512 * x.length := by
      exact_mod_cast card_marked hx
    have h4 : (100000 : ℚ) < x.length := by exact_mod_cast (not_le.1 hs)
    linarith

theorem sum_windows {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) {m n : ℕ} (hmn : m + 399 ≤ n) :
    ∑ s ∈ range m, ∑ i ∈ range 300, f (100 + s + i) ≤ 300 * ∑ j ∈ range n, f j := by
  rw [sum_comm]
  calc _ ≤ ∑ _i ∈ range 300, ∑ j ∈ range n, f j := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        rw [← sum_image (f := f) (s := range m) (g := fun s => 100 + s + i)
          (by intro a _ b _ h; simp only at h; omega)]
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => hf _
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
        rw [mem_range] at hs ⊢
        omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **A pair of cheap windows.** -/
theorem exists_windows {x : Word} (hx : SquareFree x) (hn : 1600 ≤ x.length) :
    ∃ s, s < x.length - 1281 ∧ ∑ i ∈ range 300, extra x (100 + s + i) < 6 ∧
      ∑ i ∈ range 300, extra x.reverse (100 + (x.length - 1281 - 1 - s) + i) < 6 := by
  by_contra hcon
  push Not at hcon
  set m := x.length - 1281 with hm
  have h1 := sum_windows (extra_nonneg x) (m := m) (n := x.length) (by omega)
  have h2 := sum_windows (extra_nonneg x.reverse) (m := m) (n := x.length) (by omega)
  have h3 := total_extra hx hn
  have h4 := total_extra hx.reverse (by simpa using hn)
  rw [List.length_reverse] at h4
  rw [← sum_range_reflect] at h2
  have hmq : (m : ℚ) = (x.length : ℚ) - 1281 := by
    rw [hm, Nat.cast_sub (by omega)]; norm_num
  have h5 : ∑ s ∈ range m, (6 : ℚ) ≤ ∑ s ∈ range m, (∑ i ∈ range 300, extra x (100 + s + i) +
      ∑ i ∈ range 300, extra x.reverse (100 + (m - 1 - s) + i)) := by
    refine sum_le_sum fun s hs => ?_
    have a1 : 0 ≤ ∑ i ∈ range 300, extra x (100 + s + i) := sum_nonneg fun _ _ => extra_nonneg _ _
    have a2 : 0 ≤ ∑ i ∈ range 300, extra x.reverse (100 + (m - 1 - s) + i) :=
      sum_nonneg fun _ _ => extra_nonneg _ _
    rcases lt_or_ge (∑ i ∈ range 300, extra x (100 + s + i)) 6 with h | h
    · have := hcon s (mem_range.1 hs) h
      linarith
    · linarith
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hmq] at h5
  linarith

variable {E}

/-- **A good cut in a cheap window.** -/
theorem exists_cut {x : Word} (hx : SquareFree x) {w : ℕ} (hw : 100 ≤ w) (hwn : w + 400 ≤ x.length)
    (hF : ∑ i ∈ range 300, extra x (w + i) < 6) :
    ∃ i < 300, ¬ Marked x (w + i) ∧ 42 / 100 + cost x (w + i) ≤
      E.q (x.take (w + i)) (x.getD (w + i) 0) ∧
      42 / 100 < E.q (x.take (w + i)) (x.getD (w + i) 0) := by
  classical
  have h1 := E.walk x w (hx.legal 46) hw hwn
  have h2 := window_cost hx w
  have h3 : ∑ i ∈ range 300, (cost x (w + i) + if Marked x (w + i) then 1 else 0) <
      ∑ i ∈ range 300, max (E.q (x.take (w + i)) (x.getD (w + i) 0) - 42 / 100) 0 := by
    have : ∑ i ∈ range 300, extra x (w + i) = ∑ i ∈ range 300, farCost x (w + i) +
        ∑ i ∈ range 300, (if Marked x (w + i) then (1 : ℚ) else 0) := by
      simp only [extra, sum_add_distrib]
    rw [sum_add_distrib]
    linarith
  obtain ⟨i, hi, h4⟩ := exists_lt_of_sum_lt h3
  have h5 := cost_nonneg x (w + i)
  have h6 : (0 : ℚ) ≤ if Marked x (w + i) then 1 else 0 := by split_ifs <;> norm_num
  have h7 : cost x (w + i) + (if Marked x (w + i) then (1 : ℚ) else 0) <
      E.q (x.take (w + i)) (x.getD (w + i) 0) - 42 / 100 := by
    rcases lt_max_iff.1 h4 with h | h
    · exact h
    · linarith
  have h8 : 42 / 100 < E.q (x.take (w + i)) (x.getD (w + i) 0) := by linarith
  refine ⟨i, mem_range.1 hi, fun hm => ?_, by linarith, h8⟩
  rw [ite_eq_left hm] at h7
  -- scores are at most one
  obtain ⟨-, hp, hs⟩ := E.score _ _ h8
  have := hs 0 (by norm_num)
  have h9 : E.q (x.take (w + i)) (x.getD (w + i) 0) ≤ 1 := by
    have h10 := this.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => E.h_nonneg _)
    have h11 := h10.trans (E.mass_le 0 _ hp)
    rw [pow_zero, mul_one, one_mul] at h11
    exact le_of_mul_le_mul_right (by linarith) hp
  linarith

/-- **Theorem, from the estimates.** -/
theorem exists_near (E : Est) {x : Word} (hx : SquareFree x) (hn : 1600 ≤ x.length) :
    ∃ y : Word, SquareFree y ∧ y.length = x.length ∧ y ≠ x ∧
      ∃ i, ∀ z, z < i ∨ i + 1082 ≤ z → y[z]? = x[z]? := by
  obtain ⟨s, hs, hF, hF'⟩ := exists_windows hx hn
  obtain ⟨e, he, hm, hq, hq'⟩ := exists_cut (E := E) hx (w := 100 + s) (by omega) (by omega) hF
  obtain ⟨e', he', hm', hr, hr'⟩ := exists_cut (E := E) hx.reverse
    (w := 100 + (x.length - 1281 - 1 - s)) (by omega) (by rw [List.length_reverse]; omega) hF'
  set i := 100 + s + e with hi
  set i' := 100 + (x.length - 1281 - 1 - s) + e' with hi'
  set A := 490 - e with hA
  set B := 490 - e' with hB
  obtain ⟨a, S, ha, hS⟩ := side_of_cut (E := E) (A := A) (by omega) (by omega) (by omega) hq
    (Or.inr hq')
  obtain ⟨c, T, hc, hT⟩ := side_of_cut (E := E) (A := B) (by rw [List.length_reverse]; omega)
    (by omega) (by omega) hr (Or.inr hr')
  set P := x.take i with hP
  set Q := x.reverse.take i' with hQ
  have hPl : P.length = i := by simp [hP]; omega
  have hQl : Q.length = i' := by simp [hQ]; omega
  set j := x.length - 1 - i' with hj
  have hlen : ∀ v : Word, v.length = A + 100 + B → (fillW P Q a c v).length = x.length := by
    intro v hv
    simp only [fillW, List.length_append, List.length_reverse, List.length_singleton, hPl, hQl, hv]
    omega
  -- letters of a filled word
  have left : ∀ v : Word, ∀ z < i, (fillW P Q a c v)[z]? = x[z]? := by
    intro v z hz
    rw [fillW, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega), hP,
      List.getElem?_take_of_lt hz]
  have lefti : ∀ v : Word, (fillW P Q a c v)[i]? = some a := by
    intro v
    rw [fillW, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), hPl]
    simp
  have rev : ∀ v : Word, v.length = A + 100 + B → ∀ z < x.length,
      (fillW P Q a c v)[z]? = (fillW Q P c a v.reverse)[x.length - 1 - z]? := by
    intro v hv z hz
    rw [← fillW_reverse, getElem?_rev (by rw [hlen v hv]; omega), hlen v hv]
    congr 1; omega
  have right : ∀ v : Word, v.length = A + 100 + B → ∀ z, j < z → (fillW P Q a c v)[z]? = x[z]? := by
    intro v hv z hz
    by_cases hzn : z < x.length
    · rw [rev v hv z hzn, fillW, List.append_assoc, List.append_assoc,
        List.getElem?_append_left (by omega), hQ, List.getElem?_take_of_lt (by omega),
        getElem?_rev (by omega)]
      congr 1; omega
    · rw [List.getElem?_eq_none (by rw [hlen v hv]; omega), List.getElem?_eq_none (by omega)]
  have rightj : ∀ v : Word, v.length = A + 100 + B → (fillW P Q a c v)[j]? = some c := by
    intro v hv
    rw [rev v hv j (by omega), fillW, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by omega), hQl, show x.length - 1 - j - i' = 0 by omega]
    simp
  have hcj : x[j]? ≠ some c := by
    rw [getElem?_rev (by omega)] at hc
    exact hc
  have hmj : ¬ Marked x j := by
    intro h
    have := h.reverse
    rw [show x.length - 1 - j = i' by omega] at this
    exact hm' this
  have hPs : SquareFree P := fun u hu h => hx u hu (h.trans (List.take_prefix _ _).isInfix)
  have hQs : SquareFree Q := fun u hu h => hx.reverse u hu (h.trans (List.take_prefix _ _).isInfix)
  obtain ⟨v, hv, hsf⟩ := exists_fill hS hT hPs hQs (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by
      intro v u hv hu hin
      obtain ⟨X, Y, hXY⟩ := hin
      have hl := congrArg List.length hXY
      rw [hlen v hv] at hl
      simp only [List.length_append] at hl
      have hsq : ∀ y, X.length ≤ y → y < X.length + u.length →
          (fillW P Q a c v)[y]? = (fillW P Q a c v)[y + u.length]? := fun y h1 h2 =>
        sq_getElem? hXY.symm h1 h2
      have hu0 : u ≠ [] := by rintro rfl; simp at hu
      -- the square meets the gap, since `x` is square-free
      have h1 : i < X.length + 2 * u.length := by
        by_contra hcon
        refine hx.sf X.length u.length (by omega) (by omega) fun y hy => ?_
        have := hsq (X.length + y) (by omega) (by omega)
        rw [left v _ (by omega), left v _ (by omega)] at this
        exact this
      have h2 : X.length ≤ j := by
        by_contra hcon
        refine hx.sf X.length u.length (by omega) (by omega) fun y hy => ?_
        have := hsq (X.length + y) (by omega) (by omega)
        rw [right v hv _ (by omega), right v hv _ (by omega)] at this
        exact this
      rcases no_huge (x := x) (i := i) (j := j) (hlen v hv) (by omega) (by omega)
        (fun y hy => hy.elim (left v y) (right v hv y)) (by rw [lefti]; exact ha.symm)
        (by rw [rightj v hv]; exact hcj.symm) (by omega) hu (by rw [hlen v hv]; omega) hsq h1 h2
        with h | h
      · exact hm h
      · exact hmj h)
  refine ⟨_, hsf, hlen v hv, ?_, i, ?_⟩
  · intro h
    exact ha (by rw [← lefti v, h])
  · rintro z (hz | hz)
    · exact left v z hz
    · exact right v hv z (by omega)

end
end Delicate.Ternary
