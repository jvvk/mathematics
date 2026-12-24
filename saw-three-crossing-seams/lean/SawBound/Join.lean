-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
-- The separator proof below is adapted from Cut.lean.
import SawBound.Partition
open Finset
namespace SawBound
theorem cut_with_width {w : List Step} (hw : IsBridge w) {y : ℤ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ endX w - 1) (hcr : crossings w y = 1) :
    ∃ m, xAt w m = y ∧ IsCut w m := by
  obtain ⟨m, hm0, hmlt, hmy, _, hlow, hhigh⟩ := exists_separator hy1 (by omega) hcr
  refine ⟨m, hmy, hm0, hmlt, ?_, ?_⟩
  · -- the prefix is a bridge: positivity is inherited, the upper bound is the low half
    have hpq : IsBridge (w.take m ++ w.drop m) := by rw [List.take_append_drop]; exact hw
    refine isBridge_of_append_left hpq ?_ ?_
    · intro h
      have hl := congrArg List.length h
      rw [List.length_take] at hl
      simp only [List.length_nil] at hl
      omega
    · intro r hr
      obtain ⟨j, _, hjm, _, hrx⟩ := mem_path_tail_take_x hr
      have : endX (w.take m) = xAt w m := rfl
      rw [this, hmy, hrx]
      exact hlow j hjm
  · -- the suffix is a bridge: the upper bound is free, positivity is the high half
    have hdrop_ne : w.drop m ≠ [] := by
      rw [Ne, List.drop_eq_nil_iff]; omega
    have hpos : ∀ r ∈ (path (w.drop m)).tail, 0 < r.1 := by
      intro r hr
      obtain ⟨j, hjm, hjw, hrx⟩ := mem_path_tail_drop_x hr
      have := hhigh j hjm hjw
      rw [hrx, hmy]
      omega
    refine ⟨hdrop_ne, ?_, fun p hp => ⟨hpos p hp, drop_upper hw m p hp⟩⟩
    refine isSAW_of_tail (nodup_path_tail_drop hw.2.1 m) ?_
    intro hmem
    have := hpos _ hmem
    simp at this

variable {u v : List Step}

theorem at_limits (h : IsBridge u) {j : ℕ} (hj : j ≤ u.length) :
    0 ≤ xAt u j ∧ xAt u j ≤ endX u ∧ (0 < j → 0 < xAt u j) := by
  by_cases h0 : j = 0
  · simp [h0,(endX_pos h).le]
  have ha := h.2.2 (endPt (u.take j)) (mem_path_tail_iff.mpr ⟨j,by omega,hj,rfl⟩)
  rw [← endX_eq_endPt] at ha
  exact ⟨ha.1.le,ha.2,fun _ => ha.1⟩

theorem crossing_left {j : ℕ} (hj : j < u.length) (y : ℤ) :
    j ∈ crossSet (u ++ v) y ↔ j ∈ crossSet u y := by
  simp only [mem_crossSet,CrossesAt,xAt,List.take_append_of_le_length hj.le,
    List.take_append_of_le_length (show j+1 ≤ u.length from hj), List.length_append]
  omega

theorem take_join (u v : List Step) (j : ℕ) :
    (u ++ v).take (u.length+j) = u ++ v.take j := by
  rw [List.take_add,List.take_left,List.drop_left]

theorem crossing_right (u v : List Step) (j : ℕ) (y : ℤ) :
    u.length+j ∈ crossSet (u ++ v) y ↔ j ∈ crossSet v (y-endX u) := by
  simp only [mem_crossSet,CrossesAt,xAt,add_assoc u.length j 1,take_join,endX_append,
    List.length_append]
  omega

theorem cross_bounds (hu : IsBridge u) {y : ℤ} {j : ℕ} (h : j ∈ crossSet u y) :
    0 ≤ y ∧ y < endX u ∧ (y = 0 → j = 0) := by
  obtain ⟨hj,hc⟩ := mem_crossSet.mp h
  have h₁ := at_limits hu hj.le
  have h₂ := at_limits hu (show j+1 ≤ u.length from hj)
  unfold CrossesAt at hc
  omega

theorem left_set (hv : IsBridge v) {y : ℤ} (hy : y < endX u) :
    crossSet (u ++ v) y = crossSet u y := by
  ext j
  by_cases hj : j < u.length
  · exact crossing_left hj _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
  rw [crossing_right]
  constructor
  · intro h; have := cross_bounds hv h; omega
  · intro h; have := (mem_crossSet.mp h).1; omega

def shiftBy (n : ℕ) : ℕ ↪ ℕ := ⟨(n+·),fun _ _ e => Nat.add_left_cancel e⟩

@[simp] theorem shift_apply (n j : ℕ) : shiftBy n j = n+j := rfl

theorem right_set (hu : IsBridge u) {y : ℤ} (hy : endX u ≤ y) :
    crossSet (u ++ v) y = (crossSet v (y-endX u)).map (shiftBy u.length) := by
  ext j
  rw [mem_map]
  constructor
  · intro h
    have hj : u.length ≤ j := by
      by_contra! e
      have := cross_bounds hu ((crossing_left e y).mp h)
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨a,(crossing_right _ _ _ _).mp h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact (crossing_right _ _ _ _).mpr h

theorem join_set (hu : IsBridge u) (hv : IsBridge v) :
    crossSet (u ++ v) (endX u) = {u.length} := by
  have he : crossSet v 0 = {0} := by
    have hn : 1 ≤ crossings v 0 := one_le_crossings le_rfl (endX_pos hv)
    obtain ⟨i,hi⟩ := card_pos.mp hn
    have e := (cross_bounds hv hi).2.2 rfl
    exact eq_singleton_iff_unique_mem.mpr ⟨e ▸ hi, fun _ h => (cross_bounds hv h).2.2 rfl⟩
  rw [right_set hu le_rfl,sub_self,he]
  simp

theorem left_order (hv : IsBridge v) {k : ℕ} (hk : (k : ℤ) < endX u) (p : Port) :
    ordered (u ++ v) k p ↔ ordered u k p := by
  unfold ordered
  rw [left_set hv hk]
  have e : ((crossSet u k).sort (· ≤ ·)).map (fun j => (endPt ((u ++ v).take j)).2) =
      ((crossSet u k).sort (· ≤ ·)).map (fun j => (endPt (u.take j)).2) := by
    apply List.map_congr_left
    intro j hj
    rw [List.take_append_of_le_length (mem_crossSet.mp (show j ∈ crossSet u k from by simpa using hj)).1.le]
  rw [e]

theorem right_order (hu : IsBridge u) {k k' : ℕ} (hk : (k : ℤ) = endX u + k') (p : Port) :
    ordered (u ++ v) k p ↔ ordered v k' p := by
  unfold ordered
  rw [right_set hu (show endX u ≤ k by omega),show (k : ℤ)-endX u = k' by omega,
    ← Finset.map_sort (shiftBy u.length) _ (· ≤ ·) (· ≤ ·) (by simp),List.map_map]
  let ys := ((crossSet v k').sort (· ≤ ·)).map (fun j => (endPt (v.take j)).2)
  have e : ((crossSet v k').sort (· ≤ ·)).map
      ((fun j => (endPt ((u ++ v).take j)).2) ∘ shiftBy u.length) =
      ys.map ((endPt u).2 + ·) := by
    simp [ys,Function.comp_def,take_join,endPt_append]
  rw [e]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨y-(endPt u).2, ?_⟩
    have a := congrArg (List.map (fun b => b-(endPt u).2)) h
    simp [List.map_map,Function.comp_def] at a
    rw [show ((crossSet v k').sort (· ≤ ·)).map (fun j => (endPt (v.take j)).2) = ys from rfl,a]
    congr 2 <;> abel
  · rintro ⟨y,h⟩
    refine ⟨(endPt u).2 + y, ?_⟩
    change ys = _ at h
    simp [h,add_assoc]
end SawBound
