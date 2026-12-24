import SawBound.Join
namespace SawBound

variable {u v : List Step}
def occupancy (u : List Step) (j : ℕ) :=
  ((path u).tail.filter fun p => p.1 == (j : ℤ)).length

theorem left_occ (hv : IsBridge v) {j : ℕ} (h : (j : ℤ) ≤ endX u) :
    occupancy (u ++ v) j = occupancy u j := by
  have e : (((path v).tail.map (· + endPt u)).filter fun p => p.1 == (j : ℤ)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    have := (hv.2.2 a ha).1
    rw [endX_eq_endPt] at h
    simp
    omega
  simp only [occupancy,path_tail_append,List.filter_append,e,List.append_nil]

theorem right_occ (hu : IsBridge u) {j k : ℕ} (h : (j : ℤ) = endX u + k) (hk : 0 < k) :
    occupancy (u ++ v) j = occupancy v k := by
  have e : ((path u).tail.filter fun p => p.1 == (j : ℤ)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have := (hu.2.2 p hp).2
    simp
    omega
  have eq : (fun p : ℤ × ℤ => (p + endPt u).1 == (j : ℤ)) =
      fun p => p.1 == (k : ℤ) := by
    funext p
    rw [endX_eq_endPt] at h
    simp [h,add_comm]
  unfold occupancy
  rw [path_tail_append,List.filter_append,e,List.nil_append,List.filter_map,List.length_map]
  simp only [Function.comp_def,eq]

theorem valid_split {l r : Side} {d i : ℕ} (hi : 1 ≤ i) (hd : i < d)
    (hu : IsBridge u) (hv : IsBridge v) (hx : endX u = ((pad l + i : ℕ) : ℤ))
    (hy : endX v = ((pad none + (d-i) + pad r : ℕ) : ℤ)) :
    Valid l r d (u ++ v) ↔ Valid l none i u ∧ Valid none r (d-i) v := by
  have a : endX (u ++ v) = ((pad l + d + pad r : ℕ) : ℤ) := by
    rw [endX_append]
    simp only [show pad none = 0 from rfl] at hy
    omega
  have b : ∀ p, l = some p → (cap (u ++ v) 1 1 p p.2.2 ↔ cap u 1 1 p p.2.2) := by
    intro p he
    have k : ((1 : ℕ) : ℤ) < endX u := by simp [he,pad] at hx; omega
    change (ordered _ _ _ ∧ occupancy _ _ = _) ↔ (ordered _ _ _ ∧ occupancy _ _ = _)
    rw [left_order hv k, left_occ hv k.le]
  have c : ∀ p : Port, cap (u ++ v) (pad l+d) (pad l+d+1) p p.2.1 ↔
      cap v (pad none+(d-i)) (pad none+(d-i)+1) p p.2.1 := by
    intro p
    change (ordered _ _ _ ∧ occupancy _ _ = _) ↔ (ordered _ _ _ ∧ occupancy _ _ = _)
    simp only [show pad none = 0 from rfl,zero_add]
    rw [right_order hu (k' := d-i) (by omega),
      right_occ hu (k := d-i+1) (by omega) (by omega)]
  have hx' : endX u = ((pad l + i + pad none : ℕ) : ℤ) := hx
  simp only [Valid, isBridge_append hu hv,hu,hv,a,hx',hy, true_and,reduceCtorEq,
    false_implies,implies_true,and_true,c]
  constructor
  · exact fun h => ⟨fun p e => (b p e).mp (h.1 p e),h.2⟩
  · exact fun h => ⟨fun p e => (b p e).mpr (h.1 p e),h.2⟩

theorem cap_cost (l r : Side) (d : ℕ) (b : Block l r d) :
    l.elim 0 (fun p => p.2.2.val + 3) ≤ b.val.length ∧
    r.elim 0 (fun p => p.2.1.val + 3) ≤ b.val.length := by
  have cnt (j : ℕ) : occupancy b.val j ≤ b.val.length := by
    have h := List.length_filter_le (fun p : ℤ × ℤ => p.1 == (j : ℤ)) (path b.val).tail
    simpa [occupancy,path_length] using h
  constructor
  · cases l with
    | none => exact Nat.zero_le _
    | some p => exact (b.property.2.2.1 p rfl).2.symm.le.trans (cnt 1)
  · cases r with
    | none => exact Nat.zero_le _
    | some p => exact (b.property.2.2.2 p rfl).2.symm.le.trans (cnt (pad l+d+1))
end SawBound
