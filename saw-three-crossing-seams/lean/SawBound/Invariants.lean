import SawBound.Dissect
namespace SawBound
variable {k t j : ℕ} {p : Port} {a b c d : Word}

def lowList (k : ℕ) (p : Port) (a c : Word) := low k (endPt a).2 p a c
def occ (xs : List Pt) (j : ℕ) := (xs.filter fun z => z.1 == (j : ℤ)).length

theorem low_good (h : LeftOK k p a c) : good k (lowList k p a c) := by
  obtain ⟨y,ha,_,hg⟩ := h
  rw [dest_zero] at ha
  simpa only [lowList, ha] using hg

theorem occ_join (h : LeftOK k p a c) (g : RightOK t p b d) (j : ℕ) :
    occupancy (alt a b c d) j =
      occ (lowList k p a c) j + occ ((high p b d).map (· + ((k : ℤ),(endPt a).2))) j := by
  obtain ⟨y,ea,ec,hl⟩ := h
  have f : Frame k y p a b c := ⟨ea,snd_frame.mpr g.1,ec⟩
  have ey : (endPt a).2 = y := by rw [dest_zero] at ea;rw [ea]
  unfold occupancy occ lowList
  rw [ey, (List.Perm.filter _ (f.path_perm d)).length_eq,List.filter_append,List.length_append]

theorem occ_left (h : LeftOK k p a c) (g : RightOK t p b d) (hj : j ≤ k) :
    occupancy (alt a b c d) j = occ (lowList k p a c) j := by
  rw [occ_join h g]
  have e : occ ((high p b d).map (· + ((k : ℤ),(endPt a).2))) j = 0 := by
    rw [occ,List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have := (g.2.2.2 v hv).1
    simp
    omega
  rw [e,add_zero]

theorem occ_right (h : LeftOK k p a c) (g : RightOK t p b d) (hj : 1 ≤ j) :
    occupancy (alt a b c d) (k+j) = occ (high p b d) j := by
  rw [occ_join h g]
  have e : occ (lowList k p a c) (k+j) = 0 := by
    rw [occ,List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro z hz
    have := ((low_good h).2 z hz).2
    simp
    omega
  rw [e,zero_add,occ,occ,List.filter_map,List.length_map]
  congr 2
  funext z
  simp; omega

theorem occ_unit {xs : List Pt} (h : good 1 xs) : occ xs 1 = xs.length := by
  unfold occ
  rw [List.filter_eq_self.mpr]
  intro z hz
  have := h.2 z hz
  simp
  omega

theorem length_low (h : LeftOK 1 p a c) (g : RightOK t p b d) :
    occupancy (alt a b c d) 1 = a.length + (c.length+1) := by
  rw [occ_left (k := 1) h g le_rfl,occ_unit (low_good h)]
  simp [lowList,low,run,path_length]

theorem length_high (h : LeftOK k p a c) (g : RightOK 1 p b d) :
    occupancy (alt a b c d) (k+1) = b.length+1 + (d.length+1) := by
  rw [occ_right (t := 1) h g le_rfl,occ_unit g.2.2]
  simp [high,run]

theorem rows_left (h : LeftOK k p a c) (g : RightOK t p b d) (hj : j < k) :
    rows (alt a b c d) j = trace j 0 a ++ trace j ((k : ℤ),(endPt a).2+dy p) c := by
  obtain ⟨y,ea,ec,hl⟩ := h
  have f : Frame k y p a b c := ⟨ea,snd_frame.mpr g.1,ec⟩
  obtain ⟨hb,hd⟩ := high_side g k y
  have ey : (endPt a).2 = y := by rw [dest_zero] at ea;rw [ea]
  have e : (j : ℤ) ≠ k := by omega
  rw [rows_eq, f.trace_eq, trace_right (k := j) (fun z hz => lt_trans
    (show (j : ℤ) < k by omega) (hb z hz)), trace_right (k := j) (fun z hz => lt_trans
    (show (j : ℤ) < k by omega) (hd z hz))]
  simp [ey,e]

theorem rows_right (h : LeftOK k p a c) (g : RightOK t p b d) (hj : 1 ≤ j) :
    rows (alt a b c d) (k+j) = (trace j (1,0) b ++ trace j (1,dy p+dz p) d).map
      ((endPt a).2 + ·) := by
  obtain ⟨y,ea,ec,hl⟩ := h
  have f : Frame k y p a b c := ⟨ea,snd_frame.mpr g.1,ec⟩
  obtain ⟨ha,hc⟩ := low_side hl
  have ey : (endPt a).2 = y := by rw [dest_zero] at ea;rw [ea]
  have e : (j : ℤ) + k ≠ k := by omega
  rw [rows_eq, Nat.cast_add, add_comm (k : ℤ), f.trace_eq,
    trace_left (k := (j : ℤ)+k) (fun z hz => le_trans (ha z hz) (by omega)),
    trace_left (k := (j : ℤ)+k) (fun z hz => le_trans (hc z hz) (by omega)),
    ← add_start,← add_end,trace_add (t := ((k : ℤ),y)),trace_add (t := ((k : ℤ),y))]
  simp [ey,e]
end SawBound
