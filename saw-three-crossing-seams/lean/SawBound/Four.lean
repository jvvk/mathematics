import SawBound.Runs
namespace SawBound
def dy (p : Port) := jump p.1 p.2.1
def dz (p : Port) := jump p.1 p.2.2
def alt (a b c d : Word) : Word := a ++ Step.E :: (b ++ Step.W :: (c ++ Step.E :: d))
def low (k y : ℤ) (p : Port) (a c : Word) :=
  (path a).tail ++ run (k,y+dy p) c
def high (p : Port) (b d : Word) :=
  run (1,0) b ++ run (1,dy p+dz p) d
def good (t : ℤ) (xs : List Pt) := xs.Nodup ∧ ∀ z ∈ xs, 0 < z.1 ∧ z.1 ≤ t
def LeftOK (k : ℤ) (p : Port) (a c : Word) := ∃ y,
  dest 0 a = (k,y) ∧ dest (k,y+dy p) c = (k,y+dy p+dz p) ∧ good k (low k y p a c)
def RightOK (t : ℤ) (p : Port) (b d : Word) :=
  dest (1,0) b = (1,dy p) ∧ (dest (1,dy p+dz p) d).1 = t ∧ good t (high p b d)
structure Frame (k y : ℤ) (p : Port) (a b c : Word) : Prop where
  fst : dest 0 a = (k,y)
  snd : dest (k+1,y) b = (k+1,y+dy p)
  thd : dest (k,y+dy p) c = (k,y+dy p+dz p)

theorem east (k y : ℤ) : stepAt (k,y) Step.E = (k+1,y) := by simp [stepAt,Step.delta]
theorem west (k y : ℤ) : stepAt (k+1,y) Step.W = (k,y) := by simp [stepAt,Step.delta]
theorem add_start (k y : ℤ) : (1,0) + ((k,y) : Pt) = (k+1,y) := by
  simp [add_comm]
theorem add_end (k y : ℤ) (p : Port) :
    (1,dy p+dz p) + ((k,y) : Pt) = (k+1,y+dy p+dz p) := by
  ext <;> simp <;> abel
variable {k t y : ℤ} {p : Port} {a b c d : Word}
theorem snd_frame :
    dest (k+1,y) b = (k+1,y+dy p) ↔ dest (1,0) b = (1,dy p) := by
  rw [← add_start,dest_add,← show ((1,dy p) : Pt)+(k,y) = (k+1,y+dy p) by
    simp [add_comm]]
  constructor
  · exact fun h => add_right_cancel h
  · exact fun h => congrArg (· + (k,y)) h

theorem Frame.end_eq (f : Frame k y p a b c) (d : Word) :
    endX (alt a b c d) = (dest (1,dy p+dz p) d).1 + k := by
  rw [endX_eq_endPt,← dest_zero,alt,dest_cat,f.fst,dest_cons,east,dest_cat,f.snd,
    dest_cons,west,dest_cat,f.thd,dest_cons,east,← add_end,dest_add]
  rfl

theorem Frame.path_perm (f : Frame k y p a b c) (d : Word) :
    (path (alt a b c d)).tail.Perm (low k y p a c ++ (high p b d).map (· + (k,y))) := by
  rw [← run_zero,alt,run_cat,f.fst,east,run_cat,f.snd,west,run_cat,f.thd,east,
    ← add_start,← add_end,run_add,run_add,run_zero,low,high,List.map_append]
  rw [List.tail_append_of_ne_nil (path_ne_nil _),List.append_assoc]
  apply List.Perm.append_left
  exact List.perm_append_comm_assoc _ _ _

theorem Frame.trace_eq (f : Frame k y p a b c) (d : Word) (j : ℤ) :
    trace j 0 (alt a b c d) =
    trace j 0 a ++ (if j=k then [y] else []) ++ trace j (k+1,y) b ++
    (if j=k then [y+dy p] else []) ++ trace j (k,y+dy p) c ++
    (if j=k then [y+dy p+dz p] else []) ++ trace j (k+1,y+dy p+dz p) d := by
  have ec (z : ℤ) (w : Word) : trace j (k,z) (Step.E::w) =
      (if j=k then [z] else []) ++ trace j (k+1,z) w := by
    rw [trace,east]
    have hh : passes j (k,z) Step.E ↔ j=k := by simp [passes,east];omega
    simp only [hh];split <;> simp
  have wc (z : ℤ) (w : Word) : trace j (k+1,z) (Step.W::w) =
      (if j=k then [z] else []) ++ trace j (k,z) w := by
    rw [trace,west]
    have hh : passes j (k+1,z) Step.W ↔ j=k := by simp [passes,west];omega
    simp only [hh];split <;> simp
  rw [alt,trace_cat,f.fst,ec,trace_cat,f.snd,wc,trace_cat,f.thd,ec]
  simp only [List.append_assoc]

theorem bridge_good (w : Word) (h : endX w = t) (ht : 0 < t) :
    IsBridge w ↔ good t (path w).tail := by
  constructor
  · intro b
    exact ⟨List.Nodup.sublist (List.tail_sublist _) b.2.1,h ▸ b.2.2⟩
  · rintro ⟨hn,he⟩
    refine ⟨?_,isSAW_of_tail hn ?_,fun z hz => h.symm ▸ he z hz⟩
    · rintro rfl
      have : endX [] = 0 := rfl
      omega
    · intro hh
      exact lt_irrefl _ (he _ hh).1

theorem good_perm {xs ys : List Pt} (e : xs.Perm ys) : good t xs ↔ good t ys := by
  simp only [good,e.nodup_iff,e.mem_iff]

theorem good_join {xs ys : List Pt} (hk : 0 ≤ k) :
    good k xs → good t ys → good (k+t) (xs ++ ys.map (· + (k,y))) ∨ t < 0 := by
  rintro ⟨hx,bx⟩ ⟨hy,by'⟩
  by_cases ht : t < 0
  · exact Or.inr ht
  left
  refine ⟨List.nodup_append.mpr ⟨hx,hy.map (add_left_injective _),?_⟩,?_⟩
  · intro z hz w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have := bx z hz
    have := by' v hv
    intro e
    have ee := congrArg Prod.fst e
    simp only [Prod.fst_add] at ee
    omega
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · have := bx z h;omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have := by' v hv
      simp only [Prod.fst_add]
      omega
end SawBound
