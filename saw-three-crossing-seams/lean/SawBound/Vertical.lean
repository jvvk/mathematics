import SawBound.Invariants
namespace SawBound

def rise (q : Bool) (n : ℕ) : ℤ := if q then -(n : ℤ) else n
def vert (q : Bool) := if q then Step.S else Step.N
def lineSteps (q : Bool) (n : ℕ) := List.replicate n (vert q)
def straight (q : Bool) (i : Fin 48) := lineSteps q (i.val+1)

theorem line_end (q : Bool) (n : ℕ) (x y : ℤ) :
    dest (x,y) (lineSteps q n) = (x,y+rise q n) := by
  induction n generalizing y with
  | zero => simp [lineSteps,rise]
  | succ n ih =>
    rw [show lineSteps q (n+1) = vert q :: lineSteps q n from List.replicate_succ, dest_cons]
    cases q <;> simp [stepAt,Step.delta,vert,ih,rise] <;> ring

theorem line_good (q : Bool) (n : ℕ) (y : ℤ) :
    good 1 (run (1,y) (lineSteps q n)) ∧
    ∀ z ∈ run (1,y) (lineSteps q n), if q then z.2 ≤ y else y ≤ z.2 := by
  induction n generalizing y with
  | zero => simp [good,lineSteps,run]
  | succ n ih =>
    let y' := y + (if q then -1 else 1)
    have e : run (1,y) (lineSteps q (n+1)) = (1,y)::run (1,y') (lineSteps q n) := by
      rw [show lineSteps q (n+1) = vert q :: lineSteps q n from List.replicate_succ]
      cases q <;> simp [run,y',stepAt,Step.delta,vert]
    rw [e]
    obtain ⟨⟨hn,hx⟩,hy⟩ := ih y'
    have hh : (1,y) ∉ run (1,y') (lineSteps q n) := by
      intro hm
      have := hy _ hm
      cases q <;> simp [y'] at this
    refine ⟨⟨List.nodup_cons.mpr ⟨hh,hn⟩,?_⟩,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp
      exact hx _ hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp
      have h := hy _ hz
      cases q <;> simp [y'] at h ⊢ <;> omega

theorem vertical_bound (w : Word) (p : Pt) :
    p.2 - w.length ≤ (dest p w).2 ∧ (dest p w).2 ≤ p.2 + w.length := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih =>
    have := ih (stepAt p s)
    rw [dest_cons,List.length_cons]
    cases s <;> simp [stepAt,Step.delta] at this ⊢ <;> omega

theorem line_unique (w : Word) (p : Pt) (q : Bool) (n : ℕ)
    (he : (dest p w).2 = p.2 + rise q n) :
    n ≤ w.length ∧ (w.length ≤ n → w = lineSteps q n) := by
  have hb := vertical_bound w p
  have hn : n ≤ w.length := by cases q <;> simp [rise] at he <;> omega
  refine ⟨hn,?_⟩
  intro h
  have en : n = w.length := by omega
  subst n
  clear hn h hb
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [dest_cons,List.length_cons] at he
    have hb := vertical_bound w (stepAt p s)
    have es : s = vert q := by
      cases q <;> cases s <;> simp [vert,rise,stepAt,Step.delta] at he hb ⊢ <;> omega
    rw [List.length_cons,show lineSteps q (w.length+1) = vert q :: lineSteps q w.length from
      List.replicate_succ]
    apply congrArg₂ List.cons es
    apply ih (stepAt p s)
    subst s
    cases q <;> simp [vert,rise,stepAt,Step.delta] at he ⊢ <;> omega

def leftWire (p : Port) := straight p.1 p.2.2
def rightWire (p : Port) := straight p.1 p.2.1

theorem left_wire (p : Port) : LeftOK 1 p [Step.E] (leftWire p) := by
  refine ⟨0,by rfl,?_,?_⟩
  · exact line_end p.1 (p.2.2.val+1) 1 (0+dy p)
  · change good 1 ([(1,0)] ++ run (1,0+dy p) (leftWire p))
    obtain ⟨⟨hn,hx⟩,hy⟩ := line_good p.1 (p.2.2.val+1) (0+dy p)
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · intro h
      have hh := hy _ h
      rcases p with ⟨_|_,a,b⟩ <;> simp [dy,jump] at hh <;> omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp
      exact hx _ hz

theorem right_wire (p : Port) : RightOK 1 p (rightWire p) [] := by
  refine ⟨?_,rfl,?_⟩
  · have h := line_end p.1 (p.2.1.val+1) 1 0
    rw [zero_add] at h
    exact h
  · obtain ⟨⟨hn,hx⟩,_⟩ := line_good p.1 (p.2.1.val+1) 0
    have hn' : (1,dy p+dz p) ∉ run (1,0) (rightWire p) := by
      intro h
      have hy : ∀ z ∈ run (1,0) (rightWire p), -(p.2.1.val+1 : ℤ) ≤ z.2 ∧
          z.2 ≤ (p.2.1.val+1 : ℤ) := by
        intro z hz
        rw [run,scanl_stepAt_start,← path_def] at hz
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
        rw [getElem_path] at ei
        subst v
        have hb := vertical_bound ((rightWire p).take i) 0
        simp [rightWire,straight,lineSteps] at hb ⊢
        omega
      have hh := hy _ h
      rcases p with ⟨_|_,a,b⟩ <;> simp [dy,dz,jump] at hh <;> omega
    change good 1 (run (1,0) (rightWire p) ++ [(1,dy p+dz p)])
    rw [good_perm (List.perm_append_comm)]
    refine ⟨List.nodup_cons.mpr ⟨hn',hn⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · simp
    exact hx _ hz
end SawBound
