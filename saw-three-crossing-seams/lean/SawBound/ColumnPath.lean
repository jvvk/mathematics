import SawBound.Reflection
namespace SawBound
variable {w : Word} {y : ℤ}

theorem column_word (h : good 1 (run (1,y) w)) :
    ∃ q : Bool, w = lineSteps q w.length := by
  induction w generalizing y with
  | nil => exact ⟨false,rfl⟩
  | cons s w ih =>
    have e : run (1,y) (s::w) = (1,y) :: run (stepAt (1,y) s) w := by simp [run]
    rw [e] at h
    obtain ⟨⟨hne,hn⟩,hx⟩ := And.intro (List.nodup_cons.mp h.1) h.2
    have h' : good 1 (run (stepAt (1,y) s) w) :=
      ⟨hn, fun z hz => hx z (List.mem_cons_of_mem _ hz)⟩
    have he := h'.2 _ (start_mem _ _)
    have hs : ∃ q, s = vert q := by
      cases s with
      | E | W => simp [stepAt,Step.delta] at he
      | N => exact ⟨false,rfl⟩
      | S => exact ⟨true,rfl⟩
    obtain ⟨q,rfl⟩ := hs
    have ee : stepAt (1,y) (vert q) = (1,y+rise q 1) := by
      cases q <;> simp [vert,stepAt,Step.delta,rise]
    rw [ee] at h' hne
    obtain ⟨r,hr⟩ := ih h'
    refine ⟨q,?_⟩
    cases w with
    | nil => rfl
    | cons t u =>
      have ht : t = vert r := by simpa [lineSteps,List.replicate_succ] using (List.cons.inj
        (show t::u = vert r :: lineSteps r u.length by simpa [lineSteps,List.replicate_succ] using hr)).1
      have heq : q = r := by
        subst t
        by_contra hqr
        apply hne
        have he : stepAt (1,y+rise q 1) (vert r) = (1,y) := by
          cases q <;> cases r <;> simp [vert,rise,stepAt,Step.delta] at hqr ⊢
        rw [run,List.scanl_cons,he]
        exact List.mem_cons_of_mem _ (start_mem _ _)
      subst r
      rw [List.length_cons,show lineSteps q ((t::u).length+1) = vert q :: lineSteps q (t::u).length from
        List.replicate_succ]
      exact congrArg _ hr

def segment (n : ℤ) := lineSteps (decide (n < 0)) n.natAbs
def upright (n : ℤ) := Step.E :: segment n
@[simp] theorem segment_length (n : ℤ) : (segment n).length = n.natAbs := by
  simp [segment,lineSteps]
theorem rise_abs (n : ℤ) : rise (decide (n < 0)) n.natAbs = n := by
  unfold rise
  split <;> simp only [decide_eq_true_eq] at * <;> omega
theorem segment_end (n y : ℤ) : dest (1,y) (segment n) = (1,y+n) := by
  rw [segment,line_end]
  rw [rise_abs]

theorem column_unique (h : good 1 (run (1,y) w)) (n : ℤ)
    (e : dest (1,y) w = (1,y+n)) : w = segment n := by
  obtain ⟨q,hq⟩ := column_word h
  have hh : rise q w.length = n := by
    have he := line_end q w.length 1 y
    rw [← hq,e] at he
    simp at he
    exact he.symm
  have hn : n.natAbs = w.length := by cases q <;> simp [rise] at hh <;> omega
  exact (line_unique w (1,y) (decide (n<0)) n.natAbs
    (by rw [e,rise_abs])).2 hn.ge

theorem upright_end (n : ℤ) : dest 0 (upright n) = (1,n) := by
  rw [upright,dest_cons,show stepAt 0 Step.E = (1,0) from rfl,segment_end,zero_add]

theorem east_path (w : Word) : (path (Step.E :: w)).tail = run (1,0) w := by
  rw [path_def,List.scanl_cons,List.tail_cons]
  rfl

theorem upright_plain (n : ℤ) : Plain 1 (upright n) := by
  have e : endX (upright n) = ((1 : ℕ) : ℤ) := by
    rw [endX_eq_endPt,← dest_zero,upright_end];rfl
  refine ⟨(bridge_good _ e (by decide)).mpr ?_,e⟩
  rw [upright,east_path]
  exact (line_good _ _ _).1

theorem plain_upright (h : Plain 1 w) : w = upright (endPt w).2 := by
  obtain ⟨u,rfl⟩ := starts_E h.1
  have e := h.2
  have g := (bridge_good _ e (by decide)).mp h.1
  rw [east_path] at g
  rw [endX_eq_endPt] at e
  apply congrArg (List.cons Step.E)
  apply column_unique (y := 0) g
  rw [zero_add,← dest_zero (Step.E::u),dest_cons,show stepAt 0 Step.E = (1,0) from rfl]
  rw [← dest_zero (Step.E::u),dest_cons,show stepAt 0 Step.E = (1,0) from rfl] at e
  exact Prod.ext e rfl

theorem segment_mem (n t : ℤ) :
    (1,t) ∈ run (1,0) (segment n) ↔ min 0 n ≤ t ∧ t ≤ max 0 n := by
  have aux (q : Bool) (r : ℕ) (y : ℤ) :
      (1,t) ∈ run (1,y) (lineSteps q r) ↔
        min y (y+rise q r) ≤ t ∧ t ≤ max y (y+rise q r) := by
    induction r generalizing y with
    | zero => simp [rise,run,lineSteps];omega
    | succ r ih =>
      have e : run (1,y) (lineSteps q (r+1)) = (1,y)::run (1,y+rise q 1) (lineSteps q r) := by
        rw [show lineSteps q (r+1) = vert q :: lineSteps q r from List.replicate_succ]
        cases q <;> simp [run,vert,rise,stepAt,Step.delta]
      rw [e,List.mem_cons,ih]
      cases q <;> simp [rise] <;> omega
  rw [segment,aux]
  rw [rise_abs,zero_add]
end SawBound
