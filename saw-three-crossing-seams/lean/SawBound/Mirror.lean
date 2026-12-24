import SawBound.Transfer
noncomputable section
namespace SawBound
def reflectStep : Step → Step
  | .N => .S
  | .S => .N
  | s => s
def reflectPt (v : Pt) : Pt := (v.1,-v.2)
def reflectPort (p : Port) : Port := (!p.1,p.2)

theorem reflect_sq (w : Word) : (w.map reflectStep).map reflectStep = w := by
  have h : reflectStep ∘ reflectStep = id := by funext s;cases s <;> rfl
  simp [h]

theorem reflect_move (v : Pt) (s : Step) :
    stepAt (reflectPt v) (reflectStep s) = reflectPt (stepAt v s) := by
  cases s <;> simp [stepAt,reflectPt,reflectStep,Step.delta] <;> omega

theorem reflect_path (w : Word) :
    path (w.map reflectStep) = (path w).map reflectPt := by
  have h (v : Pt) : run (reflectPt v) (w.map reflectStep) = (run v w).map reflectPt := by
    induction w generalizing v with
    | nil => rfl
    | cons s w ih =>
      simp only [run,List.map_cons,List.scanl_cons,reflect_move] at ih ⊢
      rw [ih]
  simpa [show reflectPt 0 = 0 by simp [reflectPt,Prod.ext_iff]] using h 0

theorem reflect_x (w : Word) : endX (w.map reflectStep) = endX w := by
  simp only [endX,reflect_path,List.getLast_map,reflectPt]

theorem reflect_rows (w : Word) (i : ℕ) :
    rows (w.map reflectStep) i = (rows w i).map Neg.neg := by
  have h (v : Pt) : trace i (reflectPt v) (w.map reflectStep) = (trace i v w).map Neg.neg := by
    induction w generalizing v with
    | nil => rfl
    | cons s w ih =>
      have hp : passes i (reflectPt v) (reflectStep s) = passes i v s := by
        simp only [passes,reflect_move];rfl
      rw [List.map_cons,trace,trace,hp,reflect_move,ih]
      split <;> rfl
  rw [rows_eq,rows_eq,← h,show reflectPt 0 = 0 by simp [reflectPt,Prod.ext_iff]]

theorem reflect_cap {w : Word} {k j : ℕ} {p : Port} {g : Fin 48} (h : cap w k j p g) :
    cap (w.map reflectStep) k j (reflectPort p) g := by
  obtain ⟨⟨y,hy⟩,he⟩ := h
  constructor
  · change rows w k = [y,y+dy p,y+dy p+dz p] at hy
    refine ⟨-y,?_⟩
    change rows _ _ = _
    rw [reflect_rows,hy]
    rcases p with ⟨_|_,a,b⟩ <;> simp [reflectPort,jump,dy,dz] <;> omega
  · rw [reflect_path,← List.map_tail,List.filter_map,List.length_map]
    exact he

theorem reflect_valid {l r : Side} {d : ℕ} {w : Word} (h : Valid l r d w) :
    Valid (l.map reflectPort) (r.map reflectPort) d (w.map reflectStep) := by
  have ep (s : Side) : pad (s.map reflectPort) = pad s := by cases s <;> rfl
  unfold Valid
  rw [ep,ep,reflect_x]
  refine ⟨⟨by simp [h.1.1],?_,?_⟩,h.2.1,?_,?_⟩
  · rw [IsSAW,reflect_path]
    exact List.Nodup.map (by intro a b e;simpa [reflectPt,Prod.ext_iff] using e) h.1.2.1
  · rw [reflect_path,← List.map_tail,reflect_x]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact h.1.2.2 v hv
  · intro p hp
    obtain ⟨q,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact reflect_cap (h.2.2.1 q rfl)
  · intro p hp
    obtain ⟨q,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact reflect_cap (h.2.2.2 q rfl)

theorem raw_mirror (x : E) (l r : Side) (d : ℕ) :
    raw x l r d = raw x (l.map reflectPort) (r.map reflectPort) d := by
  let f : Block l r d → Block (l.map reflectPort) (r.map reflectPort) d :=
    fun w => ⟨_,reflect_valid w.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have eh : a.val.map reflectStep = b.val.map reflectStep := congrArg Subtype.val e
      exact Subtype.ext (by rw [← reflect_sq a.val,eh,reflect_sq])
    · intro b
      have h : Valid l r d (b.val.map reflectStep) := by
        have he := reflect_valid b.property
        simpa [Option.map_map,show reflectPort ∘ reflectPort = id by funext p;simp [reflectPort]] using he
      exact ⟨⟨_,h⟩,Subtype.ext (reflect_sq _)⟩
  rw [raw_sum,raw_sum,← (Equiv.ofBijective _ hf).tsum_eq]
  apply tsum_congr
  intro b
  change x ^ cost b = x ^ cost (f b)
  cases l <;> cases r <;> simp [f,cost,reflectPort]

theorem A_mirror (x : E) (d : ℕ) (p q : Port) :
    A x d p q = A x d (reflectPort p) (reflectPort q) :=
  raw_mirror x (some p) (some q) d

theorem C_mirror (x : E) (d : ℕ) (p : Port) :
    C x d p = C x d (reflectPort p) :=
  raw_mirror x none (some p) d
end SawBound
