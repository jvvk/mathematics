import SawBound.Trace
namespace SawBound
variable {k : ℤ} {p : Pt} {s : Step} {w a b u v : Word} {y : ℤ} {ys : List ℤ}

theorem missed (h : ¬ passes k p s) : p.1 ≤ k ↔ (stepAt p s).1 ≤ k := by
  have := delta_fst_bounds s
  by_contra e
  apply h
  rw [passes,decide_eq_true_eq]
  simp only [stepAt] at e ⊢
  omega

theorem contained (h : trace k p w = []) : ∀ z ∈ run p w, p.1 ≤ k ↔ z.1 ≤ k := by
  induction w generalizing p with
  | nil => simp [run]
  | cons s w ih =>
    rw [trace] at h
    split at h
    · contradiction
    next hn =>
      intro z hz
      rw [run,List.scanl_cons,List.mem_cons] at hz
      rcases hz with rfl|hz
      · rfl
      exact (missed hn).trans (ih h z hz)

theorem no_pass (h : ∀ z ∈ run p w, p.1 ≤ k ↔ z.1 ≤ k) : trace k p w = [] := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have t (z) (hz : z ∈ run (stepAt p s) w) := h z (by rw [run,List.scanl_cons];exact List.mem_cons_of_mem _ hz)
    have e := t _ (start_mem _ _)
    have hn : ¬ passes k p s := by simp [passes];omega
    rw [trace,ite_eq_right hn]
    exact ih fun z hz => e.symm.trans (t z hz)

theorem trace_left (h : ∀ z ∈ run p w, z.1 ≤ k) : trace k p w = [] :=
  no_pass fun z hz => iff_of_true (h _ (start_mem _ _)) (h z hz)
theorem trace_right (h : ∀ z ∈ run p w, k < z.1) : trace k p w = [] :=
  no_pass fun z hz => iff_of_false (not_le.mpr (h _ (start_mem _ _))) (not_le.mpr (h z hz))

theorem first_cross (h : trace k p w = y::ys) :
    ∃ a s b, w = a ++ s::b ∧ trace k p a = [] ∧ passes k (dest p a) s ∧
      (dest p a).2 = y ∧ trace k (stepAt (dest p a) s) b = ys := by
  induction w generalizing p with
  | nil => contradiction
  | cons s w ih =>
    rw [trace] at h
    split at h
    next he =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨[],s,w,rfl,rfl,by simpa,by simp,by simp⟩
    next he =>
      obtain ⟨a,t,b,rfl,ha,ht,hy,hb⟩ := ih h
      refine ⟨s::a,t,b,rfl,?_,?_,?_,?_⟩ <;> simp [trace,he,ha,ht,hy,hb]

theorem first_east (h : trace k p w = y::ys) (hp : p.1 ≤ k) :
    ∃ a b, w = a ++ Step.E::b ∧ trace k p a = [] ∧ dest p a = (k,y) ∧
      trace k (k+1,y) b = ys := by
  obtain ⟨a,s,b,rfl,ha,he,hy,hb⟩ := first_cross h
  have hz := (contained ha _ (dest_mem _ _)).mp hp
  have e : s = Step.E ∧ (dest p a).1 = k := by
    cases s <;> simp [passes,stepAt,Step.delta] at he ⊢ <;> omega
  have hh : dest p a = (k,y) := Prod.ext e.2 hy
  rw [hh,e.1] at hb
  rw [e.1]
  exact ⟨a,b,rfl,ha,hh,by simpa [stepAt,Step.delta] using hb⟩

theorem first_west (h : trace k p w = y::ys) (hp : k < p.1) :
    ∃ a b, w = a ++ Step.W::b ∧ trace k p a = [] ∧ dest p a = (k+1,y) ∧
      trace k (k,y) b = ys := by
  obtain ⟨a,s,b,rfl,ha,he,hy,hb⟩ := first_cross h
  have hz := (contained ha _ (dest_mem _ _)).not.mp (not_le.mpr hp)
  have e : s = Step.W ∧ (dest p a).1 = k+1 := by
    cases s <;> simp [passes,stepAt,Step.delta] at he ⊢ <;> omega
  have hh : dest p a = (k+1,y) := Prod.ext e.2 hy
  rw [hh,e.1] at hb
  rw [e.1]
  exact ⟨a,b,rfl,ha,hh,by simpa [stepAt,Step.delta] using hb⟩

theorem first_unique (ha : trace k p a = []) (hu : trace k p u = [])
    (h : passes k (dest p a) s) (h' : passes k (dest p u) s)
    (e : a ++ s::b = u ++ s::v) : a = u ∧ b = v := by
  induction a generalizing u p with
  | nil =>
    cases u with
    | nil => simpa using e
    | cons t u =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      have et := e.1
      subst t
      simp [dest_nil] at h
      simp [trace,h] at hu
  | cons t a ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      have et := e.1
      subst t
      simp [dest_nil] at h'
      simp [trace,h'] at ha
    | cons t' u =>
      simp only [List.cons_append,List.cons.injEq] at e
      have et := e.1
      subst t'
      rw [trace] at ha hu
      rw [dest_cons] at h h'
      split at ha
      · contradiction
      next hn =>
        rw [ite_eq_right hn] at hu
        obtain ⟨rfl,rfl⟩ := ih ha hu h h' e.2
        exact ⟨rfl,rfl⟩
end SawBound
