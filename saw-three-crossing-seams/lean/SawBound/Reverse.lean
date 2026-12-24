import SawBound.Splice
namespace SawBound

theorem starts_E {w : Word} (h : IsBridge w) : ∃ u, w = Step.E :: u := by
  cases w with
  | nil => exact (h.1 rfl).elim
  | cons s u =>
    have ht : stepAt 0 s ∈ (path (s::u)).tail := by
      rw [path_def,List.scanl_cons,List.tail_cons]
      exact start_mem (stepAt 0 s) u
    have := (h.2.2 _ ht).1
    cases s <;> simp [stepAt,Step.delta] at this ⊢

def turn (w : Word) := Step.E :: w.tail.reverse
theorem turn_sq {w : Word} (h : IsBridge w) : turn (turn w) = w := by
  obtain ⟨u,rfl⟩ := starts_E h
  simp [turn]

theorem dest_rev (p : Pt) (w : Word) : dest p w.reverse = dest p w := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons,dest_cat,ih,dest_cons,dest_cons,dest_nil]
    unfold dest
    rw [add_comm (endPt w),stepAt_add,add_comm]

theorem rev_corner (p : Pt) (w : Word) (s : Step) :
    stepAt (dest p w) s = dest (stepAt p s) w := by
  unfold dest
  rw [add_comm (endPt w),stepAt_add,add_comm]

theorem run_rev (q p : Pt) (w : Word) :
    run (q - dest p w) w.reverse = (run p w).reverse.map (q - ·) := by
  induction w generalizing p with
  | nil => simp [run]
  | cons s w ih =>
    rw [List.reverse_cons,dest_cons,run_cat,ih,dest_rev]
    have h : stepAt (dest (q - dest (stepAt p s) w) w) s = q-p := by
      rw [rev_corner]
      ext <;> simp [stepAt,dest] <;> abel
    rw [h]
    simp [run]

theorem trace_rev (q p : Pt) (w : Word) (k : ℤ) :
    trace (q.1-k-1) (q-dest p w) w.reverse = (trace k p w).reverse.map (q.2 - ·) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have h : dest (q-dest (stepAt p s) w) w = q-stepAt p s := by unfold dest;abel
    rw [List.reverse_cons,dest_cons,trace_cat,ih,dest_rev,h,trace,trace,trace]
    have hp : passes (q.1-k-1) (q-stepAt p s) s = passes k p s := by
      simp only [passes,stepAt,Prod.fst_sub]
      congr 1
      apply propext
      omega
    rw [hp]
    split
    next he =>
      have h₂ : (stepAt p s).2 = p.2 := by
        cases s <;> simp [passes,stepAt,Step.delta] at he ⊢ <;> omega
      simp [h₂]
    · simp

def centre (w : Word) := endPt w + ((1,0) : Pt)

theorem turn_end {w : Word} (h : IsBridge w) : endPt (turn w) = endPt w := by
  obtain ⟨u,rfl⟩ := starts_E h
  rw [← dest_zero, ← dest_zero (Step.E::u),turn,List.tail_cons,dest_cons,dest_cons,dest_rev]

theorem turn_path {w : Word} (h : IsBridge w) :
    (path (turn w)).tail = (path w).tail.reverse.map (centre w - ·) := by
  obtain ⟨u,rfl⟩ := starts_E h
  have e : centre (Step.E :: u) - dest (1,0) u = (1,0) := by
    unfold centre
    rw [← dest_zero,dest_cons,show stepAt 0 Step.E = (1,0) from rfl]
    abel
  have h' := run_rev (centre (Step.E::u)) (1,0) u
  rw [e] at h'
  rw [turn,List.tail_cons,path_def,path_def,List.scanl_cons,List.scanl_cons,List.tail_cons,List.tail_cons]
  exact h'

theorem turn_bridge {w : Word} (h : IsBridge w) : IsBridge (turn w) := by
  have e : endX (turn w) = endX w := by rw [endX_eq_endPt,turn_end h,← endX_eq_endPt]
  rw [bridge_good _ e (endX_pos h),turn_path h]
  have g := (bridge_good _ rfl (endX_pos h)).mp h
  refine ⟨List.Nodup.map (fun x y e => sub_right_inj.mp e) (List.nodup_reverse.mpr g.1),?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  have := g.2 _ (List.mem_reverse.mp hv)
  simp only [centre,Prod.fst_sub,Prod.fst_add,← endX_eq_endPt]
  omega

theorem turn_rows {w : Word} (h : IsBridge w) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (he : endX w = (j : ℤ)+k) :
    rows (turn w) j = (rows w k).reverse.map ((endPt w).2 - ·) := by
  obtain ⟨u,rfl⟩ := starts_E h
  have e : centre (Step.E :: u) - dest (1,0) u = (1,0) := by
    unfold centre
    rw [← dest_zero,dest_cons,show stepAt 0 Step.E = (1,0) from rfl]
    abel
  have ht := trace_rev (centre (Step.E::u)) (1,0) u k
  rw [e,show (centre (Step.E::u)).1 - k - 1 = (j : ℤ) by
    simp only [centre,Prod.fst_add,← endX_eq_endPt];omega] at ht
  have nil (n : ℕ) (hn : 1 ≤ n) (v : Word) :
      rows (Step.E::v) n = trace n (1,0) v := by
    rw [rows_eq,trace,ite_eq_right_iff.mpr (fun e => by simp [passes,stepAt,Step.delta] at e;omega)]
    rfl
  rw [turn,List.tail_cons,nil j hj,nil k hk,ht]
  simp [centre]
end SawBound
