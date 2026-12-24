import SawBound.Triple
open Finset
namespace SawBound
abbrev Pt := ℤ × ℤ
abbrev Word := List Step
def dest (p : Pt) (a : Word) := endPt a + p
def run (p : Pt) (a : Word) := a.scanl stepAt p

@[simp] theorem dest_zero (w : Word) : dest 0 w = endPt w := add_zero _
@[simp] theorem run_zero (w : Word) : run 0 w = path w := rfl
@[simp] theorem dest_nil (p : Pt) : dest p [] = p := zero_add _
@[simp] theorem dest_cons (p : Pt) (s : Step) (w : Word) :
    dest p (s::w) = dest (stepAt p s) w := by
  have h (v : Word) (t : Pt) : dest t v = v.foldl stepAt t := (foldl_stepAt_start t v).symm
  rw [h,h,List.foldl_cons]
theorem dest_add (p t : Pt) (w : Word) : dest (p+t) w = dest p w + t := by
  simp [dest,add_assoc]
theorem dest_cat (p : Pt) (a b : Word) : dest p (a ++ b) = dest (dest p a) b := by
  rw [dest,endPt_append]
  unfold dest
  abel
theorem run_add (p t : Pt) (w : Word) : run (p+t) w = (run p w).map (· + t) :=
  scanl_stepAt_shift _ _ _
theorem run_cat (p : Pt) (a b : Word) (s : Step) :
    run p (a ++ s::b) = run p a ++ run (stepAt (dest p a) s) b := by
  unfold run
  rw [List.scanl_append,List.scanl_cons,List.tail_cons,foldl_stepAt_start]
  rfl
theorem dest_mem (p : Pt) (w : Word) : dest p w ∈ run p w := by
  rw [show dest p w = w.foldl stepAt p from (foldl_stepAt_start _ _).symm,run,
    ← List.getLast_scanl (List.scanl_ne_nil)]
  exact List.getLast_mem _
theorem start_mem (p : Pt) (w : Word) : p ∈ run p w := by cases w <;> simp [run]

def passes (k : ℤ) (p : Pt) (s : Step) : Bool :=
  decide ((p.1 = k ∧ (stepAt p s).1 = k+1) ∨ (p.1 = k+1 ∧ (stepAt p s).1 = k))

def trace (k : ℤ) (p : Pt) : Word → List ℤ
  | [] => []
  | s::w => if passes k p s then p.2 :: trace k (stepAt p s) w else trace k (stepAt p s) w

theorem trace_cat (k : ℤ) (p : Pt) (a b : Word) :
    trace k p (a ++ b) = trace k p a ++ trace k (dest p a) b := by
  induction a generalizing p with
  | nil => simp [trace]
  | cons s a ih => simp only [List.cons_append,trace,dest_cons,ih]; split <;> simp

theorem trace_add (k : ℤ) (p t : Pt) (w : Word) :
    trace (k+t.1) (p+t) w = (trace k p w).map (t.2 + ·) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have h : passes (k+t.1) (p+t) s = passes k p s := by
      simp [passes,stepAt_add,show k+t.1+1=k+1+t.1 by omega]
    rw [trace,trace,h,stepAt_add,ih]
    split <;> simp [add_comm]

theorem trace_index (k : ℤ) (w : Word) (j n : ℕ) (hj : j+n=w.length) :
    trace k (endPt (w.take j)) (w.drop j) =
    (((List.range' j n).filter (fun i => decide (CrossesAt w k i))).map
      fun i => (endPt (w.take i)).2) := by
  induction n generalizing j with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    have h : j < w.length := by omega
    have e : endPt (w.take (j+1)) = stepAt (endPt (w.take j)) w[j] := by
      rw [take_succ_eq _ _ h,endPt_append]
      simp [endPt,stepAt]; rfl
    have ep : passes k (endPt (w.take j)) w[j] = decide (CrossesAt w k j) := by
      simp only [passes,CrossesAt,xAt,endX_eq_endPt,e]
    rw [List.drop_eq_getElem_cons h,trace,ep,← e,ih (j+1) (by omega),List.range'_succ]
    simp only [List.filter_cons]
    split <;> simp

theorem rows_eq (w : Word) (k : ℕ) : rows w k = trace k 0 w := by
  let xs := (List.range w.length).filter (fun i => decide (CrossesAt w k i))
  have h : xs.toFinset = crossSet w k := by ext; simp [xs,mem_crossSet]
  have e : xs.toFinset.sort (· ≤ ·) = xs := by
    apply (List.toFinset_sort _ (List.nodup_range.filter _)).mpr
    exact List.Pairwise.filter _ (List.pairwise_lt_range.imp (fun h => le_of_lt h))
  rw [rows,← h,e]
  have a := trace_index k w 0 w.length (by omega)
  simpa [xs,List.range_eq_range',show (0 : Pt) = (0,0) from rfl] using a.symm
end SawBound
