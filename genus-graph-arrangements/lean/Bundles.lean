import Tile
import Mathlib.Data.List.Nodup
namespace Ribbon
abbrev Wire := ℕ × Pin
def tag (n : ℕ) (a : Pin) : Wire := (n,a)
def groupOf (n : ℕ) := ports.map (tag n)
def labels : ℕ → List Wire
  | 0 => []
  | n+1 => labels n ++ groupOf n
def front : ℕ → List Wire
  | 0 => []
  | n+1 => groupOf n ++ front n
def diagram : ℕ → Word Wire
  | 0 => []
  | n+1 => diagram n ++ relabel (tag n) tile ++ grid (front n) (groupOf n)
def handles (k : Wire → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => handles k n + intact (k ∘ tag n)

theorem tagged (n : ℕ) (k : Wire → Bool) :
    Outcome ((groupOf n).filter k) (pick k (relabel (tag n) tile))
      ((groupOf n).filter k) (intact (k ∘ tag n)) := by
  simpa only [groupOf,pick,relabel,List.filter_map,Function.comp_def] using
    (tile_outcome (k ∘ tag n)).rename (tag n)

theorem evaluate (n : ℕ) (k : Wire → Bool) :
    Outcome ((labels n).filter k) (pick k (diagram n))
      ((front n).filter k) (handles k n) := by
  induction n with
  | zero => exact ⟨.refl _,0,Trace.start [],rfl⟩
  | succ n ih =>
    simp only [labels,front,diagram,handles,List.filter_append,pick_append,pick_grid]
    exact combine ih (tagged n k)

theorem tile_pairs (k : Pin → Bool) :
    2*(pick k tile).length + (ports.filter k).length = (ports.filter k).length^2 := by
  cases a : k 0 <;> cases b : k 1 <;> cases c : k 2 <;> cases d : k 3 <;>
    simp [ports,pick,tile,a,b,c,d]

theorem pairs (n : ℕ) (k : Wire → Bool) :
    2*(pick k (diagram n)).length + ((labels n).filter k).length =
      ((labels n).filter k).length^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have j : 2*(pick k (relabel (tag n) tile)).length + ((groupOf n).filter k).length =
        ((groupOf n).filter k).length^2 := by
      simpa only [pick,relabel,groupOf,List.filter_map,List.length_map,Function.comp_def]
        using tile_pairs (k ∘ tag n)
    simp only [diagram,labels,List.filter_append,pick_append,pick_grid,List.length_append,
      grid_length,(evaluate n k).1.length_eq]
    nlinarith only [ih,j]

theorem label_mem (n : ℕ) (x : Wire) : x ∈ labels n ↔ x.1 < n := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    have mem : x ∈ groupOf n ↔ x.1 = n := by
      constructor
      · intro h
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        rfl
      · intro h
        refine List.mem_map.mpr ⟨x.2,?_,by simp [tag,← h]⟩
        have : ∀ a : Pin, a ∈ ports := by decide
        exact this _
    rw [labels,List.mem_append, ih,mem]
    omega

theorem distinct (n : ℕ) : (labels n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [labels,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · simp [groupOf,ports,tag]
    · intro a ha b hb e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      rw [e] at ha
      exact (Nat.lt_irrefl n) ((label_mem _ _).mp ha)

theorem size (n : ℕ) : (labels n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [labels,List.length_append,ih]; simp [groupOf,ports,Nat.mul_succ]

theorem full (n : ℕ) : handles (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [handles,ih]; rfl

theorem support (n : ℕ) (k : Wire → Bool) :
    4*handles k n ≤ ((labels n).filter k).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have part : 4*intact (k ∘ tag n) ≤ ((groupOf n).filter k).length := by
      unfold intact
      split
      · next h =>
        simp only [Bool.and_eq_true, Function.comp_apply] at h
        simp [groupOf,ports,h.1.1.1,h.1.1.2,h.1.2,h.2]
      · simp
    rw [handles,labels,List.filter_append,List.length_append,mul_add]
    exact Nat.add_le_add ih part

/-- Every two-label induced word consists of precisely one crossing. -/
theorem once (n : ℕ) (x y : Wire) (hx : x ∈ labels n) (hy : y ∈ labels n) (ne : x ≠ y) :
    (pick (fun z => decide (z = x ∨ z = y)) (diagram n)).length = 1 := by
  let k (z : Wire) := decide (z = x ∨ z = y)
  have eq : ((labels n).filter k).length = 2 := by
    have a : ((labels n).filter k).Perm [x,y] := by
      apply List.perm_ext_iff_of_nodup ((distinct n).filter k) (by simp [ne]) |>.mpr
      intro z
      simp [k]
      grind
    exact a.length_eq
  have h := pairs n k
  rw [eq] at h
  change (pick k (diagram n)).length = 1
  omega

/-- Euler genus of the ribbon diagram with free endpoints. The nonempty
restrictions are connected since each two surviving arcs meet. -/
def Realizes (l : List Wire) (p : Word Wire) (g : ℕ) :=
  ∃ f, Trace l p f ∧ (if l = [] then 0 else 2) + p.length =
    l.length + f.length + 2*g

theorem genus (n : ℕ) (k : Wire → Bool) :
    Realizes ((labels n).filter k) (pick k (diagram n)) (handles k n) := by
  obtain ⟨perm,_,tr,e⟩ := evaluate n k
  refine ⟨_,tr,?_⟩
  have le := perm.length_eq
  simp only [← List.length_eq_zero_iff,le] at e ⊢
  exact e

theorem sharp (g : ℕ) :
    ∃ l : List Wire, ∃ p : Word Wire, l.Nodup ∧ l.length = 4*g+4 ∧
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → (pick (fun z => decide (z = x ∨ z = y)) p).length = 1) ∧
    Realizes l p (g+1) ∧
    ∀ k : Wire → Bool, (l.filter k).length ≤ 4*g+3 →
      ∃ d ≤ g, Realizes (l.filter k) (pick k p) d := by
  refine ⟨labels (g+1), diagram (g+1), distinct _, by rw [size]; omega,
    fun x hx y hy => once _ x y hx hy, ?_, ?_⟩
  · simpa [full,pick] using genus (g+1) (fun _ => true)
  · intro k small
    exact ⟨_,by have := support (g+1) k; omega,genus (g+1) k⟩
end Ribbon
#print axioms Ribbon.sharp
