import Mathlib.Data.List.Induction
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Oriented ribbon diagrams of directed arcs. A face is a cyclic word of the
current free ends encountered on a boundary component. Empty words count.
Start at the terminal ends. Each ordered crossing (x,y) adds a vertex with
positive cyclic order x+, y+, x-, y-. Follow the predecessor after reversal.
The incoming mark y goes straight to the new mark x. The new x leads to
the old y, the old x leads to the new y, and the old y leads to the old x.
These are the cut and join operations below. -/
namespace Ribbon
variable {A : Type}
abbrev Word (A : Type) := List (A × A)
abbrev Faces (A : Type) := List (List A)

inductive Trace : List A → Word A → Faces A → Prop
  | start (l : List A) : Trace l [] (l.map (fun i => [i]))
  | parallel {a b p q f g} : Trace a p f → Trace b q g →
      Trace (a++b) (p++q) (f++g)
  | perm {l p f g} : Trace l p f → List.Perm f g → Trace l p g
  | rotate {l p t} (u v : List A) : Trace l p ((u++v)::t) → Trace l p ((v++u)::t)
  | join {l p t} (x y : A) (u v w z : List A) :
      Trace l p ((u++x::v)::(w++y::z)::t) →
      Trace l (p++[(x,y)]) ((u++y::x::z++w++v)::t)
  | cut {l p t} (x y : A) (u m v : List A) :
      Trace l p ((u++x::m++y::v)::t) →
      Trace l (p++[(x,y)]) ((u++y::x::v)::m::t)

def grid (a b : List A) : Word A :=
  a.reverse.flatMap (fun x => b.map (fun y => (x,y)))

def emptyFaces (n : ℕ) : Faces A := List.replicate n []
def faces (a : List A) (n : ℕ) : Faces A :=
  match a with
  | [] => []
  | x::xs => (x::xs)::emptyFaces n

theorem grid_length (a b : List A) : (grid a b).length = a.length*b.length := by
  unfold grid
  suffices ∀ l : List A, (l.flatMap (fun x => b.map (fun y => (x,y)))).length =
      l.length*b.length by simpa using this a.reverse
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,add_mul,add_comm]

theorem sweep {l : List A} {p : Word A} {n : ℕ} (u : List A) (x : A) (b v : List A)
    (t : Trace l p ((u++x::b++v)::emptyFaces n)) :
    Trace l (p++b.map (fun y => (x,y)))
      ((u++b++x::v)::emptyFaces (n+b.length)) := by
  induction b generalizing u p n with
  | nil => simpa using t
  | cons y b ih =>
    have a := Trace.cut (t:=emptyFaces n) x y u [] (b++v) (by simpa using t : Trace l p _)
    have c := ih (p:=p++[(x,y)]) (n:=n+1) (u++[y]) (by
      simpa [emptyFaces,List.replicate_succ] using a)
    simpa [List.append_assoc, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using c

theorem weave {l : List A} {p : Word A} {n : ℕ} (a b v : List A)
    (t : Trace l p ((a++b++v)::emptyFaces n)) :
    Trace l (p++grid a b) ((b++a++v)::emptyFaces (n+a.length*b.length)) := by
  induction a using List.reverseRecOn generalizing p n v with
  | nil => simpa [grid] using t
  | append_singleton a x ih =>
    have c := sweep (l:=l) (p:=p) (n:=n) a x b v (by simpa using t)
    have d := ih (p:=p++b.map (fun y => (x,y))) (n:=n+b.length) (x::v)
      (by simpa using c)
    simpa [grid,List.append_assoc,add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d

/-- Crossing two nonempty bundles merges their two marked boundaries at
the first crossing. Every later crossing seals one new boundary circle. -/
theorem cross {l : List A} {p : Word A} {n : ℕ} (a b : List A)
    (ha : a ≠ []) (hb : b ≠ []) (t : Trace l p (a::b::emptyFaces n)) :
    ∃ k, Trace l (p++grid a b) ((b++a)::emptyFaces k) ∧
      k+1 = n + a.length*b.length := by
  induction a using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a x _ =>
    cases b with
    | nil => contradiction
    | cons y b =>
      have first := Trace.join x y a [] [] b t
      have next := sweep (l:=l) (p:=p++[(x,y)]) (n:=n) (a++[y]) x b [] (by simpa using first)
      have last := weave (l:=l) (p:=p++[(x,y)]++b.map (fun z => (x,z))) (n:=n+b.length)
        a (y::b) [x] (by simpa using next)
      refine ⟨n+b.length+a.length*(y::b).length,?_,?_⟩
      · simpa [grid] using last
      · simp only [List.length_append,List.length_cons,List.length_nil]; ring

/-- A connected diagram with its marked ends in one boundary, in order.
The Euler equation counts vertices and segments of the subdivided arcs,
including the two free tips of each arc. -/
def Outcome [DecidableEq A] (l : List A) (p : Word A) (a : List A) (g : ℕ) : Prop :=
  a.Perm l ∧ ∃ n, Trace l p (faces a n) ∧
    (if a = [] then 0 else 2) + p.length = a.length + (faces a n).length + 2*g

end Ribbon

namespace Ribbon
variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
theorem faces_len {a : List A} (h : a ≠ []) (n : ℕ) :
    faces a n = a :: emptyFaces n := by cases a <;> simp_all [faces]

theorem combine {a b l r : List A} {p q : Word A} {g h : ℕ}
    (ta : Outcome l p a g) (tb : Outcome r q b h) :
    Outcome (l++r) (p++q++grid a b) (b++a) (g+h) := by
  obtain ⟨pa,i,t,u⟩ := ta
  obtain ⟨pb,j,w,v⟩ := tb
  refine ⟨(List.perm_append_comm.trans (pa.append pb)),?_⟩
  have z := t.parallel w
  by_cases ha : a = []
  · subst a
    refine ⟨j,by simpa [grid,faces] using z,?_⟩
    simp [faces] at u
    simp only [List.append_nil,List.length_append,grid_length,List.length_nil] 
    omega
  by_cases hb : b = []
  · subst b
    have emp : grid a [] = [] := List.length_eq_zero_iff.mp (by simp [grid_length])
    refine ⟨i,by simpa [emp,faces] using z,?_⟩
    simp [faces] at v
    simp only [List.nil_append,List.length_append,grid_length,List.length_nil,mul_zero]
    omega
  rw [faces_len ha,faces_len hb] at z
  have reorder : (a::emptyFaces i ++ b::emptyFaces j).Perm (a::b::emptyFaces (i+j)) := by
    rw [List.cons_append]
    apply List.Perm.cons
    unfold emptyFaces
    have plus : List.replicate (i+j) ([] : List A) = List.replicate i [] ++ List.replicate j [] := by
      clear * - i j
      induction i with
      | zero => simp
      | succ k ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ (n:=k)]; rfl
    rw [plus]
    exact List.perm_middle
  obtain ⟨k,done,count⟩ := cross a b ha hb (z.perm reorder)
  have ne : b++a ≠ [] := by simp [ha]
  refine ⟨k,by rwa [faces_len ne],?_⟩
  rw [faces_len ne,ite_eq_right ne]
  rw [faces_len ha,ite_eq_right ha] at u
  rw [faces_len hb,ite_eq_right hb] at v
  simp only [List.length_append,grid_length,List.length_cons,emptyFaces,List.length_replicate] at *
  omega

def pick (keep : A → Bool) (p : Word A) : Word A :=
  p.filter fun e => keep e.1 && keep e.2

omit [DecidableEq A] in
theorem pick_grid (keep : A → Bool) (a b : List A) :
    pick keep (grid a b) = grid (a.filter keep) (b.filter keep) := by
  unfold pick grid
  rw [← List.filter_reverse]
  generalize a.reverse = t
  induction t with
  | nil => simp
  | cons x t ih =>
    cases h : keep x <;> simp [List.filter_map, Function.comp_def,h,ih]

omit [DecidableEq A] in
theorem pick_append (keep : A → Bool) (a b : Word A) :
    pick keep (a++b) = pick keep a ++ pick keep b := List.filter_append _ _

end Ribbon

namespace Ribbon
variable {A B : Type}
def relabel (f : A → B) (p : Word A) : Word B := p.map (fun e => (f e.1,f e.2))

theorem Trace.rename {l : List A} {p : Word A} {s : Faces A} (f : A → B) (t : Trace l p s) :
    Trace (l.map f) (relabel f p) (s.map (List.map f)) := by
  unfold relabel
  induction t with
  | start l => simpa [Function.comp_def] using (Trace.start (l.map f))
  | parallel _ _ a b => simpa using a.parallel b
  | perm _ e a => exact a.perm (e.map _)
  | rotate u v _ a =>
    simp only [List.map_cons,List.map_append] at *
    exact .rotate _ _ a
  | join x y u v w z _ a =>
    simp only [List.map_append,List.map_cons,List.map_nil] at *
    exact .join (f x) (f y) (u.map f) (v.map f) (w.map f) (z.map f) a
  | cut x y u m v _ a =>
    simp only [List.map_append,List.map_cons,List.map_nil] at *
    exact .cut (f x) (f y) (u.map f) (m.map f) (v.map f) a

theorem Outcome.rename [DecidableEq A] [DecidableEq B] {l a : List A}
    {p : Word A} {g : ℕ} (f : A → B) (t : Outcome l p a g) :
    Outcome (l.map f) (relabel f p) (a.map f) g := by
  obtain ⟨pe,n,h,e⟩ := t
  refine ⟨pe.map _,n,?_,?_⟩
  · cases a <;> simpa [faces,emptyFaces] using h.rename f
  · cases a <;> simpa [faces,emptyFaces,relabel] using e
end Ribbon
