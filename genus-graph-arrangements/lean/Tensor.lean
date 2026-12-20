import Bundles
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Count binary boundary colourings directly from the crossing word.
A matrix at each port gives a weight to its ordered pair of side colours.
Closing a boundary gives the trace of the product around it. -/
namespace Ribbon
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℕ
abbrev elem (i j : Fin 2) : M := Matrix.single i j 1

theorem fuse (u v : M) :
    (∑ i, ∑ j, trace (elem i j * u) * trace (elem j i * v)) = trace (v*u) := by
  simp [trace,Fin.sum_univ_two,elem,Matrix.mul_apply,Matrix.single_apply]; ring

theorem separate (u v : M) :
    (∑ i, ∑ j, trace (elem i j * u * elem j i * v)) = trace u * trace v := by
  simp [trace,Fin.sum_univ_two,elem,Matrix.mul_apply,Matrix.single_apply]; ring

variable {A : Type}

def pathWeight (m : A → M) (l : List A) := (l.map m).prod
def weight (m : A → M) (f : Faces A) := (f.map (fun a => trace (pathWeight m a))).prod
def initWeight (m : A → M) (l : List A) := (l.map (fun a => trace (m a))).prod

@[simp] theorem path_append (m : A → M) (u v : List A) :
    pathWeight m (u++v) = pathWeight m u * pathWeight m v := by simp [pathWeight]
@[simp] theorem path_cons (m : A → M) (x : A) (v : List A) :
    pathWeight m (x::v) = m x * pathWeight m v := by simp [pathWeight]
@[simp] theorem weight_cons (m : A → M) (u : List A) (f : Faces A) :
    weight m (u::f) = trace (pathWeight m u) * weight m f := rfl
@[simp] theorem weight_append (m : A → M) (f g : Faces A) :
    weight m (f++g) = weight m f * weight m g := by simp [weight]
theorem weight_rot (m : A → M) (u v : List A) (t : Faces A) :
    weight m ((u++v)::t) = weight m ((v++u)::t) := by
  simp only [weight_cons,path_append,trace_mul_comm (pathWeight m u) (pathWeight m v)]

theorem w_congr {m n : A → M} {t : Faces A} (eq : ∀ a ∈ t.flatten, m a = n a) :
    weight m t = weight n t := by
  unfold weight pathWeight
  congr 1
  apply List.map_congr_left
  intro l h
  rw [List.map_congr_left (l:=l) (f:=m) (g:=n) (fun a ha =>
    eq a (List.mem_flatten.mpr ⟨l,h,ha⟩))]

theorem Trace.ports {l : List A} {p : Word A} {f : Faces A} (t : Trace l p f) :
    f.flatten.Perm l := by
  classical
  induction t with
  | start l => induction l with
    | nil => exact .refl _
    | cons x l ih => exact ih.cons x
  | parallel _ _ a b => rw [List.flatten_append]; exact a.append b
  | perm _ e a => exact e.flatten.symm.trans a
  | rotate _ _ _ a | join _ _ _ _ _ _ _ a | cut _ _ _ _ _ _ a =>
    refine List.Perm.trans ?_ a
    apply List.perm_iff_count.mpr
    intro z
    simp only [List.flatten_cons,List.count_append,List.count_cons]; omega

variable [DecidableEq A]

def changeAt (m : A → M) (x y : A) (i j : Fin 2) (a : A) :=
  if a = x then elem i j else if a = y then elem j i * (m y * m x) else m a

def step (w : (A → M) → ℕ) (e : A × A) (m : A → M) :=
  ∑ i, ∑ j, w (changeAt m e.1 e.2 i j)

theorem unchanged (m : A → M) (x y : A) (i j : Fin 2) (l : List A)
    (hx : x ∉ l) (hy : y ∉ l) :
    pathWeight (changeAt m x y i j) l = pathWeight m l := by
  unfold pathWeight
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [changeAt,ne_of_mem_of_not_mem ha hx,ne_of_mem_of_not_mem ha hy]

theorem rest (m : A → M) (x y : A) (i j : Fin 2) (t : Faces A)
    (hx : x ∉ t.flatten) (hy : y ∉ t.flatten) :
    weight (changeAt m x y i j) t = weight m t := by
  apply w_congr
  intro a ha
  simp [changeAt,ne_of_mem_of_not_mem ha hx,ne_of_mem_of_not_mem ha hy]

theorem join_rule (x y : A) (u v w z : List A) (t : Faces A)
    (nd : ((u++x::v)::(w++y::z)::t).flatten.Nodup) (m : A → M) :
    step (fun a => weight a ((u++x::v)::(w++y::z)::t)) (x,y) m =
    weight m ((u++y::x::z++w++v)::t) := by
  have pe : ((u++x::v)::(w++y::z)::t).flatten.Perm (x::y::(u++v++w++z++t.flatten)) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.flatten_cons,List.count_append,List.count_cons]; omega
  have h := pe.nodup nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at h
  obtain ⟨⟨ne,⟨⟨⟨⟨xu,xv⟩,xw⟩,xz⟩,xt⟩⟩,⟨⟨⟨⟨yu,yv⟩,yw⟩,yz⟩,yt⟩,_⟩ := h
  unfold step
  simp only [weight_cons,path_append,path_cons,unchanged m x y _ _ u xu yu,
    unchanged m x y _ _ v xv yv,unchanged m x y _ _ w xw yw,
    unchanged m x y _ _ z xz yz,rest m x y _ _ t xt yt]
  simp only [changeAt,ite_true,Ne.symm ne,ite_false]
  have rot (a b c : M) : trace (a*(b*c)) = trace (b*(c*a)) := by
    rw [trace_mul_comm a, mul_assoc]
  simp_rw [rot (pathWeight m u) (elem _ _) (pathWeight m v),
    rot (pathWeight m w) (elem _ _ * _) (pathWeight m z)]
  simp only [← mul_assoc (trace _) (trace _) (weight m t), ← Finset.sum_mul]
  simp only [mul_assoc]
  rw [fuse]
  rw [trace_mul_comm (pathWeight m u)]
  simp only [mul_assoc]

theorem cut_rule (x y : A) (u b v : List A) (t : Faces A)
    (nd : ((u++x::b++y::v)::t).flatten.Nodup) (m : A → M) :
    step (fun a => weight a ((u++x::b++y::v)::t)) (x,y) m =
    weight m ((u++y::x::v)::b::t) := by
  have pe : ((u++x::b++y::v)::t).flatten.Perm (x::y::(u++b++v++t.flatten)) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.flatten_cons,List.count_append,List.count_cons]; omega
  have h := pe.nodup nd
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at h
  obtain ⟨⟨ne,⟨⟨⟨xu,xb⟩,xv⟩,xt⟩⟩,⟨⟨⟨yu,yb⟩,yv⟩,yt⟩,_⟩ := h
  unfold step
  simp only [weight_cons,path_append,path_cons,unchanged m x y _ _ u xu yu,
    unchanged m x y _ _ b xb yb,unchanged m x y _ _ v xv yv,rest m x y _ _ t xt yt]
  simp only [changeAt,ite_true,Ne.symm ne,ite_false, ← Finset.sum_mul, mul_assoc]
  have sep := separate (pathWeight m b) (m y * m x * pathWeight m v * pathWeight m u)
  simp only [mul_assoc] at sep
  simp_rw [trace_mul_comm (pathWeight m u)]
  simp only [mul_assoc]
  rw [sep]
  ac_rfl

def Outside (l : List A) (f : (A → M) → ℕ) : Prop :=
  ∀ m n, (∀ x, x ∉ l → m x = n x) → f m = f n

theorem act {l : List A} (x y : A) (hx : x ∈ l) (hy : y ∈ l)
    (u h : (A → M) → ℕ) (ho : Outside l h) (m : A → M) :
    step (fun a => u a * h a) (x,y) m = step u (x,y) m * h m := by
  simp only [step,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ho (changeAt m x y i j) m (by
    intro z hz
    simp [changeAt,Ne.symm (ne_of_mem_of_not_mem hx hz),Ne.symm (ne_of_mem_of_not_mem hy hz)])]

theorem Trace.compute {l : List A} {p : Word A} {f : Faces A} (t : Trace l p f)
    (nd : l.Nodup) (h : (A → M) → ℕ) (ho : Outside l h) :
    p.foldl step (fun m => initWeight m l * h m) = fun m => weight m f * h m := by
  induction t generalizing h with
  | start l =>
    funext m
    simp [weight,initWeight,pathWeight,Function.comp_def]
  | @parallel a b p q f g t w ih jh =>
    obtain ⟨na,nb,ab⟩ := List.nodup_append.mp nd
    have ca := ih na (fun m => initWeight m b * h m) (by
      intro m n eq
      have eb : initWeight m b = initWeight n b := by
        unfold initWeight
        congr 1
        apply List.map_congr_left
        exact fun z hz => congrArg trace (eq z (fun ha => ab _ ha _ hz rfl))
      dsimp only
      rw [eb, ho m n (fun z hz => eq z (fun ha => hz (List.mem_append_left b ha)))])
    have cb := jh nb (fun m => weight m f * h m) (by
      intro m n eq
      dsimp only
      rw [w_congr (t:=f) (m:=m) (n:=n)
        (fun z hz => eq z (fun hb => ab _ (t.ports.subset hz) _ hb rfl)),
        ho m n (fun z hz => eq z (fun hb => hz (List.mem_append_right a hb)))])
    have ap (m : A → M) : initWeight m (a++b) = initWeight m a * initWeight m b := by
      simp [initWeight]
    simp only [List.foldl_append,ap,mul_assoc,ca,weight_append]
    simp_rw [mul_left_comm (weight _ f)]
    exact cb
  | perm _ e ih =>
    rw [ih nd h ho]
    funext m
    exact congrArg (· * h m) ((e.map _).prod_eq)
  | rotate u v _ ih =>
    rw [ih nd h ho]
    funext m
    rw [weight_rot m u v]
  | join x y u v w z t ih =>
    rw [List.foldl_append,ih nd h ho]
    funext m
    have hx := t.ports.subset (a:=x) (by simp)
    have hy := t.ports.subset (a:=y) (by simp)
    exact (act x y hx hy _ h ho m).trans
      (congrArg (· * h m) (join_rule x y u v w z _ (t.ports.symm.nodup nd) m))
  | cut x y u b v t ih =>
    rw [List.foldl_append,ih nd h ho]
    funext m
    have hx := t.ports.subset (a:=x) (by simp)
    have hy := t.ports.subset (a:=y) (by simp)
    exact (act x y hx hy _ h ho m).trans
      (congrArg (· * h m) (cut_rule x y u b v _ (t.ports.symm.nodup nd) m))

def binary (l : List A) (p : Word A) :=
  p.foldl step (fun m => initWeight m l) (fun _ => 1)

theorem Trace.binary_count {l : List A} {p : Word A} {f : Faces A} (t : Trace l p f)
    (nd : l.Nodup) : binary l p = 2^f.length := by
  have e := t.compute nd (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at e
  unfold binary
  rw [e]
  dsimp only
  clear e t
  induction f with
  | nil => simp [weight]
  | cons u f ih =>
    have a : pathWeight (fun _ : A => 1) u = 1 := by
      clear ih
      induction u with
      | nil => rfl
      | cons x u hi => rw [path_cons,hi,one_mul]
    rw [weight_cons,a,trace_one,ih,List.length_cons,pow_succ]
    simp [mul_comm]

theorem Trace.unique {l : List A} {p : Word A} {f g : Faces A}
    (t : Trace l p f) (w : Trace l p g) (nd : l.Nodup) : f.length = g.length :=
  Nat.pow_right_injective (le_refl 2) ((t.binary_count nd).symm.trans (w.binary_count nd))

end Ribbon
