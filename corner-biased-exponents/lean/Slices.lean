import Frame
namespace Corner
open Finset
set_option maxHeartbeats 700000
variable {w : Pattern} {s : Finset Site} {o : Site}
lemma Loop.margins (l : Loop w s o) (f : Frame s) (b : Bool) (y : ℤ)
    (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    ∃ i j, f.lo b < i ∧ i ≤ j ∧ j < f.hi b ∧
      shadeB s b i y ≠ shadeB s b (i-1) y ∧
      shadeB s b (j+1) y ≠ shadeB s b j y ∧
      shadeB s b i y ≠ 0 ∧ shadeB s b (i-1) y = 0 ∧ shadeB s b (j+1) y = 0 := by
  let t := (Ioo (f.lo b) (f.hi b)).filter (fun x => shadeB s b x y ≠ 0)
  have mem (x : ℤ) : x ∈ t ↔ shadeB s b x y ≠ 0 :=
    ⟨fun h => (mem_filter.mp h).2, fun h =>
      mem_filter.mpr ⟨mem_Ioo.mpr (f.inside_shade l.hc b x y h),h⟩⟩
  obtain ⟨x,hx⟩ := l.shaded f (!b) y yl yr
  rw [flip_shade] at hx
  have tn : t.Nonempty := ⟨x,(mem x).mpr hx⟩
  let i := t.min' tn
  let j := t.max' tn
  have hi := (mem i).mp (min'_mem t tn)
  have hj := (mem j).mp (max'_mem t tn)
  have ij : i ≤ j := min'_le _ _ (max'_mem t tn)
  have m : shadeB s b (i-1) y = 0 := by
    by_contra e
    have : i ≤ i-1 := min'_le _ _ ((mem _).mpr e)
    omega
  have n : shadeB s b (j+1) y = 0 := by
    by_contra e
    have : j+1 ≤ j := le_max' _ _ ((mem _).mpr e)
    omega
  exact ⟨i,j,(f.inside_shade l.hc b i y hi).1,ij,(f.inside_shade l.hc b j y hj).2,
    by rw [m]; exact hi,by rw [n]; exact hj.symm,hi,m,n⟩
lemma Loop.slice (l : Loop w s o) (f : Frame s) (b : Bool) (y : ℤ)
    (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    let X := walk w (direction w s o)
    let H := offset w s o
    ∃ a c, f.lo b ≤ a ∧ a+1 < c ∧ c ≤ f.hi b ∧
      X b a + X (!b) y = H ∧ X b c + X (!b) y = H ∧
      X b (a+1) + X (!b) y = H+1 := by
  obtain ⟨i,j,il,ij,jr,e,g,hi,m,n⟩ := l.margins f b y yl yr
  have u := l.boundary b i y e
  have v := l.boundary b (j+1) y (by rw [add_sub_cancel_right]; exact g)
  simp only [m,n,hi,ite_true,ite_false,add_zero] at u v
  refine ⟨i-1,j+1,by omega,by omega,by omega,u.2,v.1,?_⟩
  rw [sub_add_cancel]; exact u.1

lemma Loop.peak (l : Loop w s o) (f : Frame s) (b : Bool) :
    let X := walk w (direction w s o)
    let H := offset w s o
    ∃ y, f.lo (!b) < y ∧ y < f.hi (!b) ∧
      (∀ j, f.lo (!b) < j → j < f.hi (!b) → X (!b) j ≤ X (!b) y) ∧
      X b (f.lo b) + X (!b) y = H ∧ X b (f.hi b) + X (!b) y = H ∧
      ∀ i, f.lo b < i → i < f.hi b → H < X b i + X (!b) y := by
  intro X H
  have ne : (Ioo (f.lo (!b)) (f.hi (!b))).Nonempty :=
    ⟨_,mem_Ioo.mpr ⟨by omega,f.width l.hc (!b)⟩⟩
  obtain ⟨y,hy,my⟩ := exists_max_image _ (X (!b)) ne
  obtain ⟨yl,yr⟩ := mem_Ioo.mp hy
  have bound (j : ℤ) (a : f.lo (!b) < j) (c : j < f.hi (!b)) :
      X (!b) j ≤ X (!b) y := my _ (mem_Ioo.mpr ⟨a,c⟩)
  have high (i : ℤ) (p : f.lo b < i) (q : i < f.hi b) : H < X b i + X (!b) y := by
    have k := l.slice f (!b) i
    rw [Bool.not_not] at k
    obtain ⟨a,c,r,t,u,_,_,g⟩ := k p q
    have m := bound (a+1) (by omega) (by omega)
    change X (!b) (a+1) + X b i = H+1 at g
    omega
  obtain ⟨a,c,r,t,u,v,z,_⟩ := l.slice f b y yl yr
  change X b a + X (!b) y = H at v
  change X b c + X (!b) y = H at z
  have ea : a = f.lo b := by
    by_contra h
    have := high a (by omega) (by omega)
    omega
  have ec : c = f.hi b := by
    by_contra h
    have := high c (by omega) (by omega)
    omega
  subst a c
  exact ⟨y,yl,yr,bound,v,z,high⟩
#print axioms Loop.peak
end Corner
