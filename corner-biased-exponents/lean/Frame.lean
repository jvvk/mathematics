import Boundary
namespace Corner
open Finset
structure Frame (s : Finset Site) where
  lo : Bool → ℤ
  hi : Bool → ℤ
  inside : ∀ z ∈ s, ∀ b, lo b < (view b z).1 ∧ (view b z).1 ≤ hi b
  left : ∀ b, ∃ z ∈ s, (view b z).1 = lo b + 1
  right : ∀ b, ∃ z ∈ s, (view b z).1 = hi b

variable {w : Pattern} {s : Finset Site} {o : Site}
lemma Loop.frame (l : Loop w s o) : Nonempty (Frame s) := by
  have hn : s.Nonempty := ⟨o,(l.mem o).mpr (self w o)⟩
  choose a ha ma using fun b : Bool => exists_min_image s (fun z => (view b z).1) hn
  choose c hc mc using fun b : Bool => exists_max_image s (fun z => (view b z).1) hn
  refine ⟨⟨fun b => (view b (a b)).1-1,fun b => (view b (c b)).1,?_,?_,?_⟩⟩
  · intro z hz b; exact ⟨by have := ma b z hz; omega,mc b z hz⟩
  · exact fun b => ⟨_,ha b,(sub_add_cancel _ _).symm⟩
  · exact fun b => ⟨_,hc b,rfl⟩

lemma Frame.width (f : Frame s) (hc : closed w s) (b : Bool) : f.lo b+1 < f.hi b := by
  obtain ⟨z,hz,e⟩ := f.left b
  have t := f.inside _ (hc _ hz _ (across_edge w (!b) z)) b
  have u : (view b (across w (!b) z)).1 ≠ (view b z).1 := by
    cases b <;> exact partner_ne _ _
  omega
lemma Frame.inside_shade (f : Frame s) (hc : closed w s) (b : Bool) (x y : ℤ)
    (e : shadeB s b x y ≠ 0) : f.lo b < x ∧ x < f.hi b := by
  constructor
  · by_contra! h
    exact e (outside hc b x y (.inr fun z hz => h.trans_lt (f.inside z hz b).1))
  · by_contra! h
    exact e (outside hc b x y (.inl fun z hz => (f.inside z hz b).2.trans h))
lemma transverse (b : Bool) (z : Site) (hz : z ∈ s) {v : Site} (e : edge w z v)
    (i : ℤ) (p : (view b z).1 ≤ i) (q : i < (view b v).1) :
    ∃ j, view (!b) (j,i) ∈ s ∧ partner (w (!b,j)) i = i+1 := by
  have g : v = across w b z ∨ v = across w (!b) z := by
    cases b
    · exact Or.symm e
    · exact e
  rcases g with rfl|rfl
  · rw [view_across] at q; exact (not_lt_of_ge p q).elim
  let j := (view (!b) z).1
  have m : (view b (across w (!b) z)).1 = partner (w (!b,j)) (view b z).1 := by
    cases b <;> rfl
  rw [m] at q
  have t : (view b z).1 = i ∧ partner (w (!b,j)) i = i+1 := by
    have d : partner (w (!b,j)) (view b z).1 = (view b z).1 + 1 ∨
        partner (w (!b,j)) (view b z).1 = (view b z).1 - 1 := by
      unfold partner; split_ifs <;> simp
    have r : (view b z).1 = i := by omega
    exact ⟨r,by rw [←r]; omega⟩
  refine ⟨j,?_,t.2⟩
  rw [←t.1,show (j,(view b z).1) = view (!b) z by cases b <;> rfl,view_view]
  exact hz
lemma Loop.shaded (l : Loop w s o) (f : Frame s) (b : Bool) (i : ℤ)
    (il : f.lo b < i) (ir : i < f.hi b) : ∃ j, shadeB s b i j ≠ 0 := by
  by_contra! h
  have keep (z : Site) (hz : z ∈ s) (v : Site) (e : edge w z v)
      (p : (view b z).1 ≤ i) : (view b v).1 ≤ i := by
    by_contra! q
    obtain ⟨j,hj,ej⟩ := transverse b z hz e i p q
    have t := cross_bound l.hc (!b) j i
    simp [flip_shade,h,hj,ej] at t
  have path (z : Site) (n : ℕ) (a : reach w o n z) : (view b z).1 ≤ i ↔ (view b o).1 ≤ i := by
    induction n generalizing z with
    | zero => change z=o at a; rw [a]
    | succ n ih =>
      rcases a with t|⟨v,hv,e⟩
      · exact ih z t
      · rw [←ih v hv]
        have hv' := (l.mem v).mpr ⟨n,hv⟩
        exact ⟨keep z (l.hc _ hv' _ e) v (edge_symm _ e),keep v hv' z e⟩
  obtain ⟨u,hu,eu⟩ := f.left b
  obtain ⟨v,hv,ev⟩ := f.right b
  obtain ⟨n,hn⟩ := (l.mem u).mp hu
  obtain ⟨m,hm⟩ := (l.mem v).mp hv
  have a := path u n hn
  have c := path v m hm
  omega
#print axioms Loop.shaded
end Corner
