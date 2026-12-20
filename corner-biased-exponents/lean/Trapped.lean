import Strata
namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ}
def InBox (a c : Bool → ℤ) (z : Site) := ∀ b, a b < (view b z).1 ∧ (view b z).1 ≤ c b
def OnContour (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (z : Site) :=
  InBox a c z ∧ stratum w d z = threshold w d a h
lemma box_view (a c : Bool → ℤ) (b : Bool) (x y : ℤ) :
    InBox a c (view b (x,y)) ↔
    (a b < x ∧ x ≤ c b) ∧ (a (!b) < y ∧ y ≤ c (!b)) := by
  cases b <;> simp [InBox,view,Bool.forall_bool,and_comm]
lemma Pair.stay (p : Pair w d a c h) (b : Bool) (x y : ℤ)
    (u : OnContour w d a c h (view b (x,y))) :
    InBox a c (view b (x,partner (w (b,x)) y)) := by
  obtain ⟨r,e⟩ := u
  obtain ⟨⟨u,v⟩,yl,yr⟩ := (box_view _ _ _ _ _).mp r
  rw [box_view]
  refine ⟨⟨u,v⟩,?_⟩
  rw [stratum_eq p.1,threshold_flip _ _ _ _ b] at e
  have t := (p.low_range b x u v).1
  have l : foot (w (b,x)) y ≠ a (!b) := by intro g; rw [g] at e; omega
  have r : foot (w (b,x)) y ≠ c (!b) := by
    intro g; rw [g,(p.2.2.2 (!b)).2.1] at e; omega
  unfold foot at l r
  unfold partner at l r ⊢
  split_ifs at * <;> omega
lemma Pair.trapped (p : Pair w d a c h) {o : Site}
    (u : OnContour w d a c h o) {z : Site} (v : z ∈ component w o) :
    OnContour w d a c h z := by
  obtain ⟨n,t⟩ := v
  induction n generalizing z with
  | zero => change z=o at t; subst z; exact u
  | succ n ih =>
    rcases t with g|⟨r,k,e⟩
    · exact ih g
    have m := ih k
    refine ⟨?_,by unfold stratum; rw [←level_edge _ _ _ e]; exact m.2⟩
    rcases e with rfl|rfl
    · exact p.stay true r.1 r.2 m
    · exact p.stay false r.2 r.1 m
lemma Pair.finite (p : Pair w d a c h) {o : Site} (u : OnContour w d a c h o) :
    (component w o).Finite := by
  refine ((Set.finite_Ioc (a true) (c true)).prod (Set.finite_Ioc (a false) (c false))).subset ?_
  intro z hz
  have t := (p.trapped u hz).1
  exact ⟨t true,t false⟩
#print axioms Pair.trapped
end Corner
