import WeightedErase
import Transport
open MeasureTheory
noncomputable section
namespace Corner
def byAxis (u : Site) (b : Bool) := if b then u.1 else u.2
variable {u : Site} (g : evenShift u)
include g
lemma axis_even (b : Bool) : byAxis u b % 2 = 0 := by cases b; exact g.2; exact g.1
lemma step_shift (w : Pattern) (b : Bool) (j : ℤ) :
    dx (pull u w) b j = dx w b (j+byAxis u b) := by
  have e := axis_even g b
  simp only [dx,pull,Function.comp_apply,relabel,Equiv.coe_fn_mk,shift,
    ←show byAxis u b = (if b then u.1 else u.2) from rfl,e,ite_true,
    show (j+byAxis u b)%2=j%2 by omega]
lemma alt_shift (w : Pattern) (b : Bool) (j : ℤ) :
    altitude (pull u w) b j = altitude w b (j+byAxis u b) - altitude w b (byAxis u b) := by
  have e (x : ℤ) := (alt_step (pull u w) b x).trans
    ((step_shift g w b x).trans (alt_step w b (x+byAxis u b)).symm)
  induction j using Int.induction_on with
  | zero => simp [altitude,trail]
  | succ n ih =>
    have t := e (↑n+1)
    rw [add_sub_cancel_right,show (↑n:ℤ)+1+byAxis u b-1=↑n+byAxis u b by omega] at t
    omega
  | pred n ih =>
    have t := e (-↑n)
    rw [show -(↑n:ℤ)+byAxis u b-1= -↑n-1+byAxis u b by omega] at t
    omega
lemma walk_shift (w : Pattern) (d : ℤ) (b : Bool) (j : ℤ) :
    walk (pull u w) d b j = walk w d b (j+byAxis u b) - walk w d b (byAxis u b) := by
  simp only [walk,alt_shift g,mul_sub]
lemma pair_shift {w : Pattern} {d h : ℤ} {a c : Bounds} (p : Pair (pull u w) d a c h) :
    Pair w d (a+byAxis u) (c+byAxis u) h := by
  refine ⟨p.1,?_,p.2.2.1,?_⟩
  · have k := p.2.1
    simp only [compatible,Pi.add_apply,byAxis,ite_true,Bool.false_eq_true,ite_false] at *
    have := g.1; have := g.2; omega
  intro b
  have ⟨e,t,f,x,y,z,k⟩ := p.2.2.2 b
  simp only [walk_shift g] at t f k
  simp only [Pi.add_apply]
  refine ⟨by omega,by omega,?_,x+byAxis u b,by omega,by omega,by omega⟩
  intro j hj jk
  have v := f (j-byAxis u b) (by omega) (by omega)
  rw [sub_add_cancel] at v
  omega
lemma view_shift (b : Bool) (z : Site) :
    (view b (move u z)).1 = (view b z).1 + byAxis u b := by
  rw [move_eq g]; cases b <;> rfl
def shiftFrame {s : Finset Site} (f : Frame s) (k : evenShift u) :
    Frame (s.map (move u).toEmbedding) where
  lo := f.lo+byAxis u
  hi := f.hi+byAxis u
  inside := by
    intro z hz b
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    simpa only [Equiv.toEmbedding_apply,view_shift k,Pi.add_apply,add_lt_add_iff_right,
      add_le_add_iff_right] using f.inside x hx b
  left := by
    intro b
    obtain ⟨z,hz,e⟩ := f.left b
    refine ⟨_,Finset.mem_map_of_mem _ hz,?_⟩
    simp only [Equiv.toEmbedding_apply,view_shift k,e,Pi.add_apply]; omega
  right := by
    intro b
    obtain ⟨z,hz,e⟩ := f.right b
    refine ⟨_,Finset.mem_map_of_mem _ hz,?_⟩
    simp only [Equiv.toEmbedding_apply,view_shift k,e,Pi.add_apply]
lemma spans_shift {w : Pattern} {a c : Bounds} {s : Finset Site}
    (v : Spans (pull u w) a c s) :
    Spans w (a+byAxis u) (c+byAxis u) (s.map (move u).toEmbedding) := by
  obtain ⟨⟨x,l⟩,f,rfl,rfl⟩ := v
  refine ⟨⟨move u x,loop_eq.mpr ?_⟩,shiftFrame f g,rfl,rfl⟩
  rw [←comp_image,loop_eq.mp l,Finset.coe_map]
  rfl
lemma weight_shift_le (p q : Bias) (a : Bounds) (d : ℤ) (h : ℕ) :
    (∫⁻ w, outerLen d a h w ∂law p q) ≤ (∫⁻ w, outerLen d (a+byAxis u) h w ∂law p q) := by
  calc
    _ = ∫⁻ w, outerLen d a h (pull u w) ∂law p q := by
      rw [←lintegral_map (outer_meas ..) (pull_meas _),law_pull]
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      dsimp only
      by_cases k : ∃ c, Pair (pull u w) d a c h
      · obtain ⟨c,t⟩ := k
        obtain ⟨s,v⟩ := t.exists_spanning
        rw [t.outer v,(pair_shift g t).outer (spans_shift g v),Finset.card_map]
      · rw [outer_zero k]; exact bot_le
omit g in
theorem weight_parity (p q : Bias) {a r : Bounds} (d : ℤ) (h : ℕ)
    (k : ∀ b, a b % 2 = r b % 2) :
    outerWeight p q d a h = outerWeight p q d r h := by
  have le {x y : Bounds} (e : ∀ b, x b % 2 = y b % 2) :
      (∫⁻ w, outerLen d x h w ∂law p q) ≤ (∫⁻ w, outerLen d y h w ∂law p q) := by
    let v : Site := (y true-x true,y false-x false)
    have t : evenShift v := by
      have := e true; have := e false
      unfold evenShift v; dsimp; omega
    have eq : x+byAxis v=y := by
      funext b; cases b <;> simp [byAxis,v]
    simpa only [eq] using weight_shift_le t p q x d h
  exact congrArg ENNReal.toReal (le_antisymm (le k) (le fun b => (k b).symm))
#print axioms weight_parity
end Corner

