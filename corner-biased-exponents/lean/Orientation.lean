import Parity
open Finset
namespace Corner
set_option maxHeartbeats 1600000

def side (d x : ℤ) := if d=1 then x else x-1
def tint (w : Pattern) (s : Finset Site) (x : Site) :=
  shade s (side (dx w true x.1) x.1) (foot (w (true,x.1)) x.2)
lemma below_partner (b : Bool) (i : ℤ) : partner b (i-1) = i ↔ partner b i = i-1 := by
  constructor
  · intro h; rw [←h,partner_sq,h]
  · intro h; rw [←h,partner_sq]
lemma around {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s)
    (b : Bool) :
    let x := (view b z).1
    let y := (view b z).2
    let a := partner (w (b,x)) y
    (shadeB s b x y - shadeB s b (x-1) y = if a = y+1 then 1 else 0) ∧
    (shadeB s b x (y-1) - shadeB s b (x-1) (y-1) = if a = y-1 then 1 else 0) := by
  intro x y a
  have ex : view b (x,y) = z := view_view b z
  rw [cross_bound hc,cross_bound hc,ex]
  simp only [hz,true_and,sub_add_cancel,below_partner]
  refine ⟨rfl,?_⟩
  by_cases t : a=y-1
  · have e : view b (x,y-1) = across w b z := by
      rw [←view_view b (across w b z),view_across]
      change view b (x,y-1) = view b (x,a)
      rw [t]
    rw [e]
    simp [hc z hz _ (across_edge w b z),a]
  · change partner (w (b,x)) y ≠ y-1 at t
    simp [t,a]
set_option linter.unusedSimpArgs false in
lemma tint_h {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s) :
    tint w s z = shade s (foot (w (false,z.2)) z.1) (side (dx w false z.2) z.2) := by
  have ⟨a,b⟩ := around hc hz true
  have ⟨c,d⟩ := around hc hz false
  simp only [shadeB,view,ite_true,Bool.false_eq_true,ite_false,Prod.fst_swap,Prod.snd_swap] at a b c d
  unfold tint foot side dx sign
  unfold partner at a b c d ⊢
  cases hx : w (true,z.1) <;> cases hy : w (false,z.2) <;>
    by_cases u : z.1%2=1 <;> by_cases v : z.2%2=1 <;>
    have h1 : z.1%2=0 ↔ ¬z.1%2=1 := by omega
  all_goals
    have h2 : z.2%2=0 ↔ ¬z.2%2=1 := by omega
    simp [hx,hy,u,v,h1,h2,min_eq_left (by omega : z.1 ≤ z.1+1),
      min_eq_left (by omega : z.2 ≤ z.2+1),min_eq_right (by omega : z.1-1 ≤ z.1),
      min_eq_right (by omega : z.2-1 ≤ z.2)] at a b c d ⊢
  all_goals grind
lemma tint_equal {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s)
    {t : Site} (he : edge w z t) : tint w s z = tint w s t := by
  have ht := hc _ hz _ he
  rcases he with rfl|rfl
  · simp [tint,vertical,foot_pair]
  · rw [tint_h hc hz,tint_h hc ht]
    simp [horizontal,foot_pair]
lemma tint_component {w : Pattern} {s : Finset Site} {x : Site} (hc : closed w s)
    (hx : ∀ z, z ∈ s ↔ z ∈ component w x) {z : Site} (hz : z ∈ s) :
    tint w s z = tint w s x := by
  obtain ⟨n,hn⟩ := (hx z).mp hz
  clear hz
  induction n generalizing z with
  | zero => change z=x at hn; rw [hn]
  | succ n ih =>
    rcases hn with a|⟨y,hy,h⟩
    · exact ih a
    · exact (tint_equal hc ((hx y).mpr ⟨n,hy⟩) h).symm.trans (ih hy)
#print axioms tint_component
end Corner

