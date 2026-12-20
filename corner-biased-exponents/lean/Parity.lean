import Landscape
open Finset
namespace Corner
set_option maxHeartbeats 1200000
def closed (w : Pattern) (s : Finset Site) :=
  ∀ x ∈ s, ∀ y, edge w x y → y ∈ s
def view (b : Bool) (x : Site) := if b then x else x.swap
def across (w : Pattern) (b : Bool) (x : Site) := if b then vertical w x else horizontal w x
lemma view_view (b : Bool) (x : Site) : view b (view b x) = x := by cases b <;> simp [view]
lemma across_edge (w : Pattern) (b : Bool) (x : Site) : edge w x (across w b x) := by
  cases b <;> simp [edge,across]
lemma across_sq (w : Pattern) (b : Bool) (x : Site) : across w b (across w b x) = x := by
  cases b <;> simp [across,vertical,horizontal,partner_sq]
lemma across_ne (w : Pattern) (b : Bool) (x : Site) : across w b x ≠ x := by
  intro e
  have a := across_edge w b x; rw [e] at a; exact (degree w x).2 a
lemma view_across (w : Pattern) (b : Bool) (x : Site) :
    view b (across w b x) =
      ((view b x).1,partner (w (b,(view b x).1)) (view b x).2) := by
  cases b <;> rfl

abbrev Bit := ZMod 2
def shade (s : Finset Site) (x y : ℤ) : Bit :=
  ∑ z ∈ s, if z.1 ≤ x ∧ z.2 ≤ y then 1 else 0
def shadeB (s : Finset Site) (b : Bool) (x y : ℤ) :=
  shade s (view b (x,y)).1 (view b (x,y)).2
lemma shadeB_eq (s : Finset Site) (b : Bool) (x y : ℤ) :
    shadeB s b x y = ∑ z ∈ s, if (view b z).1 ≤ x ∧ (view b z).2 ≤ y then 1 else 0 := by
  cases b
  · simp [shadeB,shade,view,and_comm]
  · rfl
lemma paired_sum {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool)
    (f : Site → Bit) (h : ∀ z ∈ s, f (across w b z) = f z) : ∑ z ∈ s, f z = 0 := by
  apply sum_involution (fun z _ => across w b z)
  · intro z hz; rw [h z hz,←two_mul, show (2:Bit)=0 by decide,zero_mul]
  · intro z _ _; exact across_ne _ _ _
  · intro z hz; exact hc z hz _ (across_edge _ _ _)
  · intro z _; exact across_sq _ _ _
lemma cross_bound {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool) (x y : ℤ) :
    shadeB s b x y - shadeB s b (x-1) y =
      if view b (x,y) ∈ s ∧ partner (w (b,x)) y = y+1 then 1 else 0 := by
  let f (z : Site) : Bit := if (view b z).1 = x ∧ (view b z).2 ≤ y ∧
      partner (w (b,x)) (view b z).2 ≤ y then 1 else 0
  have zf : ∑ z ∈ s, f z = 0 := by
    refine paired_sum hc b f ?_
    intro z _
    unfold f
    rw [view_across]
    by_cases a : (view b z).1 = x
    · simp [a,partner_sq,and_comm]
    · simp [a]
  let r := view b (x,y)
  let g (z : Site) : Bit := if z = r ∧ partner (w (b,x)) y = y+1 then 1 else 0
  have zg : ∑ z ∈ s, g z =
      if r ∈ s ∧ partner (w (b,x)) y = y+1 then 1 else 0 := by
    by_cases a : partner (w (b,x)) y = y+1 <;> simp [g,a]
  rw [shadeB_eq,shadeB_eq,←zg,←sum_sub_distrib]
  conv => rhs; rw [←zero_add (∑ z ∈ s, g z),←zf,←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have eq : z = r ↔ (view b z).1 = x ∧ (view b z).2 = y := by
    constructor
    · rintro rfl; simp [r,view_view]
    · intro t
      rw [←view_view b z,show view b z = (x,y) from Prod.ext t.1 t.2]
  unfold f g
  simp only [eq]
  by_cases i : (view b z).1 = x
  · by_cases j : (view b z).2 = y
    · simp [i,j,partner]; split_ifs <;> norm_num <;> omega
    · have h : (view b z).2 ≤ y → partner (w (b,x)) (view b z).2 ≤ y := by
        unfold partner; split <;> omega
      simp [i,j]; split_ifs <;> first | rfl | omega
  · have h : (view b z).1 ≤ x ↔ (view b z).1 ≤ x-1 := by omega
    simp [h,i]
lemma outside {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool) (x y : ℤ)
    (e : (∀ z ∈ s, (view b z).1 ≤ x) ∨ (∀ z ∈ s, x < (view b z).1)) :
    shadeB s b x y = 0 := by
  rw [shadeB_eq]
  rcases e with h|h
  · apply paired_sum hc (!b)
    intro z hz
    have t : (view b (across w (!b) z)).2 = (view b z).2 := by cases b <;> rfl
    simp [h _ (hc _ hz _ (across_edge _ _ _)),h z hz,t]
  · exact sum_eq_zero fun z hz => ite_eq_right fun a => (h z hz).not_ge a.1
end Corner

