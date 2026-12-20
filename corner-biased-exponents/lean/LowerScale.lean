import LocalScale
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {s : ℝ}
lemma down_of_bulk (d : UpperMass p q o s) (l : LowerMass p q o s) (hs : 0<s) :
    Down (mass p q o) s := by
  obtain ⟨M,C,u,v,d⟩ := d
  obtain ⟨c,hc,l⟩ := l
  obtain ⟨R,J,pr,a,r⟩ := choose_window (C:=C) hc hs
  let B := 16*R^2
  let D := 4*B
  let H := M*J
  let E := Real.exp (-(256*((D:ℝ)*H)))
  have ep : 0 < E := Real.exp_pos _
  refine ⟨E*(c/2)/(4*((D:ℝ)+1)),by positivity,?_⟩
  have bp : 0<B := by unfold B; positivity
  have t := pick_lim bp
  have f : Tendsto (fun i : ℕ => R*i) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i] with j w
    exact w.trans (Nat.le_mul_of_pos_left j pr)
  filter_upwards [eventually_ge_atTop B,t.eventually d,t.eventually l,t.eventually (f.eventually d),
    t.eventually (eventually_ge_atTop (100*H+1))] with n b e y z g odd
  let k := (n/B).sqrt^2
  rw [mul_pow] at z
  obtain ⟨x,w⟩ := square_pick bp b
  have pk : 100*H+1 ≤ k := g.trans (Nat.le_self_pow (by decide) _)
  have m := bulk e y a z r pr (n:=n) (by rw [←mul_assoc]; exact x)
  have j := back_sum p q o odd (H:=H) (k:=k) (by omega) w (by omega)
  have i : (k:ℝ)^s*k ≤ (n:ℝ)^(s+1) := by
    have q : 0<k := by omega
    rw [←Real.rpow_add_one (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.le_mul_of_pos_left k bp).trans x) (by linarith)
  have pn : 0<n := bp.trans_le b
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left i (show 0 ≤ mass p q o n from measureReal_nonneg)) (by positivity))
  change E * _ ≤ 4*((D:ℝ)+1)*k*mass p q o n at j
  change c/2 ≤ (law p q).real (⋃ m ∈ Finset.range (n+1), cells o m (highSet k H)) * (k:ℝ)^s at m
  linarith only [mul_le_mul_of_nonneg_left m ep.le,mul_le_mul_of_nonneg_right j (show 0 ≤ (k:ℝ)^s by positivity)]
#print axioms down_of_bulk
end Corner.Duration
