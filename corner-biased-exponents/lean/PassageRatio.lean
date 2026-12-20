import BarrierSquare
open Finset
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ} {n : ℕ}
lemma shield_push (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) {b : ℝ} (v : 0 ≤ b)
    (h : ∀ i : ℤ, 0 < i → i < H → (n:ℤ)%2=(H-i)%2 → b*shield p H i ≤ atom p H n i) :
    ∀ i : ℤ, 0 < i → i < H → (↑(n+1:ℕ):ℤ)%2=(H-i)%2 →
      b*speed p H*shield p H i ≤ atom p H (n+1) i := by
  intro i l r e
  have u (j : ℤ) (x : 0 ≤ j) (y : j ≤ H) (k : (n:ℤ)%2=(H-j)%2) :
      b*shield p H j ≤ atom p H n j := by
    rcases x.eq_or_lt with z|z
    · rw [←z]; simpa [shield,barrierMass] using atom_nn hp H n 0
    rcases y.eq_or_lt with w|w
    · rw [w]; simpa [shield,barrierMass] using atom_nn hp H n H
    exact h j z w k
  have m := u (i+1) (by omega) (by omega) (by omega)
  have t := u (i-1) (by omega) (by omega) (by omega)
  obtain ⟨f,g⟩ := up_valid hp i
  have d : 0 < 1-upProb p i := by linarith
  rw [atom,ite_eq_left ⟨l,r⟩]
  linear_combination b*shield_step hp a i + (upProb p i)*m + (1-upProb p i)*t
theorem atom_ratio (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) :
    speed p H^2 * atom p H n 1 ≤ atom p H (n+2) 1 := by
  by_cases v : 0 < atom p H n 1
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt v)).trans (atom_nn hp ..)
  have k := (atom_support (by omega : 3 ≤ H) hp n (by decide : (0:ℤ)<1) (by omega)).mp v
  let S := (Ioo (0:ℤ) H).filter (fun i => (n:ℤ)%2=(H-i)%2)
  have e : (1:ℤ) ∈ S := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by decide,by omega⟩,k.2⟩
  obtain ⟨i,u,t⟩ := exists_min_image S (fun j => atom p H n j / shield p H j) ⟨1,e⟩
  obtain ⟨r,w⟩ := mem_filter.mp u
  obtain ⟨l,j⟩ := mem_Ioo.mp r
  have z := (atom_support (by omega : 3 ≤ H) hp n l j).mpr ⟨by omega,w⟩
  have o := shield_pos hp l j
  let b := atom p H n i / shield p H i
  have f : 0 ≤ b := (div_pos z o).le
  have h := shield_push hp a (n:=n) f (fun x m r p' =>
    (le_div_iff₀ (shield_pos hp m r)).mp (t x (mem_filter.mpr ⟨mem_Ioo.mpr ⟨m,r⟩,p'⟩)))
  have d := shield_push hp a (mul_nonneg f (speed_pos hp a).le) h i l j (by omega)
  have g : b*shield p H i = atom p H n i := div_mul_cancel₀ _ o.ne'
  have y : speed p H^2*atom p H n i ≤ atom p H (n+2) i := by
    rw [←g]; convert d using 1; ring
  apply le_of_mul_le_mul_right _ z
  linarith [mul_le_mul_of_nonneg_left y v.le,atom_order hp H n (by omega : (1:ℤ) ≤ i) (by omega)]
#print axioms atom_ratio
end Corner.Duration

