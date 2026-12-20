import TailStep
open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands
theorem diameter_upper (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, tailProb p q n * (n:ℝ)^gamma ≤ C := by
  obtain ⟨B,M,v⟩ := config_exists p q
  obtain ⟨D,d,y⟩ := high_upper p q
  obtain ⟨N,u⟩ := eventually_atTop.mp y
  have m : 0 < M := by have := v.2.1; omega
  let A := 16*M*(N+1)^2
  have g : 0 < gamma := by unfold gamma; linarith [alpha_bounds]
  let C := (A:ℝ)^gamma + 256*M*D
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n ≤ A
    · have b : (n:ℝ)^gamma ≤ (A:ℝ)^gamma :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) g.le
      exact (mul_le_of_le_one_left (by positivity) (show tailProb p q n ≤ 1 from
        measureReal_le_one)).trans (b.trans (le_add_of_nonneg_right (by positivity)))
    let k := n/16
    have r : M*(N+1)^2 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
      (by unfold A at a; nlinarith)
    have pk : 0 < k := lt_of_lt_of_le (by positivity) r
    obtain ⟨T,h,t,z⟩ := scale_pick m (by omega : 1 ≤ N+1) r
    have yk : 16*k ≤ n ∧ n ≤ 32*k := by unfold k at *; omega
    have f := tail_step v yk.1 pk (by omega : 1 ≤ T) t
    have e := gamma_bound (by decide : 1 ≤ 32) yk.2
    have w := gamma_bound (by omega : 1 ≤ 128*M) (by nlinarith : n ≤ 128*M*T^2)
    rw [gamma_square,Nat.cast_mul] at w
    have x := mul_le_mul_of_nonneg_left e (show 0 ≤ tailProb p q k from measureReal_nonneg)
    have b := mul_le_mul_of_nonneg_left w (show 0 ≤ (law p q).real (shallow T)ᶜ from
      measureReal_nonneg)
    push_cast at b x
    have p1 : tailProb p q k * (n:ℝ)^gamma ≤ 32*C := by linarith [ih k (by omega)]
    have p2 : (law p q).real (shallow T)ᶜ * (n:ℝ)^gamma ≤ 128*M*D := by
      linarith [mul_le_mul_of_nonneg_left (u T (by omega)) (Nat.cast_nonneg (α:=ℝ) M)]
    have e1 : 256*M*D ≤ C := le_add_of_nonneg_left (by positivity)
    linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ (n:ℝ)^gamma by positivity)]
#print axioms diameter_upper
end Corner

