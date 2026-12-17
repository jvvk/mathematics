import Orbit84
import Sum84
import Act84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem fixPair_mul (g h : G n) (p : Sub n × Sub n) :
    fixPair (g*h) p = fixPair g (fixPair h p) := by
  simp [fixPair, act_mul]

theorem fixPair_one (p : Sub n × Sub n) : fixPair (1 : G n) p = p := by
  simp [fixPair]

theorem fp_inj (t : G n) (x y : Sub n × Sub n) :
    fixPair t x = fixPair t y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fixPair t⁻¹) h
    simp only [← fixPair_mul, inv_mul_cancel, fixPair_one] at this
    exact this
  · rintro rfl
    rfl

theorem burn {s : Finset (Sub n × Sub n)} (hs : s.Nonempty)
    (closed : ∀ p ∈ s, ∀ g : G n, fixPair g p ∈ s)
    (transitive : ∀ p ∈ s, ∀ q ∈ s, ∃ g : G n, fixPair g p = q)
    (hm : ∀ p ∈ s, corr p.1 p.2 = mass p.1 p.2) : Total s = fact n := by
  have key : ∀ p ∈ s, (s.card : ℚ) * mass p.1 p.2 = fact n := by
    intro p hp
    have hF : ∀ q ∈ s, (∑ g : G n, if fixPair g p = q then (1:ℚ) else 0)
        = mass p.1 p.2 := by
      intro q hq
      obtain ⟨t, ht⟩ := transitive q hq p hp
      show _ = ∑ g : G n, if fixPair g p = p then (1:ℚ) else 0
      refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
      intro x
      have h2 : fixPair t (fixPair x p) = p ↔ fixPair x p = q := by
        rw [← fp_inj t (fixPair x p) q, ht]
      show (if fixPair x p = q then (1:ℚ) else 0)
        = if fixPair (t*x) p = p then 1 else 0
      rw [fixPair_mul]
      exact if_congr h2.symm rfl rfl
    have h1 : fact n = ∑ q ∈ s, ∑ g : G n, if fixPair g p = q then (1:ℚ) else 0 := by
      calc fact n = ∑ g : G n, (1:ℚ) := by rw [← gcard]; simp
        _ = ∑ g : G n, ∑ q ∈ s, if fixPair g p = q then (1:ℚ) else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (closed p hp g)]
        _ = _ := Finset.sum_comm
    rw [h1, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
  have hc : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  apply mul_left_cancel₀ hc
  unfold Total
  rw [Finset.mul_sum]
  calc ∑ p ∈ s, (s.card : ℚ) * corr p.1 p.2 = ∑ p ∈ s, fact n :=
        Finset.sum_congr rfl fun p hp => by rw [hm p hp]; exact key p hp
    _ = s.card * fact n := by rw [Finset.sum_const, nsmul_eq_mul]

end Long
