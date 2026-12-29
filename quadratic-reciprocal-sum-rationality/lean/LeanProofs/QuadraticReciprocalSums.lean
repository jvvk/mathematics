import LeanProofs.QuadraticReciprocalSums.Square

/-!
# When is `∑_{n ≥ 0} 1 / (a n ^ 2 + b n + c)` rational? (MathOverflow 498167): proved cases

Definitions of the cited theorems and the statements are in `LeanProofs.QuadraticReciprocalSums.Challenge`,
which imports only Mathlib. Cited theorems are explicit hypotheses, never axioms.

* `telescoping_rat`: `D = k ^ 2 a ^ 2`, `k ≥ 1`: the sum is rational (explicitly, `telescoping_eq`).
* `bilateral_rat`: the cotangent identity (1) for rational `u` and irrational or imaginary quadratic `d`.
* `pi_exp_algebraicIndependent`, `pi_transcendental_over_algebraic_exp`, `bilateral_transcendental`:
  the independence step under Schanuel.
* `headline_A` (Schanuel), `headline_B` (Nesterenko), `headline_C` (Lindemann): `a ∣ b` and `D > 0` not a square,
  `D < 0`, `D = 0` respectively give a transcendental sum.
* `headline_square` (Adhikari–Saradha–Shorey–Tijdeman criterion): `D > 0` a square, not `k ^ 2 a ^ 2`, gives a
  transcendental sum.

-/

namespace QuadraticReciprocalSums

/-! ### The statements of `Challenge` -/

theorem telescopingStatement_holds : TelescopingStatement := fun a b c ha hne k hk hD =>
  telescoping_rat a b c ha hne k hk hD

theorem bilateralStatement_holds : BilateralStatement := fun u r d hd hr =>
  bilateral_rat u r d hd hr

theorem independenceStatement_holds : IndependenceStatement := fun hS d hd hdq =>
  ⟨pi_exp_algebraicIndependent hS d hd hdq, pi_transcendental_over_algebraic_exp hS d hd hdq⟩

theorem bilateralTranscendentalStatement_holds : BilateralTranscendentalStatement :=
  fun hS u r d hd hr => bilateral_transcendental hS u r d hd hr

theorem headlineAStatement_holds : HeadlineAStatement := headline_A

theorem headlineBStatement_holds : HeadlineBStatement := headline_B

theorem headlineCStatement_holds : HeadlineCStatement := headline_C

theorem squareStatement_holds : SquareStatement := headline_square

end QuadraticReciprocalSums
