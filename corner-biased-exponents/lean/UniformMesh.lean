import Truncation
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def loc (x z k : ℝ) := 1 - x - z*k
def lin (b c B C x z k : ℝ) :=
  k*(-10 + 15*x - 5*x^3)/60 - edgeError b c B C (loc x z k)
def rem (b c d B C D x z k : ℝ) :=
  k^2*(-5+15*x-10*x^3+z*k*(5-10*x^2)-5*x*z^2*k^2-z^3*k^3)/60 -
    k*edgeError b c B C (loc x z k) + innerError b c d B C D z (loc x z k)
def approx (x z u : ℝ) := overlap x / 60 + z*u / 24
lemma residual (b c d B C D x z k : ℝ) :
    conv b c d B C D z (loc x z k) - approx x z (b+c+(B+C)) =
    z*x*lin b c B C x z k + z^2*rem b c d B C D x z k := by
  rw [expansion]
  unfold approx lin rem overlap loc
  ring

def normErr (v : Fin 9 → ℝ) :=
  |lin (v 0) (v 1) (v 3) (v 4) (v 6) (v 7) (v 8)| +
  |rem (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)|
lemma norm_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ v : Fin 9 → ℝ, (∀ i, |v i| ≤ 100) → normErr v ≤ M := by
  have c : Continuous normErr := by
    unfold normErr lin rem loc edgeError innerError
    fun_prop
  let S := {v : Fin 9 → ℝ | ∀ i, v i ∈ Set.Icc (-100) 100}
  have comp : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨M,h⟩ := (comp.image c).bddAbove
  exact ⟨max M 1, le_max_right _ _,fun v hv =>
    (h ⟨v,fun i => abs_le.mp (hv i),rfl⟩).trans (le_max_left _ _)⟩

def Correct (M : ℝ) : Prop :=
  ∀ b c d B C D x z k : ℝ, |b| ≤ 100 → |c| ≤ 100 → |d| ≤ 100 →
    |B| ≤ 100 → |C| ≤ 100 → |D| ≤ 100 → 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 → |k| ≤ 3 →
    |conv b c d B C D z (loc x z k) - approx x z (b+c+(B+C))| ≤ M*z*(x+z)
theorem uniform : ∃ M : ℝ, 1 ≤ M ∧ Correct M := by
  obtain ⟨M,hM,h⟩ := norm_bound
  refine ⟨M,hM,?_⟩
  intro b c d B C D x z k hb hc hd hB hC hD x0 x1 z0 z1 hk
  let v : Fin 9 → ℝ := ![b,c,d,B,C,D,x,z,k]
  have h' : ∀ i, |v i| ≤ 100 := by
    intro i
    fin_cases i <;> simp [v,abs_of_nonneg x0,abs_of_nonneg z0] <;> linarith
  have e : |lin b c B C x z k| + |rem b c d B C D x z k| ≤ M := h v h'
  rw [residual]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul (z^2),abs_of_nonneg (mul_nonneg z0 x0),abs_of_nonneg (sq_nonneg z)]
  have l := le_trans (le_add_of_nonneg_right (abs_nonneg _)) e
  have r := le_trans (le_add_of_nonneg_left (abs_nonneg _)) e
  exact (add_le_add (mul_le_mul_of_nonneg_left l (mul_nonneg z0 x0))
    (mul_le_mul_of_nonneg_left r (sq_nonneg z))).trans_eq (by ring)
#print axioms uniform
end Corner.Mesh
