import KernelBounds
import ExcursionMass
open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1500000
variable {h : ℕ} {p q : ℝ}
def rayFactor (p : ℝ) (h : ℕ) := 2*(1 - upProb p h)
def eta (p : ℝ) (h : ℕ) :=
  rayFactor p h * ((h:ℝ) / resistance p h) * ((h:ℝ) / resistance p (h+1)) * weight p h
lemma eta_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    eta p h = (h:ℝ)^2*excursionMass p h / flux p * weight p h := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_pos hp (show 0 < (h:ℤ)+1 by omega)
  have e := flux_pos hp
  have t := (resistance_diff p h).1
  unfold eta rayFactor excursionMass
  rw [←t]
  field_simp
lemma factor_bound (hh : 4 ≤ h) {y : ℝ} (hy : |y-h| ≤ 2) :
    |(h:ℝ)/y| ≤ 2 ∧ |(h:ℝ)/y-1| ≤ 4 * mesh h := by
  have a : (4:ℝ) ≤ h := by exact_mod_cast hh
  have g := (abs_le.mp hy).1
  have b : 0 < y := by linarith
  have c : 0 < (h:ℝ) := by linarith
  constructor
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ b]; linarith
  · rw [div_sub_one b.ne',abs_div,abs_of_pos b,abs_sub_comm,div_le_iff₀ b,mesh,
      ←mul_div_assoc,div_mul_eq_mul_div]
    exact hy.trans ((le_div_iff₀ c).mpr (by linarith))
lemma ray_bound (hp : 0 < p ∧ p < 1) (h : ℕ) : |rayFactor p h| ≤ 2 := by
  unfold rayFactor upProb; rw [abs_le]; split <;> constructor <;> linarith
lemma grow {a b u v z : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ 2) (he : |a-v| ≤ z)
    (hd : |b-1| ≤ 4*mesh h) : |a*b| ≤ u*2 ∧ |a*b-v| ≤ u*(4*mesh h)+z := by
  have hu := (abs_nonneg a).trans ha
  constructor
  · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hu
  · rw [show a*b-v=a*(b-1)+(a-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul ha hd (abs_nonneg _) hu) he
lemma eta_bounds (hp : 0 < p ∧ p < 1) (hh : 4 ≤ h) :
    |eta p h| ≤ 16 ∧ |eta p h-rayFactor p h| ≤ 56*mesh h := by
  have e := res_err hp h
  have f := res_err hp (h+1)
  push_cast at e f
  have x := factor_bound hh (e.trans (by norm_num : (1:ℝ) ≤ 2))
  have y := factor_bound (y:=resistance p (h+1)) hh (by
    rw [abs_le] at f ⊢; constructor <;> linarith)
  have z := factor_bound hh (corr_bound hp (show 0 < h by omega))
  have i := grow (h:=h) (ray_bound hp h) x.1
    (show |rayFactor p h-rayFactor p h| ≤ 0 by simp) x.2
  have j := grow i.1 y.1 i.2 y.2
  have k := grow j.1 z.1 j.2 z.2
  exact ⟨k.1.trans_eq (by norm_num),k.2.trans_eq (by ring)⟩

abbrev Phase := Bool × Bool
def phase (p : Bias) (i : Bool) := if i then 1-p.val else p.val
lemma phase_ok (p : Bias) (i : Bool) : 0 < phase p i ∧ phase p i < 1 := by
  have := p.property
  unfold phase; split
  · have a := p.property.1; have b := p.property.2; constructor <;> linarith
  · exact p.property
def phaseFactor (p q : Bias) (a : Phase) (h : ℕ) :=
  rayFactor (phase p a.1) h * rayFactor (phase q a.2) h
def phaseMass (p q : Bias) (a : Phase) (h : ℕ) :=
  eta (phase p a.1) h * eta (phase q a.2) h
theorem factor_sum (p q : Bias) (h : ℕ) : ∑ a : Phase, phaseFactor p q a h = 4 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,phaseFactor,rayFactor,upProb,phase,
    ite_true,Bool.false_eq_true,ite_false]
  split <;> ring
lemma mass_bounds (p q : Bias) (a : Phase) (hh : 4 ≤ h) :
    |phaseMass p q a h| ≤ 256 ∧ |phaseMass p q a h-phaseFactor p q a h| ≤ 1008*mesh h := by
  obtain ⟨x,e⟩ := eta_bounds (phase_ok p a.1) hh
  obtain ⟨y,f⟩ := eta_bounds (phase_ok q a.2) hh
  have k := ray_bound (phase_ok q a.2) h
  unfold phaseMass phaseFactor
  constructor
  · rw [abs_mul]
    exact (mul_le_mul x y (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul x f (abs_nonneg _) (by norm_num))
      (mul_le_mul e k (abs_nonneg _) ((abs_nonneg _).trans e))).trans_eq (by ring)
#print axioms mass_bounds
end Corner.Mesh
