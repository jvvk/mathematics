import ParitySum
import Conductance
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1400000
variable {p : ℝ} {h r : ℕ}
def mid (p : ℝ) (h : ℕ) :=
  2*resistance p h*resistance p (h+1)/(resistance p h+resistance p (h+1))
def correction (p : ℝ) (h : ℕ) := mid p h - h
def weight (p : ℝ) (h : ℕ) := (h:ℝ)/mid p h

lemma res_err (hp : 0 < p ∧ p < 1) (j : ℤ) : |resistance p j-j| ≤ 1 := by
  unfold resistance; rw [abs_le]; split <;> constructor <;> linarith
lemma mid_range (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    0 < mid p h ∧ resistance p h ≤ mid p h ∧ mid p h ≤ resistance p (h+1) := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_inc hp (show (h:ℤ) < h+1 by omega)
  have e := a.trans b
  unfold mid
  refine ⟨by positivity,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
lemma corr_bound (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    |correction p h| ≤ 2 := by
  have ⟨_,a,b⟩ := mid_range hp hh
  have c := (abs_le.mp (res_err hp h)).1
  have d := (abs_le.mp (res_err hp (h+1))).2
  push_cast at c d
  rw [correction,abs_le]; constructor <;> linarith
def visitShape (p : ℝ) (h i : ℕ) :=
  mesh h ^ 2 * resistance p i * (mid p h - resistance p i)
def crossShape (p : ℝ) (h i : ℕ) :=
  let x := resistance p i
  let l := 1-upProb p i
  mesh h ^ 2 * ((x+l)*(mid p h-x-l)+l^2)
lemma profile_form (h : ℕ) (hh : 0 < h) (u a e : ℝ) (i : ℕ) :
    mesh h ^ 2 * (((i:ℝ)+a)*((h:ℝ)+u-((i:ℝ)+a))+e) =
    Q a (u-a) (a*(u-a)+e) (mesh h) (mesh h*i) := by
  unfold mesh Q; field_simp; ring

lemma shape_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) (X : ℕ → ℝ)
    (l e : ℝ) (hl : |l| ≤ 1) (he : |e| ≤ 1)
    (t : ∀ i : ℕ, i%2=r → X i =
      mesh h ^ 2 * ((resistance p i+l)*(mid p h-resistance p i-l)+e)) :
    Profile h r (correction p h) X := by
  let a := resistance p r - r + l
  let u := correction p h
  have hb : |a| ≤ 2 := by
    have m := res_err hp r; push_cast at m
    exact (abs_add_le _ _).trans (by linarith)
  have hc : |u-a| ≤ 4 := (abs_sub _ _).trans ((add_le_add (corr_bound hp hh) hb).trans (by norm_num))
  have hd : |a*(u-a)+e| ≤ 30 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hb hc (abs_nonneg _) (by norm_num)]
  refine ⟨a,u-a,_,hb.trans (by norm_num),hc.trans (by norm_num),hd,by unfold u; ring,?_⟩
  intro i _ hi
  have rel : resistance p i+l = (i:ℝ)+a := by
    have eq : (i:ℤ)%2=(r:ℤ)%2 := by omega
    unfold a resistance; rw [eq]; push_cast; ring
  rw [t _ hi,show mid p h-resistance p i-l = (h:ℝ)+u-(resistance p i+l) by
    unfold u correction; ring,rel,profile_form h hh]
lemma visit_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) :
    Profile h r (correction p h) (visitShape p h) := by
  apply shape_profile hp hh r _ 0 0 (by norm_num) (by norm_num)
  intro i _
  simp [visitShape,mul_assoc]
lemma cross_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) :
    Profile h r (correction p h) (crossShape p h) := by
  have b : |1-upProb p r| ≤ 1 := by
    unfold upProb; rw [abs_le]; split <;> constructor <;> linarith
  apply shape_profile hp hh r _ _ ((1-upProb p r)^2) b
    (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) b)
  intro i hi
  have eq : (i:ℤ)%2=(r:ℤ)%2 := by omega
  simp only [crossShape,upProb,eq]
#print axioms visit_profile
#print axioms cross_profile
end Corner.Mesh
