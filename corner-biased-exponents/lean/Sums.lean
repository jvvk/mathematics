import Mixture
noncomputable section
namespace Corner
open Finset Filter
set_option maxHeartbeats 1000000
def moment (w : ℕ → ℝ) (j n : ℕ) := ∑ i ∈ range n, ((i:ℝ)/n)^j*w i
def running (w : ℕ → ℝ) (n : ℕ) : Four :=
  ⟨4 - ∑ i ∈ range n, w i, moment w 2 n,moment w 3 n,moment w 5 n⟩
def massSum (w : ℕ → ℝ) (n : ℕ) := (running w n).K
def budget (w : ℕ → ℝ) (n : ℕ) := 1 + ∑ i ∈ range n,(i:ℝ)*w i
def defect (w : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)^2*w n-4/15*n*massSum w n
structure Rec (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  bound : ∀ n, ∑ i ∈ range n, w i ≤ 4
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |defect w n| ≤ C*(massSum w n + budget w n/n)

variable {w : ℕ → ℝ}
lemma ratio01 {n i : ℕ} (hi : i ∈ range n) : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := by
  have a := mem_range.mp hi
  have : (i:ℝ) < n := by exact_mod_cast a
  exact ⟨by positivity,(div_le_one (by linarith : 0 < (n:ℝ))).mpr this.le⟩
lemma mom_bds (h : Rec w) (j n : ℕ) : 0 ≤ moment w j n ∧ moment w j n ≤ 4 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (h.pos i)
  · exact le_trans (sum_le_sum fun i hi => mul_le_of_le_one_left (h.pos i)
      (pow_le_one₀ (ratio01 hi).1 (ratio01 hi).2)) (h.bound n)
lemma running_bound (h : Rec w) (n : ℕ) :
    smallVec (running w n) (massSum w n) ∧ 0 ≤ massSum w n ∧ massSum w n ≤ 28 := by
  obtain ⟨p2,b2⟩ := mom_bds h 2 n
  obtain ⟨p3,b3⟩ := mom_bds h 3 n
  obtain ⟨p5,b5⟩ := mom_bds h 5 n
  have m (j k : ℕ) (e : j ≤ k) : moment w k n ≤ moment w j n :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (ratio01 hi).1 (ratio01 hi).2 e) (h.pos i)
  have t : 0 ≤ 4*moment w 2 n -5*moment w 3 n + moment w 5 n := by
    unfold moment
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_nonneg fun i hi => ?_
    let x := (i:ℝ)/n
    have a : 0 ≤ (1-x)*(4-x-x^2) := by
      have p : 0 ≤ x := (ratio01 hi).1
      have q : x ≤ 1 := (ratio01 hi).2
      exact mul_nonneg (by linarith) (by nlinarith)
    convert mul_nonneg (mul_nonneg (sq_nonneg x) a) (h.pos i) using 1
    dsimp [x]; ring
  have l := m 2 3 (by decide)
  have r := m 3 5 (by decide)
  have b := h.bound n
  have p := sum_nonneg (s:=range n) (fun i _ => h.pos i)
  unfold smallVec massSum Four.K running
  simp only [abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg p2,abs_of_nonneg p3,abs_of_nonneg p5]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
lemma moment_step (n j : ℕ) (hn : 0 < n) (w : ℕ → ℝ) :
    moment w j (n+1) = ((n:ℝ)/(n+1:ℝ))^j*(moment w j n+w n) := by
  unfold moment
  rw [sum_range_succ,Nat.cast_succ,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,←mul_pow]
  congr 2
  field_simp
lemma budget_bound (h : Rec w) (n : ℕ) (hn : 0 < n) : budget w n/n ≤ 5 := by
  rw [div_le_iff₀ (by positivity)]
  have a : ∑ i ∈ range n, (i:ℝ)*w i ≤ (n:ℝ)* ∑ i ∈ range n, w i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (h.pos _)
    exact_mod_cast (mem_range.mp hi).le
  unfold budget
  have t : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [h.bound n]

def overlap (x : ℝ) := 1-5*x^2+5*x^3-x^5
lemma complement_sum (w : ℕ → ℝ) (n : ℕ) :
    massSum w n = 4-∑ i ∈ range n, overlap (i/n:ℝ)*w i := by
  unfold massSum running Four.K moment overlap
  dsimp
  simp only [sub_mul,add_mul,one_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring
end Corner

