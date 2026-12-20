import Landings
open MeasureTheory Set
noncomputable section
namespace Corner.Bands
open Duration
def span (K M : ℕ) := 2*(K+8)*M
def net (A : ℕ) := Finset.Icc (-(A:ℤ)) (A:ℤ)
lemma net_card (A : ℕ) : (net A).card = 2*A+1 := by rw [net,Int.card_Icc]; omega
lemma net_choice (A : ℕ) {x : ℝ} (h : |x| ≤ A) :
    ∃ z ∈ net A, |x-z| ≤ 1 := by
  refine ⟨⌊x⌋,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · apply Int.le_floor.mpr; rw [Int.cast_neg,Int.cast_natCast]; exact (abs_le.mp h).1
  · exact Int.floor_le_floor (abs_le.mp h).2 |>.trans (by simp)
  · exact abs_le.mpr ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
lemma base_net {n M t J K : ℕ} (r : (n:ℝ)^2=4*M*t^2*(16:ℝ)^J)
    {x : ℝ} (h : |x| ≤ K+8) :
    ∃ z ∈ net (span K M * 16^J), |x*n^2/2-↑(z*(t:ℤ)^2)| ≤ (t:ℝ)^2 := by
  let y := x*2*M*(16:ℝ)^J
  have a : |y| ≤ (↑(span K M * 16^J):ℝ) := by
    unfold y span
    push_cast
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Nat.abs_cast,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 16^J)]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (M:ℝ)*16^J by positivity)]
  obtain ⟨z,u,v⟩ := net_choice _ a
  refine ⟨z,u,?_⟩
  rw [r,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    show x*(4*(M:ℝ)*t^2*16^J)/2-z*(t:ℝ)^2=(y-z)*t^2 by unfold y; ring,
    abs_mul,abs_of_nonneg (sq_nonneg (t:ℝ))]
  exact mul_le_of_le_one_left (sq_nonneg _) v
def reduceSlope (k : ℤ) := if 64 ≤ |k| then k else 0
lemma slope_sep (k : ℤ) : reduceSlope k=0 ∨ 64 ≤ |reduceSlope k| := by
  unfold reduceSlope; split <;> simp_all
lemma choose_slope (M : ℕ) {v : ℝ} (h : |v| ≤ 1) :
    ∃ z ∈ net M, |v*M-reduceSlope z| ≤ (slack (reduceSlope z):ℝ) := by
  obtain ⟨z,u,t⟩ := net_choice M (x:=v*M)
    (by rw [abs_mul,Nat.abs_cast]; exact mul_le_of_le_one_left (by positivity) h)
  refine ⟨z,u,?_⟩
  by_cases k : 64 ≤ |z|
  · simpa [reduceSlope,k,slack,show z≠0 by intro f; simp [f] at k] using t
  · have lt : |(z:ℝ)| ≤ 63 := by
      exact_mod_cast (show |z| ≤ 63 by omega)
    rw [show reduceSlope z=0 by simp [reduceSlope,k]]
    norm_num only [slack,ite_true,Int.cast_zero,sub_zero,Int.cast_ofNat]
    rw [abs_le] at lt t ⊢; constructor <;> linarith
#print axioms choose_slope
end Corner.Bands

