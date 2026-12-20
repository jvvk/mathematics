import Strips
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def shallow (T : ℕ) := ⋃ i ∈ Finset.range (T+1), atHeight origin i
lemma trapped_bundle {w : Pattern} {d a c h : ℤ} {b : Bool} {T : ℕ} {B : ℝ}
    (s : d = 1 ∨ d = -1) (p : Exc (walk w d b) a c h)
    (u : h ≤ T) (k : 1 ≤ B) (x : ℤ) (t j : ℕ) (l : a < x) (r : x+2*t*j < c) :
    w ∈ bundle b x t (squared B T) j := by
  induction j generalizing x with
  | zero => exact mem_univ _
  | succ j ih =>
    rw [Nat.cast_succ,mul_add,mul_one] at r
    have v : 0 ≤ (2:ℤ)*t*j := by positivity
    rw [bundle]
    refine ⟨?_,ih _ (by omega) (by omega)⟩
    have m := p.2.2.1 x l (by omega)
    have n := p.2.2.1 (x+2*t) (by omega) (by omega)
    have e : |altitude w b (x+2*t) - altitude w b x| ≤ (T:ℤ) := by
      rw [abs_le]
      rcases s with rfl|rfl <;> unfold walk at m n <;> omega
    have y : |(altitude w b (x+2*t):ℝ) - altitude w b x| ≤ T := by exact_mod_cast e
    simp only [narrow,mem_ofPred_eq,zero_add,squared]
    apply sq_le_sq.mpr
    exact y.trans (le_abs.mpr (Or.inl (le_mul_of_one_le_left (by positivity) (by linarith))))
def base (k : ℕ) (z : Bool) : ℤ := if z then 2*k else -4*k
lemma trapped {k t j T : ℕ} {B : ℝ} (pk : 0 < k) (r : t*j ≤ k) (g : 1 ≤ B) :
    long origin (16*k) ∩ shallow T ⊆
      ⋃ z : Bool × Bool, long origin k ∩ bundle z.1 (base k z.2) t (squared B T) j := by
  rintro w ⟨a,m⟩
  obtain ⟨i,h,v⟩ := mem_iUnion₂.mp m
  obtain ⟨s,e,f,y⟩ := v
  have l := loop_eq.mpr e
  have q := (l.long_iff f _).mp a
  have u : w ∈ long origin k := (l.long_iff f k).mpr (by omega)
  have p := l.pair f
  have hi := Finset.mem_range.mp h
  unfold diam at q
  obtain ⟨b,d⟩ : ∃ b, 16*(k:ℤ)+1 < f.hi b - f.lo b := by
    by_cases i : 16*(k:ℤ)+1 < f.hi true - f.lo true
    · exact ⟨true,i⟩
    · exact ⟨false,by omega⟩
  have e0 := f.inside origin ((l.mem _).mpr (self _ _)) b
  have z : (view b origin).1 = 0 := by cases b <;> rfl
  have r' : (t:ℤ)*j ≤ k := by exact_mod_cast r
  by_cases hr : 4*(k:ℤ) < f.hi b
  · refine mem_iUnion.mpr ⟨(b,true),u,trapped_bundle p.1 (p.2.2.2 b) (by omega) g _ t j ?_ ?_⟩
    all_goals simp only [base,ite_true,mul_assoc]; omega
  · refine mem_iUnion.mpr ⟨(b,false),u,trapped_bundle p.1 (p.2.2.2 b) (by omega) g _ t j ?_ ?_⟩
    all_goals simp only [base,Bool.false_eq_true,ite_false,mul_assoc]; omega
#print axioms trapped
end Corner.Bands

