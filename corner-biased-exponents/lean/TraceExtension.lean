import MacroscopicTrace
import FiniteWindow
open Set
open scoped NNReal
noncomputable section
namespace Corner.Duration
def capped (m : ℕ) (x : ℝ) := min (max x 0) (m:ℝ)
lemma capped_lip (m : ℕ) : LipschitzWith 1 (capped m) :=
  ((LipschitzWith.id (α:=ℝ)).max_const 0).min_const m
lemma capped_range (m : ℕ) (x : ℝ) : 0 ≤ capped m x ∧ capped m x ≤ m :=
  ⟨le_min (le_max_right ..) (by positivity),min_le_right ..⟩
lemma capped_at {i m : ℕ} (hi : i ≤ m) : capped m i = i := by
  rw [capped,max_eq_left (by positivity),min_eq_left (by exact_mod_cast hi)]
def sample (m : ℕ) (t : ℝ) := ⌊capped m (m*t)⌋₊
lemma sample_le (m : ℕ) (t : ℝ) : sample m t ≤ m := by
  have k := capped_range m (m*t)
  have l : (sample m t:ℝ) ≤ m := (Nat.floor_le k.1).trans k.2
  exact_mod_cast l
lemma extend_index {m : ℕ} (g : ℕ → ℤ)
    (w : ∀ i j, i ≤ j → j ≤ m → |g i-g j| ≤ (j:ℤ)-i) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ∀ i : ℕ, i ≤ m → f i = g i := by
  let a (x : ℝ) : ℝ := g ⌊x⌋₊
  let s : Set ℝ := {x | ∃ i : ℕ, i ≤ m ∧ (i:ℝ)=x}
  have e (i : ℕ) : a i = g i := by simp [a]
  have u (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      |(g i:ℝ)-g j| ≤ |(i:ℝ)-j| := by
    rcases le_total i j with k|k
    · rw [abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast k : (i:ℝ) ≤ j))]
      exact_mod_cast w i j k hj
    · rw [abs_sub_comm (g i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast k : (j:ℝ) ≤ i))]
      exact_mod_cast w j i k hi
  have l : LipschitzOnWith 1 a s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    simpa only [e,Real.dist_eq,NNReal.coe_one,one_mul] using u i j hi hj
  obtain ⟨f,k,h⟩ := l.extend_real
  exact ⟨f,k,fun i hi => (h (show (i:ℝ) ∈ s from ⟨i,hi,rfl⟩)).symm.trans (e i)⟩
lemma coordinate {n m K : ℕ} (hn : 0 < n) (hm : m ≤ K*n^2) (g : ℕ → ℤ)
    (u : ∀ i ≤ m, 0 ≤ g i ∧ g i ≤ (↑(K+4):ℤ)*n^2)
    (w : ∀ i j, i ≤ j → j ≤ m → |g i-g j| ≤ (j:ℤ)-i) :
    ∃ F ∈ boxPaths (K+4) K, F 0 = (g 0:ℝ)/n^2 ∧ F 1 = (g m:ℝ)/n^2 ∧
      ∀ t, |F t-(g (sample m t):ℝ)/n^2| ≤ 1/(n:ℝ)^2 := by
  obtain ⟨f,h,e⟩ := extend_index g w
  let B := ((K:ℝ)+4)*n^2
  let G (x : ℝ) := min (max (f x) 0) B
  have l : LipschitzWith 1 G := (h.max_const 0).min_const B
  have j (i : ℕ) (hi : i ≤ m) : G i = g i := by
    have t : (g i:ℝ) ≤ B := by unfold B; exact_mod_cast (u i hi).2
    unfold G
    rw [e i hi,max_eq_left (by exact_mod_cast (u i hi).1),min_eq_left t]
  let F (t : ℝ) := G (capped m (m*t)) / (n:ℝ)^2
  have b : 0 < (n:ℝ)^2 := by positivity
  refine ⟨F,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    refine ⟨div_nonneg (le_min (le_max_right ..) (by unfold B; positivity)) b.le,?_⟩
    exact (div_le_iff₀ b).mpr (min_le_right ..)
  · change LipschitzWith (K:ℝ≥0) F
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have t := (l.comp (capped_lip m)).dist_le_mul (m*x) (m*y)
    simp only [Real.dist_eq,Function.comp_apply,NNReal.coe_one,one_mul,
      ←mul_sub,abs_mul,Nat.abs_cast] at t
    unfold F
    rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos b,div_le_iff₀ b]
    have a : (m:ℝ) ≤ (K:ℝ)*n^2 := by exact_mod_cast hm
    simpa only [NNReal.coe_natCast,mul_assoc,mul_comm,mul_left_comm] using
      t.trans (mul_le_mul_of_nonneg_right a (abs_nonneg _))
  · have e0 : G 0 = g 0 := by simpa using j 0 (Nat.zero_le _)
    simp [F,capped,e0]
  · unfold F
    rw [mul_one,capped_at le_rfl,j m le_rfl]
  · intro t
    unfold F
    rw [←j _ (sample_le m t),←sub_div,abs_div,abs_of_pos b]
    refine div_le_div_of_nonneg_right ?_ b.le
    have k := l.dist_le_mul (capped m (m*t)) (sample m t)
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at k
    refine k.trans ?_
    unfold sample
    have r := Nat.floor_le (capped_range m (m*t)).1
    rw [abs_of_nonneg (sub_nonneg.mpr r)]
    linarith [Nat.lt_floor_add_one (capped m (m*t))]
#print axioms coordinate
end Corner.Duration

