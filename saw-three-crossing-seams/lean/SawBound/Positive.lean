import SawBound.Defs
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound
abbrev E := ℝ≥0∞

variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) := ι → E
def dot (u v : Vec ι) := ∑ i, u i * v i
def act (k : ι → Vec ι) (u : Vec ι) : Vec ι := fun j => ∑ i, u i * k i j

theorem dot_add (u v w : Vec ι) : dot u (v+w) = dot u v + dot u w := by
  simp [dot, mul_add, sum_add_distrib]

theorem add_dot (u v w : Vec ι) : dot (u+v) w = dot u w + dot v w := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_mono {u v p q : Vec ι} (hu : u ≤ v) (hp : p ≤ q) : dot u p ≤ dot v q :=
  sum_le_sum fun i _ => mul_le_mul' (hu i) (hp i)

theorem act_mono (k : ι → Vec ι) : Monotone (act k) :=
  fun _ _ h j => sum_le_sum fun i _ => mul_le_mul' (h i) le_rfl

theorem act_scale (k : ι → Vec ι) (t : E) (w : Vec ι) :
    act k (t • w) = t • act k w := by
  ext j
  simp [act, mul_sum, mul_assoc]

theorem dot_scale (t : E) (w r : Vec ι) : dot (t • w) r = t * dot w r := by
  simp [dot, mul_sum, mul_assoc]

theorem act_dot (k : ι → Vec ι) (u r : Vec ι) :
    dot (act k u) r = dot u (fun i => dot (k i) r) := by
  simp only [dot, act, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem dot_tsum {α : Type} (v : α → Vec ι) (u : Vec ι) :
    dot (fun i => ∑' a, v a i) u = ∑' a, dot (v a) u := by
  simp only [dot, ← ENNReal.tsum_mul_right]
  simpa only [tsum_fintype] using (tsum_comm (f := fun (i : ι) (a : α) => v a i * u i))

theorem tsum_dot {α : Type} (u : Vec ι) (v : α → Vec ι) :
    dot u (fun i => ∑' a, v a i) = ∑' a, dot u (v a) := by
  simp only [dot, ← ENNReal.tsum_mul_left]
  simpa only [tsum_fintype] using (tsum_comm (f := fun (i : ι) (a : α) => u i * v a i))

theorem subsolution (k : ι → Vec ι) (v w : Vec ι)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hf : ∀ i, w i ≠ ∞)
    (hs : ∀ i, w i < v i + act k w i) :
    w ≤ fun i => ∑' n : ℕ, ((act k)^[n] v) i := by
  let b : Vec ι := fun i => ∑' n : ℕ, ((act k)^[n] v) i
  have fix (i) : b i = v i + act k b i := by
    unfold b
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have e := dot_tsum (fun n : ℕ => (act k)^[n] v) (fun j => k j i)
    unfold dot at e
    change _ = v i + ∑ j, (∑' n : ℕ, (act k)^[n] v j) * k j i
    rw [e]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
    rfl
  intro j
  change w j ≤ b j
  by_contra! bad
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => b i / w i) ⟨j,mem_univ _⟩
  let t := b i / w i
  have lower : t • w ≤ b := fun a =>
    (ENNReal.le_div_iff_mul_le (.inl (hw a).ne') (.inl (hf a))).mp (hi a (mem_univ a))
  have lt : t < 1 := (hi j (mem_univ j)).trans_lt
    ((ENNReal.div_lt_iff (.inl (hw j).ne') (.inl (hf j))).mpr (by simpa using bad))
  have tp : 0 < t := ENNReal.div_pos (ne_of_gt (by rw [fix i]; exact (hv i).trans_le le_self_add)) (hf i)
  have contra : t * w i < b i := calc
    _ < t * (v i + act k w i) :=
      ENNReal.mul_lt_mul_right tp.ne' (lt.trans ENNReal.one_lt_top).ne (hs i)
    _ = t * v i + act k (t • w) i := by rw [act_scale, mul_add]; rfl
    _ ≤ v i + act k b i := add_le_add (by simpa using mul_le_mul' lt.le (le_refl (v i)))
      (act_mono k lower i)
    _ = _ := (fix i).symm
  exact (lt_irrefl t) ((ENNReal.lt_div_iff_mul_lt (.inl (hw i).ne') (.inl (hf i))).mpr contra)
end SawBound
