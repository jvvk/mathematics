import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Labelled independent angles, circular shoelace area and the small cases. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ngon
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {m : ℕ}

def turn : ℝ := 2 * π
theorem turn_pos : 0 < turn := by unfold turn; positivity

def uniform : Measure ℝ := (ENNReal.ofReal turn)⁻¹ • volume.restrict (Ico 0 turn)
instance : IsProbabilityMeasure uniform := by
  have h := turn_pos
  constructor
  simp [uniform, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]

def iid (n : ℕ) : Measure (Vec n) := Measure.pi (fun _ => uniform)
instance (n : ℕ) : IsProbabilityMeasure (iid n) := by unfold iid; infer_instance

/-- Counterclockwise angular displacement, for inputs in [0,2π). -/
def rel (a b : ℝ) : ℝ := if b < a then b - a + turn else b - a

def rest (θ : Vec (m + 1)) : Vec m := fun i => rel (θ 0) (θ i.succ)
def ordered (x : Vec m) : Vec m := x ∘ Tuple.sort x
def path (x : Vec m) : Vec (m + 1) := Fin.cons 0 x
def finish (x : Vec m) : ℝ := path x (Fin.last m)
def diff (x : Vec m) : Vec m := fun i => x i - path x i.castSucc
def gaps (θ : Vec (m + 1)) := diff (ordered (rest θ))
def slack (x : Vec m) : ℝ := turn - ∑ i, x i
def score (x : Vec m) : ℝ := (∑ i, sin (x i)) + sin (slack x)

def point (a : ℝ) : ℝ × ℝ := (cos a, sin a)
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
/-- Vertices in circular order beginning at label zero. -/
def polygon (θ : Vec (m + 1)) (i : Fin (m + 1)) :=
  point (θ 0 + path (ordered (rest θ)) i)

def shoelace (v : Fin (m + 1) → ℝ × ℝ) : ℝ :=
  |(∑ i : Fin m, det (v i.castSucc) (v i.succ)) + det (v (Fin.last m)) (v 0)| / 2

def area (θ : Vec (m + 1)) := shoelace (polygon θ)
def p : ℕ → ℝ
  | 0 => 0
  | m+1 => (iid (m+1) {θ | π / 2 < area θ}).toReal

theorem point_rel (a b : ℝ) : point (a + rel a b) = point b := by
  unfold rel
  split
  · rw [show a + (b - a + turn) = b + 2*π by unfold turn; ring]
    simp [point]
  · rw [show a + (b - a) = b by ring]

theorem polygon_labels (θ : Vec (m + 1)) :
    polygon θ 0 = point (θ 0) ∧
    ∀ i : Fin m, polygon θ i.succ = point (θ ((Tuple.sort (rest θ) i).succ)) := by
  simp [polygon, path, ordered, rest, point_rel]

theorem telescope (f : Vec (m + 1)) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]

theorem sum_diff (x : Vec m) : ∑ i, diff x i = finish x := by
  simpa [diff, finish, path] using telescope (path x)

theorem det_point (a b : ℝ) : det (point a) (point b) = sin (b - a) := by
  simp only [det, point, sin_sub]; ring

theorem area_abs (θ : Vec (m + 1)) : area θ = |score (gaps θ)| / 2 := by
  unfold area shoelace polygon score slack gaps
  rw [sum_diff]
  simp only [det_point, add_sub_add_left_eq_sub, path, Fin.cons_succ, Fin.cons_zero,
    diff, finish, turn, sin_two_pi_sub, zero_sub, sin_neg]

def cube (m : ℕ) : Set (Vec m) := univ.pi fun _ => Ico 0 turn
def chamber (m : ℕ) : Set (Vec m) := {x | x ∈ cube m ∧ Monotone x}
def simplex (m : ℕ) : Set (Vec m) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < turn}

theorem rel_mem {a b : ℝ} (ha : a ∈ Ico 0 turn) (hb : b ∈ Ico 0 turn) :
    rel a b ∈ Ico 0 turn := by
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  unfold rel; split <;> constructor <;> linarith

theorem ordered_mem {θ : Vec (m + 1)} (h : θ ∈ cube (m + 1)) :
    ordered (rest θ) ∈ chamber m :=
  ⟨fun _ _ => rel_mem (h _ trivial) (h _ trivial), Tuple.monotone_sort _⟩

theorem chamber_iff (x : Vec m) : x ∈ chamber m ↔ diff x ∈ simplex m := by
  have e : (∀ i, 0 ≤ diff x i) ↔ Monotone (path x) := by
    rw [Fin.monotone_iff_le_succ]; simp [diff, path]
  change _ ↔ (∀ i, 0 ≤ diff x i) ∧ ∑ i, diff x i < turn
  rw [e, sum_diff]
  have h0 : path x 0 = 0 := Fin.cons_zero ..
  have hs (i : Fin m) : path x i.succ = x i := Fin.cons_succ ..
  constructor
  · rintro ⟨hc,hm⟩
    constructor
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        rw [h0]
        cases j using Fin.cases with
        | zero => exact h0.ge
        | succ j => rw [hs]; exact (hc j trivial).1
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (not_le.mpr (Fin.succ_pos _))
        | succ j => rw [hs, hs]; exact hm (Fin.succ_le_succ_iff.mp hij)
    · unfold finish
      generalize Fin.last m = k
      cases k using Fin.cases with
      | zero => rw [h0]; exact turn_pos
      | succ j => rw [hs]; exact (hc j trivial).2
  · rintro ⟨hm,hl⟩
    constructor
    · intro i _
      rw [← hs]
      exact ⟨h0 ▸ hm (Fin.zero_le i.succ), (hm (Fin.le_last _)).trans_lt hl⟩
    · intro i j hij
      rw [← hs, ← hs]; exact hm (Fin.succ_le_succ_iff.mpr hij)

private theorem sin_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ turn) :
    sin (a+b) ≤ sin a + sin b := by
  unfold turn at hs
  have e : sin a + sin b - sin (a+b) =
      4 * sin (a/2) * sin (b/2) * sin ((a+b)/2) := by
    rw [sin_add_sin, show sin (a+b) = 2 * sin ((a+b)/2) * cos ((a+b)/2) by
      convert sin_two_mul ((a+b)/2) using 2; ring]
    have h := Real.cos_sub_cos ((a-b)/2) ((a+b)/2)
    rw [show ((a-b)/2 + (a+b)/2)/2 = a/2 by ring,
        show ((a-b)/2 - (a+b)/2)/2 = -(b/2) by ring, sin_neg] at h
    linear_combination 2 * sin ((a+b)/2) * h
  rw [← sub_nonneg, e]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem score_nonneg {x : Vec m} (hx : x ∈ simplex m) : 0 ≤ score x := by
  have aux (s : Finset (Fin m)) : sin (∑ i ∈ s, x i) ≤ ∑ i ∈ s, sin (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      have le : ∑ i ∈ insert a s, x i ≤ turn :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hx.1 i)).trans hx.2.le
      rw [Finset.sum_insert h] at le
      rw [Finset.sum_insert h, Finset.sum_insert h]
      exact (sin_subadd (hx.1 a) (Finset.sum_nonneg fun i _ => hx.1 i) le).trans
        (add_le_add le_rfl ih)
  unfold score slack turn
  rw [sin_two_pi_sub]; linarith [aux Finset.univ]

theorem area_gaps {θ : Vec (m + 1)} (h : θ ∈ cube (m + 1)) :
    area θ = (1/2) * ((∑ i, sin (gaps θ i)) + sin (turn - ∑ i, gaps θ i)) := by
  have hg : gaps θ ∈ simplex m := (chamber_iff _).mp (ordered_mem h)
  rw [area_abs, abs_of_nonneg (score_nonneg hg)]
  unfold score slack; ring

theorem small (m : ℕ) (hm : m ≤ 2) : p (m + 1) = 0 := by
  have empty : {θ : Vec (m+1) | π / 2 < area θ} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro θ
    change ¬ π / 2 < area θ
    rw [area_abs]
    have h (x : Vec m) : |score x| ≤ (m:ℝ) + 1 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sin_le_one _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => abs_sin_le_one (x i))
    have : (m:ℝ) ≤ 2 := by exact_mod_cast hm
    linarith [h (gaps θ), pi_gt_three]
  simp [p, empty]

theorem p_one : p 1 = 0 := small 0 (by norm_num)
theorem p_two : p 2 = 0 := small 1 (by norm_num)
theorem p_three : p 3 = 0 := small 2 (by norm_num)

end Ngon
