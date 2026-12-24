import SawBound.StripFacts
import SawBound.Transpose
import SawBound.Reflection
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

theorem clean_turn {l r : Side} {d : ℕ} (hd : 1 ≤ d) {b : Block l r d}
    (h : clean b) : clean (turnBlock hd b) := by
  intro i hi hid
  have he := b.property.2.1
  have hp : pad (r.map swapPort) = pad r := by cases r <;> rfl
  have ht := turn_rows b.property.1 (j := pad (r.map swapPort)+i) (k := pad l+(d-i))
    (by omega) (by omega) (by omega)
  unfold single
  rw [turnBlock,← rows_length,ht,List.length_map,List.length_reverse,rows_length]
  exact h (d-i) (by omega) (by omega)

theorem suffix_eq (x : E) {d : ℕ} (hd : 1 ≤ d) (p : Port) :
    suffixMass x d p = F x d (swapPort p) := by
  let g : {b : Block (some p) none d // clean b} ≃
          {b : Block none (some (swapPort p)) d // clean b} :=
    { toFun := fun b => ⟨turnBlock hd b.val,clean_turn hd b.property⟩
      invFun := fun b => ⟨turnBlock hd b.val,clean_turn hd b.property⟩
      left_inv := fun b => Subtype.ext (Subtype.ext (turn_sq b.val.property.1))
      right_inv := fun b => Subtype.ext (Subtype.ext (turn_sq b.val.property.1)) }
  unfold suffixMass F free weigh
  rw [← g.tsum_eq]
  apply tsum_congr
  intro b
  change x ^ cost b.val = x ^ cost (turnBlock hd b.val)
  have hl : (turn b.val.val).length = b.val.val.length := by
    obtain ⟨u,e⟩ := starts_E b.val.property.1
    rw [e]
    simp [turn]
  simp [cost,turnBlock,hl,swapPort]

open Pack
theorem inner_scaled {a b c : ℕ} (ha : Small a) (hb : Small b) (hr : Reversed b c) :
    scaled (inner a b) = dot (trial (entry a)) (paired (fun g => unit (entry c g))) := by
  rw [inner_eq ha hb hr,trial,pairing,two_mul,two_mul]
  have m (g : Gap) : unit (entry a g * entry c g.swap) * unit 1 =
      unit (entry a g) * unit (entry c g.swap) := scaled_mul _ _
  simp only [scaled,unit_add,unit_sum,add_mul,sum_mul,m]

theorem ComputedFacts.pair_bounds (h : ComputedFacts) {j k : ℕ} {w : Vec Port}
    (hj : j ∈ range 22) (hw : Bounds (vec j) w) (hk : k ∈ Ico 1 18) :
    scaled (inner (vec j).lo (revF k).lo) ≤ dot w (suffixMass X k) ∧
    dot w (suffixMass X k) ≤ scaled (inner (vec j).hi (revF k).hi) := by
  obtain ⟨_,_,_,_,_,hr,_⟩ := widths_ok k hk
  obtain ⟨e,f⟩ := reversedF k hk
  obtain ⟨a,b⟩ := ok_small (vec_ok j hj)
  obtain ⟨c,d⟩ := ok_small hr
  rw [inner_scaled a c e,inner_scaled b d f]
  constructor
  · refine dot_mono (fun p => (hw p).1) (fun p => ?_)
    rw [suffix_eq X (mem_Ico.mp hk).1]
    exact (h.freeF hk (swapPort p)).1
  · refine dot_mono (fun p => (hw p).2) (fun p => ?_)
    rw [suffix_eq X (mem_Ico.mp hk).1]
    exact (h.freeF hk (swapPort p)).2

theorem ComputedFacts.rounded (h : ComputedFacts) {j k : ℕ} {w : Vec Port}
    (hj : j ∈ range 22) (hw : Bounds (vec j) w) (hk : k ∈ Ico 1 18) :
    Scalar (coeff j k) (dot w (suffixMass X k)) := by
  have scale (a : ℕ) : scaled (a*S) = unit a := by rw [mul_comm,scaleS]
  obtain ⟨a,b⟩ := h.pair_bounds hj hw hk
  have lo := scaled_mono (integer_rounding (inner (vec j).lo (revF k).lo) S (by decide)).1
  have hi := scaled_mono (integer_rounding (inner (vec j).hi (revF k).hi) S (by decide)).2
  rw [scale] at lo hi
  exact ⟨lo.trans a,b.trans hi⟩

theorem ComputedFacts.pay (h : ComputedFacts) {j d l r : ℕ} {w : Vec Port}
    (hj : j ∈ range 22) (hw : Bounds (vec j) w) (hd : d ≤ 17)
    (hl : l*S ≤ payLo j d) (hr : payHi j d ≤ r*S) :
    unit l ≤ dot w (R X d) ∧ dot w (R X d) ≤ unit r := by
  have e : dot w (R X d) = ∑ n ∈ range d, dot w (suffixMass X (n+18-d)) := by
    simp only [R,dot,mul_sum]
    rw [sum_comm]
  have sc (f : ℕ → ℕ) : scaled (∑ n ∈ range d, f n) = ∑ n ∈ range d, scaled (f n) := by
    simp only [scaled,unit_sum,sum_mul]
  have m (n : ℕ) (hn : n ∈ range d) : n+18-d ∈ Ico 1 18 := by
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have a := scaled_mono hl
  have b := scaled_mono hr
  rw [payLo,sc,mul_comm l,scaleS] at a
  rw [payHi,sc,mul_comm r,scaleS] at b
  rw [e]
  exact ⟨a.trans (sum_le_sum fun n hn => (h.pair_bounds hj hw (m n hn)).1),
    (sum_le_sum fun n hn => (h.pair_bounds hj hw (m n hn)).2).trans b⟩
end SawBound
