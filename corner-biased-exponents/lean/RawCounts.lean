import GreenValues
open Finset
noncomputable section
namespace Corner.Mesh
variable {h : ℕ} {p q : ℝ}
lemma raw_side (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) (r : ℕ) :
    ∑ i ∈ (range (h+1)).filter (fun i => i%2=r), traverse p h i * visit q h (h-i) =
    pairScale p q h*(2*upProb p r*(mesh h * gridSum h r (crossShape p h) (visitShape q h))) := by
  unfold gridSum
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e : (i:ℤ)%2=(r:ℤ)%2 := by have := (mem_filter.mp hi).2; omega
  rw [traverse_eq hp hh,visit_eq hq hh]
  unfold pairScale mesh upProb
  rw [e]; field_simp
lemma raw_side_sum (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    rawHalf p q h = pairScale p q h * halfCount p q h := by
  let f := fun i : ℕ => traverse p h i * visit q h (h-i)
  have k : rawHalf p q h = ∑ i ∈ range (h+1), f i := by
    simp [sum_range_succ,f,rawHalf]
  have c : (range (h+1)).filter (fun i => ¬ i%2=0) =
      (range (h+1)).filter (fun i => i%2=1) := by
    ext; simp only [mem_filter,mem_range]; omega
  rw [k,←sum_filter_add_sum_filter_not (range (h+1)) (fun i => i%2=0),c]
  unfold f
  rw [raw_side hp hq hh,raw_side hp hq hh,halfCount,mul_add]
  norm_num [upProb]
lemma total_eq (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    rawTotal p q h = pairScale p q h * edgeCount p q h := by
  rw [rawTotal,raw_side_sum hp hq hh,raw_side_sum hq hp hh,edgeCount,mul_add,
    show pairScale q p h=pairScale p q h by unfold pairScale;ring]
def rawKernel (p q : ℝ) (h m r : ℕ) (rev : Bool) :=
  gridSum (h-m-(if rev then 1 else 0)) r
    (fun i => visit p h (if rev then h-i else i)) (fun i => visit q h (if rev then h-i else i))
lemma raw_eq (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h)
    (m r : ℕ) (rev : Bool) :
    rawKernel p q h m r rev = pairScale p q h * kernel p q h m r rev := by
  unfold rawKernel kernel gridSum
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [visit_eq hp hh,visit_eq hq hh,V,pairScale,mesh]
  field_simp
#print axioms total_eq
#print axioms raw_eq
end Corner.Mesh
