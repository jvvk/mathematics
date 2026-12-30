import LeanProofs.NgonHalfDisc.Products
/-! Formula (4). A set partition is an equivalence relation on the positions,
and its blocks are the elements of the quotient. -/
noncomputable section
open MeasureTheory Classical
namespace Ngon
variable {h k : ℕ}
@[instance_reducible] def partitions (h : ℕ) : Fintype (Setoid (Fin h)) :=
  Fintype.ofInjective (fun s => s.r) (by
    intro a b he; exact Setoid.ext fun i j => by
      exact iff_of_eq (congrFun (congrFun he i) j))

local instance (h : ℕ) : Fintype (Setoid (Fin h)) := partitions h

def assign (p : Σ s : Setoid (Fin h), Quotient s ↪ Fin (k+1)) (i : Fin h) :=
  p.2 (Quotient.mk p.1 i)

lemma assign_ker (s : Setoid (Fin h)) (f : Quotient s ↪ Fin (k+1)) :
    Setoid.ker (assign (k := k) ⟨s,f⟩) = s := by
  apply Setoid.ext
  intro i j
  change f (Quotient.mk s i) = f (Quotient.mk s j) ↔ _
  rw [f.injective.eq_iff,Quotient.eq]

lemma assign_bijective (h k : ℕ) : Function.Bijective (assign (h := h) (k := k)) := by
  constructor
  · rintro ⟨s,f⟩ ⟨t,g⟩ he
    have hh : s = t := (assign_ker s f).symm.trans
      ((congrArg Setoid.ker he).trans (assign_ker t g))
    subst t
    have hfg : f = g := by
      ext x
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      exact congrArg Fin.val (congrFun he i)
    rw [hfg]
  · intro f
    exact ⟨⟨Setoid.ker f,⟨Setoid.kerLift f,Setoid.kerLift_injective f⟩⟩,rfl⟩

def blockFactor (d : Fin h → ℕ) (s : Setoid (Fin h)) :=
  ∏ q : Quotient s,
    (↑(∑ i ∈ Finset.univ.filter (fun i => Quotient.mk s i = q), d i).factorial : ℝ)

lemma grouped (d : Fin h → ℕ) (s : Setoid (Fin h)) (f : Quotient s ↪ Fin (k+1)) :
    (∏ j, ((powers d (assign (k := k) ⟨s,f⟩) j).factorial : ℝ)) = blockFactor d s := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) ?_,
    Finset.prod_image f.injective.injOn]
  · apply Finset.prod_congr rfl; intro q _
    simp [powers,assign,f.injective.eq_iff]
  intro j _ hj
  have he (i : Fin h) : assign (k := k) ⟨s,f⟩ i ≠ j :=
    fun h => hj (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h⟩)
  simp [powers,he]

theorem partition_formula (k h : ℕ) (d : Fin h → ℕ) :
    (∫ y, ∏ i, S (d i) y ∂law k) =
    (∑ s : Setoid (Fin h), ((k+1).descFactorial (Fintype.card (Quotient s)) : ℝ) *
      blockFactor d s) / den k (∑ i, d i) := by
  have hd (j : ℕ) : 0 < den (k:ℝ) j := by
    induction j with
    | zero => exact zero_lt_one
    | succ j ih => rw [den]; positivity
  rw [eq_div_iff (hd _).ne',mul_comm,power_sum_moment]
  rw [← Fintype.sum_bijective _ (assign_bijective h k)
    (fun p => ∏ j, ((powers d (assign p) j).factorial : ℝ))
    (fun f => ∏ j, ((powers d f j).factorial : ℝ)) (fun _ => rfl),Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro s _
  simp_rw [grouped]
  simp [Fintype.card_embedding_eq]
end Ngon
