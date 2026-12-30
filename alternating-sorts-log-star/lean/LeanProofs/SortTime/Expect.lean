import LeanProofs.SortTime.Exposure
import LeanProofs.SortTime.Tails

/-! Dropping success indicators on a disjoint family of exposure fibres. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem avg_add (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib, add_div]

theorem avg_sum (f : ι → α → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_mul (f : α → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  unfold avg
  rw [← sum_mul, div_mul_eq_mul_div]

def ind (P : α → Prop) (x : α) : ℝ := if P x then 1 else 0

theorem avg_nonneg (f : α → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

/-- Two exceptional sets with different costs. Each retained fibre has a
child cost Z. The estimates on Z are needed on the fibre as a whole. -/
theorem drop_indicators [Nonempty α] (Y : α → ℝ) (P Q : α → Prop)
    (W Z : ι → α → ℝ) (L c e : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hw : ∀ i x, 0 ≤ W i x) (hz : ∀ i x, 0 ≤ Z i x) (hs : ∀ x, ∑ i, W i x ≤ 1)
    (hm : ∀ i, avg (fun x => W i x * Z i x) ≤ avg (W i) * L)
    (hp : ∀ x, P x → Y x ≤ c) (hq : ∀ x, ¬ P x → Q x → Y x ≤ e)
    (hg : ∀ x, ¬ P x → ¬ Q x → ∃ i, W i x = 1 ∧ Y x ≤ Z i x) :
    avg Y ≤ L + prob P * c + prob Q * e := by
  have hpoint (x) : Y x ≤ (∑ i, W i x * Z i x) + ind P x * c + ind Q x * e := by
    have ht (i) (_ : i ∈ univ) := mul_nonneg (hw i x) (hz i x)
    have hn := sum_nonneg ht
    unfold ind
    split
    · next ha =>
        have := hp x ha
        split <;> linarith
    · next ha =>
        split
        · next hb => linarith [hq x ha hb]
        · next hb =>
            obtain ⟨i, hi, h⟩ := hg x ha hb
            have hh := single_le_sum ht (mem_univ i)
            rw [hi] at hh
            linarith
  refine (avg_mono hpoint).trans ?_
  rw [avg_add, avg_add, avg_mul, avg_mul, avg_sum (fun i x => W i x * Z i x)]
  have hsum : ∑ i, avg (W i) ≤ 1 := by
    rw [← avg_sum]
    exact (avg_mono hs).trans_eq (avg_const _)
  have hZ := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [← sum_mul] at hZ
  exact add_le_add_left (add_le_add_left (hZ.trans
    ((mul_le_mul_of_nonneg_right hsum hL).trans_eq (one_mul L))) _) _

end
end SortTime
