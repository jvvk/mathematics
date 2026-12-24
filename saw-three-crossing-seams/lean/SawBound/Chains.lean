import SawBound.Partition
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

def R (x : E) (i : ℕ) : Vec Port :=
  fun p => ∑ n ∈ range i, suffixMass x (n+18-i) p
def tailMass (x : E) : Vec Port := fun p => ∑' n, suffixMass x (n+18) p
def source (x : E) : Vec Port := fun p => ∑ i ∈ Ico 7 18, V x i p
def kernel (x : E) (p : Port) : Vec Port := fun q => ∑ i ∈ Ico 1 11, K x i p q
def reward (x : E) : Vec Port := fun p => ∑ i ∈ Ico 1 11, dot (K x i p) (R x i)
def base (x : E) := ∑ i ∈ Ico 1 18, I x i
def initial (x : E) := ∑ i ∈ Ico 7 18, dot (V x i) (R x i)
def score (x : E) := base x + initial x
def L (x : E) (u : Vec Port) := dot u (reward x)

theorem sum_dot {ι α : Type} [Fintype ι] (S : Finset α) (f : α → Vec ι) (v : Vec ι) :
    (∑ a ∈ S, dot (f a) v) = dot (fun i => ∑ a ∈ S, f a i) v := by
  simp only [dot,sum_mul]
  exact sum_comm

theorem L_eq (x : E) (u : Vec Port) :
    L x u = ∑ i ∈ Ico 1 11, dot (act (K x i) u) (R x i) := by
  simp only [act_dot]
  simp only [L, reward, dot, mul_sum]
  exact sum_comm

theorem cutoff (f : ℕ → E) (m : ℕ) :
    (∑' n, f n) = (∑ n ∈ range m, f n) + ∑' n, f (n+m) :=
  by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih,sum_range_succ,add_assoc]
      apply congrArg (_ + ·)
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [zero_add, Nat.succ_add, Nat.add_succ]

-- Split the remaining width at M. The first i terms have suffix
-- widths 18-i,...,17. All later terms still have at least 18 columns.
theorem finish_or_continue (x : E) (i : ℕ) (p : Port) :
    (∑' n, suffixMass x (n+18-i) p) = R x i p + tailMass x p := by
  rw [cutoff (fun n => suffixMass x (n+18-i) p) i]
  apply congrArg (_ + ·)
  exact tsum_congr fun n => by rw [show n+i+18-i=n+18 by omega]

theorem chain_step (g : TripleCuts) (x : E) (l : Side) (s m : ℕ)
    (hs : 1 ≤ s) (hm : m ≤ 18) :
    (∑ i ∈ Ico s m, dot (fun p => first x s l (some p) i) (R x i)) +
    dot (fun p => ∑ i ∈ Ico s m, first x s l (some p) i) (tailMass x)
    ≤ ∑' n, free x l none (n+18) := by
  let f := fun i p => first x s l (some p) i
  calc
    _ = ∑ i ∈ Ico s m, dot (f i) (R x i + tailMass x) := by
      simp only [dot_add, sum_add_distrib, sum_dot, f]
    _ = ∑ i ∈ Ico s m, ∑' n, dot (f i) (suffixMass x (n+18-i)) := by
      apply sum_congr rfl
      intro i _
      rw [← tsum_dot]
      simp only [finish_or_continue,Pi.add_def]
    _ = ∑' n, ∑ i ∈ Ico s m, dot (f i) (suffixMass x (n+18-i)) :=
      (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
    _ ≤ _ := by
      apply tsum_le_tsum
      intro n
      dsimp only
      rw [split_seam g x l none (n+18) s m hs (by omega)]
      exact le_add_self

theorem continue_bound (g : TripleCuts) (x : E) (u : Vec Port) :
    L x u + dot (act (kernel x) u) (tailMass x) ≤ dot u (tailMass x) := by
  rw [L, act_dot, ← dot_add]
  exact dot_mono le_rfl (fun p => chain_step g x (some p) 1 11 le_rfl (by decide))

theorem chain_bound (g : TripleCuts) (x : E) (u : Vec Port) :
    (∑' j : ℕ, L x ((act (kernel x))^[j] u)) ≤ dot u (tailMass x) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', add_comm]
    simp only [Function.iterate_succ_apply]
    exact (add_le_add le_rfl (ih (act (kernel x) u))).trans (continue_bound g x u)

def selected (x : E) :=
  score x + ∑' j : ℕ, L x ((act (kernel x))^[j] (source x))

theorem eq5 (g : TripleCuts) (x : E) : selected x ≤ mass x := by
  rw [selected,score,add_assoc,← all_widths,cutoff (I x) 18]
  refine add_le_add ?_ ((add_le_add le_rfl (chain_bound g x (source x))).trans ?_)
  · exact sum_le_sum_of_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  · exact chain_step g x none 7 18 (by decide) le_rfl

theorem eq6 (x : E) (w : Vec Port) (hv : ∀ p, 0 < source x p)
    (hw : ∀ p, 0 < w p) (hf : ∀ p, w p ≠ ∞)
    (hs : ∀ p, w p < source x p + act (kernel x) w p) :
    score x + L x w ≤ selected x := by
  unfold selected L
  rw [← dot_tsum]
  exact add_le_add le_rfl (dot_mono (subsolution _ _ _ hv hw hf hs) le_rfl)
end SawBound
