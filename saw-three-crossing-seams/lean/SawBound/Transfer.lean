import SawBound.OneColumn
import SawBound.Intervals
open scoped ENNReal
open Finset
namespace SawBound

-- A proposal dominating both the initial vector and its exact image
-- bounds every finite padding. The same conclusion works for an
-- upper-rounded image. A lower-rounded run is below the supremum.
theorem padding_bounds {α : Type} [CompleteLattice α]
    (F lower upper : α → α) (h : Monotone F)
    (hl : ∀ a, lower a ≤ F a) (hu : ∀ a, F a ≤ upper a)
    {init cap : α} (h₀ : init ≤ cap) (hc : upper cap ≤ cap) (n : ℕ) :
    lower^[n] init ≤ ⨆ i : ℕ, F^[i] init ∧ (⨆ i : ℕ, F^[i] init) ≤ cap := by
  constructor
  · refine le_iSup_of_le n ?_
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (hl _).trans (h ih)
  · apply iSup_le
    intro i
    induction i with
    | zero => exact h₀
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (h ih).trans ((hu _).trans hc)

theorem finite_entries {ι : Type} [Fintype ι] (k : ι → Vec ι) (v : Vec ι)
    (hp : ∀ i, 0 < v i) (hf : ∀ j, act k v j ≠ ∞) (i j : ι) : k i j ≠ ∞ := by
  have h : v i * k i j ≤ act k v j := single_le_sum (f := fun a => v a * k a j)
    (fun _ _ => bot_le) (mem_univ i)
  exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (hf j) h) (hp i).ne').ne

theorem integer_rounding (n d : ℕ) (hd : 0 < d) :
    n/d * d ≤ n ∧ n ≤ ((n+(d-1))/d)*d := by
  have hm := Nat.mod_lt (n+(d-1)) hd
  have he := Nat.mod_add_div (n+(d-1)) d
  rw [Nat.mul_comm d] at he
  exact ⟨Nat.div_mul_le_self _ _,by omega⟩

theorem rounded_product (a b : ℕ) :
    unit (a*b/S) ≤ unit a * unit b ∧
    unit a * unit b ≤ unit ((a*b+(S-1))/S) := by
  have h := integer_rounding (a*b) S (by decide)
  have he : unit S = 1 := by rw [unit,div_self S_pos.ne',ENNReal.ofReal_one]
  have h₁ := scaled_mono h.1
  have h₂ := scaled_mono h.2
  simp only [scaled_mul,he,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem outward_subtract {a b c lo hi l' h' : E} (e : a = c+b) (hf : b ≠ ∞)
    (ha : lo ≤ a) (ha' : a ≤ hi) (hb : l' ≤ b) (hb' : b ≤ h') :
    lo - h' ≤ c ∧ c ≤ hi - l' := by
  have hz : a-b = c := e ▸ ENNReal.add_sub_cancel_right hf
  rw [← hz]
  exact ⟨tsub_le_tsub ha hb',tsub_le_tsub ha' hb⟩

-- The 128-bit accumulator used for rounding a 64 by 64 product upward.
theorem rounding_fits {a b : ℕ} (ha : a < 2^64) (hb : b < 2^64) :
    a*b + (2^64 - 1) < 2^128 := by
  have h := Nat.mul_le_mul (show a ≤ 2^64-1 by omega) (show b ≤ 2^64-1 by omega)
  omega

-- Operator forms of (2) and (3), with both orientations retained.
theorem transfer_two (x : E) (d : ℕ) (u : Vec Port) (q : Port) :
    act (A x d) u q = act (T x d) u q +
      ∑ i ∈ Ico 1 d, dot u (suffixMass x i) * C x (d-i) q := by
  simp only [act,eq2 singleCuts,mul_add,mul_sum,sum_add_distrib,dot,sum_mul]
  apply congrArg (_ + ·)
  rw [sum_comm]
  simp only [mul_assoc]

theorem transfer_three (x : E) (d : ℕ) (u : Vec Port) (q : Port) :
    act (T x d) u q = act (K x d) u q +
      ∑ i ∈ Ico 1 d, act (T x (d-i)) (act (K x i) u) q := by
  simp only [act,eq3 seamCuts x d,mul_add,mul_sum,sum_add_distrib,sum_mul]
  apply congrArg (_ + ·)
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  simp only [mul_assoc]
end SawBound
