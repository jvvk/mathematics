import SawBound.Digits
import SawBound.Transfer
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound.Pack
def Bounds (a : Box) (w : Vec Port) := ∀ p : Port,
  unit (entry a.lo p.2) ≤ w p ∧ w p ≤ unit (entry a.hi p.2)
def Scalar (a : Box) (w : E) := unit a.lo ≤ w ∧ w ≤ unit a.hi

theorem oneS : unit S = 1 := by rw [unit,div_self S_pos.ne',ENNReal.ofReal_one]
theorem scaleS (a : ℕ) : scaled (S*a) = unit a := by rw [scaled_mul,oneS,one_mul]
theorem monoU : Monotone unit := by
  intro a b h
  rw [← scaleS,← scaleS b]
  exact scaled_mono (Nat.mul_le_mul_left _ h)

theorem scaleSum (s : Finset ℕ) (a b : ℕ → ℕ) :
    scaled (∑ i ∈ s, a i * b i) = ∑ i ∈ s, unit (a i) * unit (b i) := by
  have h (i) : unit (a i*b i) * unit 1 = unit (a i) * unit (b i) := scaled_mul _ _
  simp only [scaled,unit_sum,sum_mul,h]

theorem scalePlus (a b : ℕ) : scaled (S*a+b) = unit a + scaled b := by
  rw [← scaleS a]
  simp only [scaled,unit_add,add_mul]

-- A = Z + sum_i c_i B_i. Check both endpoints without rounding
-- the individual products. The lower result may be clipped at zero.
theorem cut_bounds {s : Finset ℕ} {c b : ℕ → Box} {l z : Box} {t : ℕ}
    {A Z : Vec Port} {C : ℕ → E} {B : ℕ → Vec Port}
    (hs : s.card ≤ 17) (hl : ok l) (hz : ok z)
    (hc : ∀ i ∈ s, scal (c i)) (hb : ∀ i ∈ s, ok (b i))
    (test : cutTest l (lin s c b) z t)
    (ha : Bounds l A) (hC : ∀ i ∈ s, Scalar (c i) (C i))
    (hB : ∀ i ∈ s, Bounds (b i) (B i))
    (eq : ∀ p, A p = Z p + ∑ i ∈ s, C i * B i p) : Bounds z Z := by
  intro p
  have lo := products hs (a := fun i => (c i).lo) (v := fun i => (b i).lo)
    (fun i hi => (hc i hi).1) (fun i hi => (ok_small (hb i hi)).1)
  have hi := products hs (a := fun i => (c i).hi) (v := fun i => (b i).hi)
    (fun i hi => (hc i hi).2) (fun i hi => (ok_small (hb i hi)).2)
  obtain ⟨h₁,h₂⟩ := cut_digits hl hz lo hi test _ (idx_lt p.2)
  have hf : (∑ i ∈ s, C i * B i p) ≠ ∞ := by
    have h : A p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ha p).2
    rw [eq] at h
    exact (ENNReal.add_ne_top.mp h).2
  constructor
  · rcases h₁ with h | h
    · change entry z.lo p.2 = 0 at h
      simp [h,unit]
    · have hh := scaled_mono h
      rw [scalePlus,scaleS,scaleSum] at hh
      apply ENNReal.le_of_add_le_add_right hf
      rw [← eq]
      refine le_trans (add_le_add le_rfl ?_) (hh.trans (ha p).1)
      exact sum_le_sum fun i hi => mul_le_mul' (hC i hi).2 (hB i hi p).2
  · have hh := scaled_mono h₂
    rw [scalePlus,scaleS,scaleSum] at hh
    apply ENNReal.le_of_add_le_add_right hf
    rw [← eq]
    refine ((ha p).2.trans hh).trans (add_le_add le_rfl ?_)
    exact sum_le_sum fun i hi => mul_le_mul' (hC i hi).1 (hB i hi p).1

theorem plain_bounds {s : Finset ℕ} {b : ℕ → Box} {l z : Box}
    {A Z : Vec Port} {B : ℕ → Vec Port}
    (hs : s.card ≤ 17) (hl : ok l) (hz : ok z) (hb : ∀ i ∈ s, ok (b i))
    (test : cutTest l (lin s (fun _ => constant S) b) z 0)
    (ha : Bounds l A) (hB : ∀ i ∈ s, Bounds (b i) (B i))
    (eq : ∀ p, A p = Z p + ∑ i ∈ s, B i p) : Bounds z Z := by
  refine cut_bounds (C := fun _ => 1) hs hl hz (fun _ _ => ?_) hb test ha
    (fun _ _ => ?_) hB ?_
  · exact ⟨(by decide : S < cap64),(by decide : S < cap64)⟩
  · exact ⟨oneS.le,oneS.ge⟩
  · simpa only [one_mul] using eq
end SawBound.Pack
