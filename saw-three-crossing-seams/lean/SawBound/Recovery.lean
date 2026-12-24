import SawBound.Chains
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

-- Two triangular inversions using *only* unrestricted transfer sums.
-- The fuel decreases whenever we recurse on a strictly smaller width.
def singlesRemoved (x : E) : ℕ → Side → Side → ℕ → E
  | 0, _, _, _ => 0
  | n+1, l, r, d => raw x l r d -
      ∑ i ∈ Ico 1 d, singlesRemoved x n l none i * raw x none r (d-i)

def tVal (x : E) (l r : Side) (d : ℕ) := singlesRemoved x d l r d

def seamsRemoved (x : E) (s : ℕ) : ℕ → Side → Side → ℕ → E
  | 0, _, _, _ => 0
  | n+1, l, r, d => tVal x l r d -
      ∑ i ∈ Ico s d, ∑ p : Port, seamsRemoved x s n l (some p) i * tVal x (some p) r (d-i)

def vVal (x : E) (d : ℕ) (p : Port) := seamsRemoved x 7 d none (some p) d
def kVal (x : E) (d : ℕ) (p q : Port) := seamsRemoved x 1 d (some p) (some q) d
def rVal (x : E) (d : ℕ) (p : Port) :=
  ∑ n ∈ range d, tVal x (some p) none (n+18-d)

def InTable (l r : Side) (d : ℕ) := 1 ≤ d ∧ d ≤ 17 ∧ (l ≠ none → r ≠ none → d ≤ 10)
def FiniteRaw (x : E) := ∀ l r d, InTable l r d → raw x l r d ≠ ∞

variable {x : E}
theorem recover_single (g : SingleCuts) (hf : FiniteRaw x) (l r : Side) (n d : ℕ)
    (hd : InTable l r d) (hn : d ≤ n) :
    singlesRemoved x n l r d = free x l r d := by
  induction n generalizing d r with
  | zero => have := hd.1; omega
  | succ n ih =>
    rw [singlesRemoved]
    have e : (∑ i ∈ Ico 1 d, singlesRemoved x n l none i * raw x none r (d-i)) =
        ∑ i ∈ Ico 1 d, free x l none i * raw x none r (d-i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
      rw [ih none i ⟨hi,hi'.le.trans hd.2.1,by simp⟩ (by omega)]
    have h := hf l r d hd
    rw [split_single g] at h
    rw [e,split_single g,ENNReal.add_sub_cancel_right (ENNReal.add_ne_top.mp h).2]

theorem recover_t (g : SingleCuts) (hf : FiniteRaw x) {l r : Side} {d : ℕ}
    (hd : InTable l r d) : tVal x l r d = free x l r d :=
  recover_single g hf l r d d hd le_rfl

theorem recover_seam (g : SingleCuts) (g' : TripleCuts) (hf : FiniteRaw x)
    (l : Side) (q : Port) (s n d : ℕ)
    (hs : s = if l = none then 7 else 1)
    (hd : InTable l (some q) d) (hn : d ≤ n) :
    seamsRemoved x s n l (some q) d = first x s l (some q) d := by
  induction n generalizing d q with
  | zero => have := hd.1; omega
  | succ n ih =>
    have hs' : 1 ≤ s := by rw [hs]; split <;> decide
    have H := split_seam g' x l (some q) d s d hs' le_rfl
    have h := hf l (some q) d hd
    rw [split_single g] at h
    have ht := (ENNReal.add_ne_top.mp h).1
    rw [H] at ht
    rw [seamsRemoved, recover_t g hf hd, H]
    have e : (∑ i ∈ Ico s d, ∑ p : Port, seamsRemoved x s n l (some p) i *
        tVal x (some p) (some q) (d-i)) =
        ∑ i ∈ Ico s d, ∑ p : Port, first x s l (some p) i * free x (some p) (some q) (d-i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
      have h₁ := hd.2.1
      have h₂ : d-i ≤ 10 := by
        by_cases h : l = none
        · simp [h] at hs
          omega
        · have := hd.2.2 h (by simp)
          omega
      apply sum_congr rfl
      intro p _
      rw [ih p i ⟨by omega, by omega,fun a _ => hi'.le.trans (hd.2.2 a (by simp))⟩ (by omega),
        recover_t g hf ⟨by omega, by omega, fun _ _ => h₂⟩]
    rw [e,ENNReal.add_sub_cancel_right (ENNReal.add_ne_top.mp ht).2]
    rfl
end SawBound
