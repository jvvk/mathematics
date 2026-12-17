import PathDefs
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem block_bits {d start : ℕ} {a : Row} (ha : Bits a) : Bits (block d start a) := by
  intro i
  unfold block
  split_ifs
  · exact ha _
  · simp

theorem block_zero (d start : ℕ) (a : Row) (i : ℕ) (hi : d ≤ i) : block d start a i = 0 := by
  simp [block, not_lt.mpr hi]

theorem block_sum {d start k : ℕ} (a : Row) (hk : k ≤ d) :
    (∑ i ∈ range k, block d start a i) = (∑ i ∈ range (start+k), a i) - (∑ i ∈ range start, a i) := by
  have h : ∑ i ∈ range k, block d start a i = ∑ i ∈ range k, a (start+i) :=
    Finset.sum_congr rfl (fun i hi => by
      have := Finset.mem_range.mp hi
      simp [block, show i < d by omega])
  rw [h, Finset.sum_range_add]
  ring

theorem first_ht {d k : ℕ} (w : Rows) (hk : k ≤ d) :
    ht (d+1) w (1+k) = w.1 0 - w.2 0 + (∑ i ∈ range k, (unpack d w).1 i)
      - (∑ i ∈ range k, (unpack d w).2.1 i) := by
  have h1 : ∑ i ∈ range k, (w.1 ((1+i)%(d+1)) - w.2 (1+i))
      = ∑ i ∈ range k, block d 1 w.1 i - ∑ i ∈ range k, block d 1 w.2 i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => by
      have := Finset.mem_range.mp hi
      have e : (1+i)%(d+1) = 1+i := Nat.mod_eq_of_lt (by omega)
      rw [e]
      simp [block, show i < d by omega])
  show ∑ i ∈ range (1+k), (w.1 (i%(d+1)) - w.2 i) = _
  rw [Finset.sum_range_add (fun i => w.1 (i%(d+1)) - w.2 i) 1 k, h1]
  simp only [Finset.sum_range_one, Nat.zero_mod, unpack]; ring

theorem second_ht {d k : ℕ} (w : Rows) (hk : k ≤ d) :
    ht (d+1) w (d+2+k) = ht (d+1) w (d+1) + (w.1 0 - w.2 (d+1))
      + (∑ i ∈ range k, (unpack d w).1 i) - (∑ i ∈ range k, (unpack d w).2.2 i) := by
  have h1 : ∑ i ∈ range k, (w.1 ((d+1+(1+i))%(d+1)) - w.2 (d+1+(1+i)))
      = ∑ i ∈ range k, block d 1 w.1 i - ∑ i ∈ range k, block d (d+2) w.2 i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => by
      have := Finset.mem_range.mp hi
      have e1 : (d+1+(1+i))%(d+1) = 1+i := by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      have e2 : d+1+(1+i) = d+2+i := by omega
      rw [e1, e2]
      simp [block, show i < d by omega])
  have e : d+2+k = (d+1)+(1+k) := by omega
  have this : ht (d+1) w ((d+1)+(1+k)) = ht (d+1) w (d+1) + (w.1 0 - w.2 (d+1))
      + (∑ i ∈ range k, block d 1 w.1 i - ∑ i ∈ range k, block d (d+2) w.2 i) := by
    unfold ht H
    rw [Finset.sum_range_add (fun i => w.1 (i%(d+1)) - w.2 i) (d+1) (1+k),
      Finset.sum_range_add (fun i => w.1 ((d+1+i)%(d+1)) - w.2 (d+1+i)) 1 k, h1]
    simp only [Nat.add_zero, Nat.mod_self, Finset.sum_range_one]
    ring
  rw [e, this]
  simp only [unpack]; ring

end KN
