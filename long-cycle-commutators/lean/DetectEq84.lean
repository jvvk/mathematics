import Orbit84
import Rot84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem detector_cg (u g : G n) : detector (cg u g) = detector g := by
  unfold detector
  exact Finset.sum_congr rfl fun k _ => by rw [hook_cg]

theorem tally_cg (u g : G n) : tally (cg u g) = tally g := by
  unfold tally
  refine (Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun v => ?_)).symm
  have h1 : cg (u * v) (finRotate n) = cg u (cg v (finRotate n)) := by
    simp [cg, mul_assoc]
  have h2 : cg u (cg v (finRotate n)) = cg u g ↔ cg v (finRotate n) = g := by
    simp [cg]
  simp only [Equiv.coe_mulLeft, h1, h2]

theorem dot_tally (f : G n → ℚ) (hf : ClassFn f) :
    dot tally f = fact n * f (finRotate n) := by
  unfold dot tally
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ u : G n, ∑ g : G n, (if cg u (finRotate n) = g then (1:ℚ) else 0) * f g
      = f (finRotate n) := by
    intro u
    simp [ite_mul, hf u (finRotate n)]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, gcard]

theorem dot_det (f : G n → ℚ) :
    dot detector f = ∑ k ∈ range n, (-1:ℚ)^k * dot (hook n k) f := by
  unfold dot detector
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

theorem dot_det_hook {k : ℕ} (hk : k < n) :
    dot detector (hook n k) = (-1:ℚ)^k * fact n := by
  rw [dot_det, Finset.sum_eq_single k]
  · rw [hook_norm hk]
  · intro j hj hne
    have hj' : j < n := Finset.mem_range.1 hj
    rcases lt_or_gt_of_ne hne with h | h
    · rw [dot_symm, hook_orth hk h, mul_zero]
    · rw [hook_orth hj' h, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

theorem detector_eq (hn : 0 < n) (g : G n) : detector g = tally g := by
  have hd : ClassFn (detector (n := n)) := fun u g => detector_cg u g
  have ht : ClassFn (tally (n := n)) := fun u g => tally_cg u g
  have dtd : dot (n:=n) tally detector = fact n * (n : ℚ) := by
    rw [dot_tally _ hd, detect_rot]
  have dtt : dot (n:=n) tally tally = fact n * (n : ℚ) := by
    rw [dot_tally _ ht, tally_rot hn]
  have ddd : dot (n:=n) detector detector = fact n * (n : ℚ) := by
    rw [dot_det]
    have : ∀ k ∈ range n, (-1:ℚ)^k * dot (hook n k) detector = fact n := by
      intro k hk
      rw [dot_symm, dot_det_hook (Finset.mem_range.1 hk), ← mul_assoc, ← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum : ∑ g : G n, (detector g - tally g)^2
      = dot (n:=n) detector detector - 2 * dot (n:=n) detector tally + dot (n:=n) tally tally := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hz : ∑ g : G n, (detector g - tally g)^2 = 0 := by
    rw [hsum, dot_symm (n:=n) detector tally, dtd, dtt, ddd]
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : G n) _ => sq_nonneg (detector i - tally i))).1 hz g
    (Finset.mem_univ g)
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)

end Long
