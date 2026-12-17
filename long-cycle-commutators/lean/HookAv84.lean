import Orbit84
import Norm84
import Rank84
import Step84
import Detect84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem av_hook {k : ℕ} (hk : k < n) (g h : G n) :
  av (hook n k) g h = fact n / dim n k * hook n k g * hook n k h := by
  have key : ∀ k : ℕ, k < n → ∀ g h : G n,
      av (hook n k) g h = fact n / dim n k * hook n k g * hook n k h := by
    intro k
    induction k with
    | zero =>
      intro _ g h
      simp [av, hook, chi_zero, fact, dim, Fintype.card_perm]
    | succ k ih =>
      intro hk g h
      have hkn : k < n := by omega
      obtain ⟨b, hb⟩ := ker_rank (n := n) (Nat.succ_pos k) hk
      have e : ∀ x, hook n (k+1) x = chi (k+1) x - hook n k x := fun x => rfl
      have e1 : hook n (k+1) 1 = dim n (k+1) := hook_one hk
      have hE0 : chi (k+1) (1 : G n) - hook n k 1 = dim n (k+1) := by
        rw [← e1]; rfl
      have hp := hook_prev (n := n) hk
      have hnorm := hook_norm (n := n) hkn
      have hdim := dim_pos (n := n) hkn
      have hdim' := dim_pos (n := n) hk
      have hE : chi (k+1) (1 : G n) - hook n k 1 ≠ 0 := by
        rw [hE0]; exact hdim'.ne'
      have hd : hook n k (1 : G n) ≠ 0 := by
        rw [hook_one hkn]; exact hdim.ne'
      have ih' : ∀ g h : G n, av (hook n k) g h
          = fact n / hook n k 1 * hook n k g * hook n k h := by
        intro g h
        rw [ih hkn g h, hook_one hkn]
      have := av_step (n := n) (a := chi (k+1)) (p := hook n k) (b := b)
        (fun u g => chi_cg _ u g) (fun u g => hook_cg k u g) (hook_inv k)
        (fun g => hb g) (by rw [hp]; exact (fact_pos n).ne')
        (by rw [hp]; exact hnorm)
        hd hE ih' g h
      show av (fun x => chi (k+1) x - hook n k x) g h = _
      rw [this, hE0, e g, e h]
  exact key k hk g h

theorem hook_sum {k : ℕ} (hk : k < n) :
  (∑ g : G n, ∑ h : G n, hook n k (cm g h)) = fact n * (fact n / dim n k) := by
  have step : ∀ g : G n, ∑ h : G n, hook n k (cm g h)
      = fact n / dim n k * hook n k g * hook n k g := by
    intro g
    have := av_hook hk g g⁻¹
    rw [hook_inv] at this
    rw [← this]
    unfold av
    apply Finset.sum_congr rfl
    intro h _
    congr 1
  rw [Finset.sum_congr rfl (fun g _ => step g)]
  have hn := hook_norm (n := n) hk
  unfold dot at hn
  calc ∑ g : G n, fact n / dim n k * hook n k g * hook n k g
      = fact n / dim n k * ∑ g : G n, hook n k g * hook n k g := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
    _ = fact n * (fact n / dim n k) := by rw [hn]; ring

theorem detector_sum (n : ℕ) :
  (∑ g : G n, ∑ h : G n, detector (cm g h)) =
    fact n * ∑ k ∈ range n, (-1:ℚ)^k * (fact n / dim n k) := by
  unfold detector
  calc ∑ g : G n, ∑ h : G n, ∑ k ∈ range n, (-1:ℚ)^k * hook n k (cm g h)
      = ∑ g : G n, ∑ k ∈ range n, ∑ h : G n, (-1:ℚ)^k * hook n k (cm g h) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ k ∈ range n, ∑ g : G n, ∑ h : G n, (-1:ℚ)^k * hook n k (cm g h) :=
        Finset.sum_comm
    _ = ∑ k ∈ range n, (-1:ℚ)^k * ∑ g : G n, ∑ h : G n, hook n k (cm g h) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
    _ = fact n * ∑ k ∈ range n, (-1:ℚ)^k * (fact n / dim n k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk'
        rw [hook_sum (Finset.mem_range.mp hk')]
        ring

end Long
