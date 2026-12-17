import Orbit84
import Sum84
import Sign84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem row_cg (A : Sub n) (g h u : G n) : Row (act u A) (cg u g) h = Row A g h := by
  have key : ∀ w : G n, valS (act u A) (cg u g * cg (u*w) h) = valS A (g * cg w h) := by
    intro w
    rw [← val_cg A u (g * cg w h)]
    congr 1
    simp only [cg]
    group
  calc Row (act u A) (cg u g) h
      = ∑ v : G n, valS (act u A) (cg u g * cg v h) := rfl
    _ = ∑ w : G n, valS (act u A) (cg u g * cg (u*w) h) :=
        (Equiv.sum_comp (Equiv.mulLeft u)
          (fun v => valS (act u A) (cg u g * cg v h))).symm
    _ = ∑ w : G n, valS A (g * cg w h) := Finset.sum_congr rfl (fun w _ => key w)
    _ = Row A g h := rfl

theorem row_left {A : Sub n} {p : G n} (hp : Stable A p) (g h : G n) :
    Row A (p*g) h = valS A p * Row A g h := by
  unfold Row
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [mul_assoc, val_mul hp]

theorem row_zero {A : Sub n} {g : G n} (hd : 1 < (A \ act g⁻¹ A).card) (h : G n) :
    Row A g h = 0 := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hd
  rw [Finset.mem_sdiff] at hx hy
  have hτ := val_swap hx.1 hy.1 hne
  have h1 : Row A (swap x y * g * swap x y) h = Row A g h := by
    have := row_cg A g h (swap x y)
    have e : act (swap x y) A = A := hτ.1
    have c : cg (swap x y) g = swap x y * g * swap x y := by
      simp [cg, Equiv.swap_inv]
    rw [e, c] at this
    exact this
  have h2 : Row A (swap x y * g * swap x y) h = - Row A (g * swap x y) h := by
    rw [mul_assoc, row_left hτ.1, hτ.2]; ring
  have hq : ∀ z ∈ A, (g * swap x y * g⁻¹) z = (1 : G n) z := by
    intro z hz
    have a : g⁻¹ z ≠ x := by
      intro e
      apply hx.2
      rw [mem_act, ← e]
      simpa using hz
    have b : g⁻¹ z ≠ y := by
      intro e
      apply hy.2
      rw [mem_act, ← e]
      simpa using hz
    show g (swap x y (g⁻¹ z)) = z
    rw [swap_apply_of_ne_of_ne a b]
    simp
  have hs : Stable A (g * swap x y * g⁻¹) := by
    unfold Stable
    rw [act_eq hq, act_one]
  have hv : valS A (g * swap x y * g⁻¹) = 1 := by
    rw [val_eq hq, val_one]
  have h3 : Row A ((g * swap x y * g⁻¹) * g) h = Row A g h := by
    rw [row_left hs, hv, one_mul]
  have e : (g * swap x y * g⁻¹) * g = g * swap x y := by group
  rw [e] at h3
  linarith

end Long
