import Orbit84
import Act84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem cut_in (A : Sub n) (g : G n) (h : Stable A g) {x} (hx : x ∈ A) : cut A g h x = g x := by
  unfold cut
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  rfl

theorem cut_out (A : Sub n) (g : G n) (h : Stable A g) {x} (hx : x ∉ A) : cut A g h x = x := by
  unfold cut
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

theorem val_eq {A : Sub n} {g h : G n} (he : ∀ x ∈ A, g x = h x) : valS A g = valS A h := by
  unfold valS
  have hs : Stable A g ↔ Stable A h := by
    unfold Stable; rw [act_eq he]
  by_cases hg : Stable A g
  · have hh := hs.1 hg
    rw [dite_eq_left hg, dite_eq_left hh]
    have : cut A g hg = cut A h hh := by
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ A
      · rw [cut_in _ _ _ hx, cut_in _ _ _ hx, he x hx]
      · rw [cut_out _ _ _ hx, cut_out _ _ _ hx]
    rw [this]
  · rw [dite_eq_right hg, dite_eq_right (mt hs.2 hg)]

theorem val_mul {A : Sub n} {g : G n} (hg : Stable A g) (h : G n) :
    valS A (g*h) = valS A g * valS A h := by
  by_cases hh : Stable A h
  · have hgh : Stable A (g*h) := (stab_mul hg).2 hh
    unfold valS
    rw [dite_eq_left hgh, dite_eq_left hg, dite_eq_left hh]
    have : cut A (g*h) hgh = cut A g hg * cut A h hh := by
      refine Equiv.ext fun x => ?_
      rw [Perm.mul_apply]
      by_cases hx : x ∈ A
      · have hx' : h x ∈ A := (stable_iff A h |>.1 hh x).2 hx
        rw [cut_in _ _ _ hx, cut_in _ _ _ hx, cut_in _ _ _ hx']
        rfl
      · have hx' : h x ∉ A := fun c => hx ((stable_iff A h |>.1 hh x).1 c)
        rw [cut_out _ _ _ hx, cut_out _ _ _ hx, cut_out _ _ _ hx]
    rw [this, map_mul]
    push_cast
    rfl
  · have : ¬ Stable A (g*h) := fun c => hh ((stab_mul hg).1 c)
    unfold valS
    rw [dite_eq_right this, dite_eq_right hh]
    simp

theorem val_cg (A : Sub n) (u g : G n) : valS (act u A) (cg u g) = valS A g := by
  by_cases hg : Stable A g
  · have hc : Stable (act u A) (cg u g) := (stab_cg A u g).2 hg
    unfold valS
    rw [dite_eq_left hc, dite_eq_left hg]
    have : cut (act u A) (cg u g) hc = u * cut A g hg * u⁻¹ := by
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ act u A
      · have hx' : u⁻¹ x ∈ A := (mem_act u A x).1 hx
        rw [cut_in _ _ _ hx]
        simp only [cg, Perm.mul_apply]
        rw [cut_in _ _ _ hx']
      · have hx' : u⁻¹ x ∉ A := fun c => hx ((mem_act u A x).2 c)
        rw [cut_out _ _ _ hx]
        simp only [Perm.mul_apply]
        rw [cut_out _ _ _ hx']
        simp
    rw [this]
    congr 2
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  · have hc : ¬ Stable (act u A) (cg u g) := fun c => hg ((stab_cg A u g).1 c)
    unfold valS
    rw [dite_eq_right hc, dite_eq_right hg]

theorem val_sq (A : Sub n) (g : G n) (hg : Stable A g) : valS A g * valS A g = 1 := by
  unfold valS
  rw [dite_eq_left hg]
  rcases Int.units_eq_one_or (sign (cut A g hg)) with h | h <;> simp [h]

@[simp] theorem val_one (A : Sub n) : valS A 1 = 1 := by
  unfold valS
  rw [dite_eq_left (show Stable A 1 from act_one A)]
  have : cut A 1 (show Stable A 1 from act_one A) = 1 := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ A
    · rw [cut_in _ _ _ hx]
    · rw [cut_out _ _ _ hx]; rfl
  rw [this]
  simp

@[simp] theorem val_inv (A : Sub n) (g : G n) : valS A g⁻¹ = valS A g := by
  by_cases hg : Stable A g
  · have hi : Stable A g⁻¹ := (stab_inv A g).2 hg
    have h1 := val_mul hg g⁻¹
    rw [mul_inv_cancel, val_one] at h1
    have h2 := val_sq A g hg
    calc valS A g⁻¹ = (valS A g * valS A g) * valS A g⁻¹ := by rw [h2, one_mul]
      _ = valS A g * (valS A g * valS A g⁻¹) := by ring
      _ = valS A g := by rw [← h1]; ring
  · have hi : ¬ Stable A g⁻¹ := fun c => hg ((stab_inv A g).1 c)
    unfold valS
    rw [dite_eq_right hi, dite_eq_right hg]

theorem val_swap {A : Sub n} {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    Stable A (swap x y) ∧ valS A (swap x y) = -1 := by
  have hs : Stable A (swap x y) := by
    rw [stable_iff]
    intro z
    by_cases h1 : z = x
    · subst h1; simp [hx, hy]
    · by_cases h2 : z = y
      · subst h2; simp [hx, hy]
      · rw [swap_apply_of_ne_of_ne h1 h2]
  refine ⟨hs, ?_⟩
  unfold valS
  rw [dite_eq_left hs]
  have : cut A (swap x y) hs = swap x y := by
    refine Equiv.ext fun z => ?_
    by_cases hz : z ∈ A
    · rw [cut_in _ _ _ hz]
    · have h1 : z ≠ x := fun c => hz (c ▸ hx)
      have h2 : z ≠ y := fun c => hz (c ▸ hy)
      rw [cut_out _ _ _ hz, swap_apply_of_ne_of_ne h1 h2]
  rw [this, sign_swap hne]
  simp

end Long
