import LeanProofs.QMiddleLevels.Bridge

/-!
# The Singer shift

Multiplying by `α^u` adds `u` to every exponent: `sh u S = S + u`. It maps closed sets to closed sets
(`closed_sh`, from `pw (j+1) = mulA (pw j)` and linearity of `mulA`), keeps sizes and containments, and keeps the
overlap counts `hcount S t = #{a ∈ S : a + t ∈ S}`. A shift fixing a set of size 7 or 15 is trivial (`sh_fixed`):
summing exponents gives `|S| · u = 0` in `ℤ/127`, and `7` and `15` are units there.
-/

namespace QMiddleLevels

open Fin.NatCast

/-- Add `u` to every exponent (multiply every element by `α^u`). -/
def sh (u : Fin 127) (S : Finset (Fin 127)) : Finset (Fin 127) := S.map (addRightEmbedding u)

theorem mem_sh {u : Fin 127} {S : Finset (Fin 127)} {x : Fin 127} : x ∈ sh u S ↔ x - u ∈ S := by
  simp only [sh, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨x - u, h, sub_add_cancel x u⟩

theorem sh_zero (S : Finset (Fin 127)) : sh 0 S = S := by ext x; simp [mem_sh]

theorem sh_add (u v : Fin 127) (S : Finset (Fin 127)) : sh (u + v) S = sh v (sh u S) := by
  ext x; simp only [mem_sh, sub_sub, add_comm v u]

theorem card_sh (u : Fin 127) (S : Finset (Fin 127)) : (sh u S).card = S.card := Finset.card_map _

theorem sh_subset {u : Fin 127} {S T : Finset (Fin 127)} (h : S ⊆ T) : sh u S ⊆ sh u T :=
  Finset.map_subset_map.mpr h

theorem vs_lt {S : Finset (Fin 127)} : ∀ x ∈ vs S, x < 128 := by
  intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact (pw_pos_lt j).2

theorem vs_sh_one (S : Finset (Fin 127)) : vs (sh 1 S) = (vs S).image mulA := by
  simp only [vs, sh, Finset.map_eq_image, Finset.image_image]
  congr 1; funext j; simp [pw_succ]

theorem closed_image_mulA {T : Finset ℕ} (hT : ClosedV T) (hlt : ∀ x ∈ T, x < 128) : ClosedV (T.image mulA) := by
  intro x' hx y' hy hne
  obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hy
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have := mulA_xor ⟨x, hlt x hxT⟩ ⟨y, hlt y hyT⟩
  simp only at this
  rw [← this]
  exact Finset.mem_image_of_mem _ (hT x hxT y hyT hxy)

theorem closed_sh_one {S : Finset (Fin 127)} (h : ClosedV (vs S)) : ClosedV (vs (sh 1 S)) := by
  rw [vs_sh_one]; exact closed_image_mulA h vs_lt

theorem closed_sh_nat (n : ℕ) {S : Finset (Fin 127)} (h : ClosedV (vs S)) : ClosedV (vs (sh (n : Fin 127) S)) := by
  induction n with
  | zero => simpa [sh_zero] using h
  | succ n ih => rw [Nat.cast_succ, sh_add]; exact closed_sh_one ih

theorem closed_sh (u : Fin 127) {S : Finset (Fin 127)} (h : ClosedV (vs S)) : ClosedV (vs (sh u S)) := by
  have := closed_sh_nat u.val h; rwa [Fin.cast_val_eq_self] at this

/-- Overlap count of `S` with `S - t`. -/
def hcount (S : Finset (Fin 127)) (t : Fin 127) : ℕ := (S.filter (fun a => a + t ∈ S)).card

/-- Orbit invariant: the size and the overlap counts at `keyShifts`. -/
def key (S : Finset (Fin 127)) : List ℕ := S.card :: keyShifts.map (hcount S)

theorem hcount_sh (u : Fin 127) (S : Finset (Fin 127)) (t : Fin 127) : hcount (sh u S) t = hcount S t := by
  unfold hcount sh
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  funext a
  simp only [Function.comp_apply, addRightEmbedding_apply, Finset.mem_map]
  apply propext
  constructor
  · rintro ⟨b, hb, hb'⟩
    have : b = a + t := by
      have := congrArg (· - u) hb'; simp only [add_sub_cancel_right] at this; rw [this]; abel
    rwa [← this]
  · intro h; exact ⟨a + t, h, by abel⟩

theorem key_sh (u : Fin 127) (S : Finset (Fin 127)) : key (sh u S) = key S := by
  simp only [key, card_sh]; congr 1; exact List.map_congr_left (fun t _ => hcount_sh u S t)

theorem sum_sh (u : Fin 127) (S : Finset (Fin 127)) : ∑ x ∈ sh u S, x = ∑ x ∈ S, x + S.card • u := by
  simp [sh, Finset.sum_map, Finset.sum_add_distrib]

theorem nsmul_eq_zero_7 : ∀ u : Fin 127, 7 • u = 0 → u = 0 := by decide
theorem nsmul_eq_zero_15 : ∀ u : Fin 127, 15 • u = 0 → u = 0 := by decide

theorem sh_fixed {u : Fin 127} {S : Finset (Fin 127)} (h : sh u S = S) (hc : S.card = 7 ∨ S.card = 15) : u = 0 := by
  have hs := sum_sh u S
  rw [h] at hs
  have h0 : S.card • u = 0 := by
    have := congrArg (· - ∑ x ∈ S, x) hs; simpa using this.symm
  rcases hc with hc | hc <;> rw [hc] at h0
  · exact nsmul_eq_zero_7 u h0
  · exact nsmul_eq_zero_15 u h0

end QMiddleLevels
