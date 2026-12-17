import PathDefs
import Cuts
import Rotate
open Classical Finset

namespace KN
open Rooted
theorem turn_cancel' {L x y : ℕ} {w : Rows} (hL : 0 < L) (r : Fin (2*L))
    (hw : Pair L x y w) : turn L (2*L - r.val) (turn L r.val w) = w :=
  turn_cancel hL r.isLt.le hw

theorem turn_cancel2 {L x y : ℕ} {w : Rows} (hL : 0 < L) (r : Fin (2*L))
    (hw : Pair L x y w) : turn L r.val (turn L (2*L - r.val) w) = w := by
  have h := turn_cancel (L := L) (x := x) (y := y) (r := 2*L - r.val) (w := w)
    hL (by omega) hw
  have hr := r.isLt
  rw [show 2*L - (2*L - r.val) = r.val by omega] at h
  exact h

def reroot {L x y : ℕ} {F R : Rows → Prop} (hL : 0 < L)
    (hR : ∀ w, R w ↔ Pair L x y w ∧ F w) :
    Marked L x y F ≃ (Fin (2*L) × {w // R w}) where
  toFun z := (z.1.2, ⟨turn L z.1.2.val z.1.1.val,
    (hR _).2 ⟨turn_pair hL z.1.1.2, z.2⟩⟩)
  invFun p := ⟨(⟨turn L (2*L - p.1.val) p.2.val,
      turn_pair hL ((hR _).1 p.2.2).1⟩, p.1), by
    show F (turn L p.1.val (turn L (2*L - p.1.val) p.2.val))
    rw [turn_cancel2 hL p.1 ((hR _).1 p.2.2).1]
    exact ((hR _).1 p.2.2).2⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact turn_cancel' hL z.1.2 z.1.1.2
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact turn_cancel2 hL p.1 ((hR _).1 p.2.2).1

theorem src_iff (m n : ℕ) (w : Rows) :
    SrcW m n w.1 w.2 ↔ Pair (len m n) n (2*n+1) w ∧ SrcP (len m n) w.1 w.2 := by
  unfold Pair Word SrcW
  push_cast
  constructor
  · rintro ⟨hs, h1, h2, h3, h4⟩
    exact ⟨⟨⟨hs.2.2.1, h1, h3⟩, hs.2.2.2.1, h2, h4⟩, hs⟩
  · rintro ⟨⟨⟨_, h1, h3⟩, _, h2, h4⟩, hs⟩
    exact ⟨hs, h1, h2, h3, h4⟩

theorem tgt_iff (m n : ℕ) (w : Rows) :
    TgtW m n w.1 w.2 ↔ Pair (len m n) (n+1) (2*n) w ∧ TgtP (len m n) w.1 w.2 := by
  unfold Pair Word TgtW
  push_cast
  constructor
  · rintro ⟨hs, h1, h2, h3, h4⟩
    exact ⟨⟨⟨hs.2.2.1, h1, h3⟩, hs.2.2.2.1, h2, h4⟩, hs⟩
  · rintro ⟨⟨⟨_, h1, h3⟩, _, h2, h4⟩, hs⟩
    exact ⟨hs, h1, h2, h3, h4⟩

end KN
