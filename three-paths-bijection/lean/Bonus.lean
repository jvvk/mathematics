import PathDefs
import Reroot
open Classical Finset

namespace KN
open Rooted
def targetRot (m n : ℕ) : Star m n ≃ (Fin (2*len m n) × Target m n) :=
  reroot (hL := by unfold len; omega) (tgt_iff m n)

def bonusAux (m n : ℕ) :
    {p : Fin (2*len m n) × Target m n //
      len m n ≤ p.1.val ∧ ht (len m n) p.2.val (len m n) = 1}
    ≃ (Fin (len m n) × Opposite m n) where
  toFun p := (⟨p.1.1.val - len m n, by have := p.1.1.isLt; have := p.2.1; omega⟩,
              ⟨p.1.2.val, ⟨p.1.2.property, p.2.2⟩⟩)
  invFun q := ⟨(⟨q.1.val + len m n, by have := q.1.isLt; omega⟩,
                ⟨q.2.val, q.2.property.1⟩),
               ⟨Nat.le_add_left _ _, q.2.property.2⟩⟩
  left_inv := by
    rintro ⟨⟨r, w⟩, h⟩
    have h1 : len m n ≤ r.val := h.1
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by show r.val - len m n + len m n = r.val; omega)) rfl
  right_inv := by
    rintro ⟨j, v⟩
    exact Prod.ext (Fin.ext (by show j.val + len m n - len m n = j.val; omega))
      (Subtype.ext rfl)

def bonus (m n : ℕ) : {z : Star m n // surplus m n z} ≃ (Fin (len m n) × Opposite m n) :=
  (Equiv.subtypeEquiv (targetRot m n) (fun _ => Iff.rfl)).trans (bonusAux m n)

end KN
