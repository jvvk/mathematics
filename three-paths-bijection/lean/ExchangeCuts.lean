import PathDefs
import Bonus
import ScanSource
import ScanBase
import BaseCut
open Classical Finset

namespace KN
open Rooted
def forgetMark {α : Type} {N : ℕ} (F : α → ℕ → Prop)
    (idx : α → ℕ) (valid : ∀ a, idx a < N ∧ F a (idx a))
    (h : ∀ a, ∃! i : ℕ, i < N ∧ F a i) :
    {z : α × Fin N // F z.1 z.2.val} ≃ α where
  toFun z := z.val.1
  invFun a := ⟨(a, ⟨idx a, (valid a).1⟩),
    (valid a).2⟩
  left_inv z := by
    obtain ⟨⟨a, i⟩, hi⟩ := z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Fin.ext
    show idx a = i.val
    exact (h a).unique (valid a) ⟨i.isLt, hi⟩
  right_inv a := rfl

def swap (m n : ℕ) : D m n ≃ Star m n :=
  ((forgetMark (N := 2 * len m n)
      (fun (w : D m n) r => SrcP (len m n) (turn (len m n) r w.val).1
        (turn (len m n) r w.val).2) (fun w => sourceIndex (len m n) w.val) (scan_source m n) (unique_src m n)).symm).trans
  ((reroot (L := len m n) (x := n) (y := 2 * n + 1)
      (F := fun w => SrcP (len m n) w.1 w.2)
      (R := fun w => SrcW m n w.1 w.2)
      (Nat.succ_pos _) (fun w => src_iff m n w)).trans
  ((Equiv.prodCongr (Equiv.refl _) (Rooted.exEquivW m n)).trans
    (targetRot m n).symm))

theorem ordinary_height (m n : ℕ) (w : P m n) :
    ht (len m n) w.val (2 * len m n) = 2 := by
  have h := ht_total (show 0 < len m n from Nat.succ_pos _) w.property
  push_cast at h
  omega

theorem base_valid (m n : ℕ) (w : P m n) :
    let r := baseIndex (len m n) w.val
    eligible (len m n) w.val r ∧ ¬ extra (len m n) w.val r :=
  scan_base (Nat.succ_pos _) w.property (ordinary_height m n w)

def ordinary (m n : ℕ) : {z : Star m n // ¬ surplus m n z} ≃ P m n where
  toFun z := z.val.val.1
  invFun w :=
    let h := base_valid m n w
    ⟨⟨(w, ⟨baseIndex (len m n) w.val, h.1.1⟩), h.1.2⟩, h.2⟩
  left_inv z := by
    obtain ⟨⟨⟨w, r⟩, hz⟩, hn⟩ := z
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl (Fin.ext ?_)
    exact (unique_base (Nat.succ_pos _) w.property (ordinary_height m n w)).unique
      (base_valid m n w) ⟨⟨r.isLt, hz⟩, hn⟩
  right_inv _ := rfl

end KN
