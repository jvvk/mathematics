import FirstCut
import ScanMin
open Rooted
namespace KN

theorem scan_source (m n : ℕ) (w : D m n) :
    let r := sourceIndex (len m n) w.val
    r < 2*len m n ∧ SrcP (len m n) (turn (len m n) r w.val).1 (turn (len m n) r w.val).2 := by
  let L := len m n
  have hL : 0 < L := Nat.succ_pos _
  let s := scan L w.val 0 (2*L)
  obtain ⟨hf, _, he, _, hm, hs, _⟩ := scan_min L w.val 0 (2*L)
  have h0 : ht L w.val 0 = 0 := by simp [ht, H]
  have hN : ht L w.val (2*L) = -1 := by rw [ht_total hL w.property]; push_cast; ring
  have hpos : 0 < s.first := by
    have := hm (2*L) le_rfl
    by_contra! hn
    change ht L w.val s.first = s.low at he
    rw [show s.first = 0 by omega] at he
    change s.low ≤ _ at this
    omega
  have hmin : ThreePaths.IsFirstMin (ht L w.val) (2*L) s.first :=
    ⟨hf, fun j hj => he.trans_le (hm j hj), fun j hj => he.trans_lt (hs j hj)⟩
  have hr : s.first - 1 < 2*L := by have := hmin.1; omega
  refine ⟨hr, (source_good m n w _ hr).mp ?_⟩
  apply (ThreePaths.good_iff _ _ h0 hN (fun i _ => (ht_steps w.property i).1) _ hr).mpr
  rw [Nat.sub_add_cancel hpos]
  exact hmin
end KN
