import PathDefs
import Cuts
import Heights
import Rotate
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem source_good (m n : ℕ) (w : D m n) : ∀ r, r < 2*len m n →
      (ThreePaths.Good (ht (len m n) w.val) (2*len m n) r ↔
        SrcP (len m n) (turn (len m n) r w.val).1 (turn (len m n) r w.val).2) := by
  have hL : 0 < len m n := by show 0 < m+n+1; omega
  have hw := w.property
  intro r hr
  have hp := turn_pair (r:=r) hL hw
  set v := turn (len m n) r w.val with hv
  have ht1 : ∀ k, k ≤ 2*len m n →
      ht (len m n) v k = ThreePaths.R (ht (len m n) w.val) (2*len m n) r k :=
    fun k hk => ht_turn hL hr hk
  have htot := ht_total hL hp
  have htot' : ht (len m n) v (2*len m n) = -1 := by
    rw [htot]; push_cast; ring
  have h1 : ht (len m n) v 1 = v.1 0 - v.2 0 := by simp [ht, H]
  have hb1 := hp.1.1 0
  have hb2 := hp.2.1 0
  constructor
  · rintro ⟨_, h1', hk⟩
    have e := ht1 1 (by omega)
    refine ⟨?_, ?_, hp.1.1, hp.2.1, ?_, ?_⟩
    · omega
    · omega
    · exact htot'
    · intro k hk1 hk2
      show -1 ≤ ht (len m n) v k
      rw [ht1 k (by omega)]
      exact hk k hk1 (by omega)
  · rintro ⟨ha, hb, _, _, _, hk⟩
    refine ⟨hr, ?_, ?_⟩
    · rw [← ht1 1 (by omega)]; omega
    · intro k h1k h2k
      rw [← ht1 k h2k]
      exact hk k h1k (by omega)

theorem unique_src (m n : ℕ) (w : D m n) :
    ∃! r : ℕ, r < 2*len m n ∧ SrcP (len m n) (turn (len m n) r w.val).1 (turn (len m n) r w.val).2 := by
  have hL : 0 < len m n := by show 0 < m+n+1; omega
  have hw := w.property
  have key := source_good m n w
  have h0 : ht (len m n) w.val 0 = 0 := by simp [ht, H]
  have hN : ht (len m n) w.val (2*len m n) = -1 := by
    rw [ht_total hL hw]; push_cast; ring
  obtain ⟨k, _, hg, huniq⟩ := ThreePaths.cycle_lemma (ht (len m n) w.val) (2*len m n) h0 hN
    (fun i _ => (ht_steps hw i).1)
  refine ⟨k-1, ⟨hg.1, (key _ hg.1).1 hg⟩, ?_⟩
  rintro r ⟨hr, hs'⟩
  exact huniq r ((key r hr).2 hs')

end KN
