import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

namespace IG

def Pull (N d : ℕ) (B : Inv → Prop) : Prop :=
  ∀ p q, p ≤ N → q ≤ N → ∃ r s, r ≤ N ∧ s ≤ N ∧
    ∀ u v, u ∈ allInvs N → v ∈ allInvs N → B u → B v →
      (crk (theta N d u) p q ≤ crk (theta N d v) p q ↔ crk u r s ≤ crk v r s)

theorem mem_Rset_iff {N : ℕ} {y : Inv} {G : List Inv} {p q : ℕ}
    (hp : p ≤ N) (hq : q ≤ N) :
    (p, q) ∈ Rset N y G ↔ ∃ g ∈ G, crk g p q ≠ crk y p q := by
  unfold Rset
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hc⟩
    rw [List.mem_filter] at hc
    exact ⟨g, hg, by simpa using hc.2⟩
  · rintro ⟨g, hg, hne⟩
    exact ⟨g, hg, List.mem_filter.2 ⟨mem_cells.2 ⟨hp, hq⟩, by simpa using hne⟩⟩

theorem theta_mem_Kset {N d : ℕ} {B : Inv → Prop} (hP : Pull N d B)
    (hd1 : 1 ≤ d) (hd2 : d < N)
    {v : Inv} (hv : v ∈ allInvs N) (hBv : B v)
    {H : List Inv} (hH : ∀ h ∈ H, h ∈ allInvs N) (hB : ∀ h ∈ H, B h)
    {x : Inv} (hx : x ∈ Kset N v H) (hBx : B x) :
    theta N d x ∈ Kset N (theta N d v) (H.map (theta N d)) := by
  rw [mem_Kset] at hx ⊢
  obtain ⟨hxA, hdom, heq⟩ := hx
  have hdom' : ∀ p q, p ≤ N → q ≤ N →
      crk (theta N d v) p q ≤ crk (theta N d x) p q := by
    intro p q hp hq
    obtain ⟨r, s, hr, hs, hiff⟩ := hP p q hp hq
    exact (hiff v x hv hxA hBv hBx).2 (hdom r s hr hs)
  refine ⟨theta_mem hxA hd1 hd2, hdom', fun p q hp hq hn => ?_⟩
  obtain ⟨r, s, hr, hs, hiff⟩ := hP p q hp hq
  have hH2 : ∀ h ∈ H, crk (theta N d h) p q = crk (theta N d v) p q := by
    intro h hh
    by_contra hne
    apply hn
    rw [mem_Rset_iff hp hq]
    exact ⟨theta N d h, List.mem_map.2 ⟨h, hh, rfl⟩, hne⟩
  have hH3 : ∀ h ∈ H, crk h r s = crk v r s := by
    intro h hh
    have a := (hiff h v (hH h hh) hv (hB h hh) hBv).1 (le_of_eq (hH2 h hh))
    have b := (hiff v h hv (hH h hh) hBv (hB h hh)).1 (le_of_eq (hH2 h hh).symm)
    exact le_antisymm a b
  have hnot : (r, s) ∉ Rset N v H := by
    rw [mem_Rset_iff hr hs]
    rintro ⟨h, hh, hne⟩
    exact hne (hH3 h hh)
  have hxr := heq r s hr hs hnot
  have hle := (hiff x v hxA hv hBx hBv).2 (le_of_eq hxr)
  exact le_antisymm hle (hdom' p q hp hq)

end IG
