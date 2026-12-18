import Mathlib
import LeanProofs.InvolutionGrothendieck.IGSelectRows
import LeanProofs.InvolutionGrothendieck.IGRanks

open IGF

namespace IG

def Witness (N d t : ℕ) (v : Inv) (H : List Inv) : Prop :=
  ∀ h ∈ H, ∀ p, d - 1 ≤ p → p ≤ d + 1 → crk h p (t - 1) = crk v p (t - 1)

theorem witness_agree {N d t : ℕ} {v : Inv} {H : List Inv} {x : Inv}
    (W : Witness N d t v H) (hd1 : 1 ≤ d) (hd2 : d < N) (ht2 : t ≤ N)
    (hx : x ∈ Kset N v H) {p : ℕ} (hp1 : d - 1 ≤ p) (hp2 : p ≤ d + 1) :
    crk x p (t - 1) = crk v p (t - 1) := by
  rw [mem_Kset] at hx
  obtain ⟨_, _, h3⟩ := hx
  apply h3 p (t - 1) (by omega) (by omega)
  intro hmem
  unfold Rset at hmem
  rw [List.mem_dedup, List.mem_flatMap] at hmem
  obtain ⟨g, hg, hc⟩ := hmem
  rw [List.mem_filter] at hc
  have hne := of_decide_eq_true hc.2
  exact hne (W g hg p hp1 hp2)

theorem witness_cutD {N d t : ℕ} {v : Inv} {H : List Inv}
    (W : Witness N d t v H) (hd1 : 1 ≤ d) (hd2 : d < N) (ht1 : 1 ≤ t) (ht2 : t ≤ N)
    (ht : t ≠ d + 1) {x : Inv} (hx : x ∈ Kset N v H) (hv : CutD d t v) :
    CutD d t x := by
  have e0 := witness_agree W hd1 hd2 ht2 hx (p := d - 1) (by omega) (by omega)
  have e1 := witness_agree W hd1 hd2 ht2 hx (p := d) (by omega) (by omega)
  have e2 := witness_agree W hd1 hd2 ht2 hx (p := d + 1) (by omega) (by omega)
  have hd : d - 1 + 1 = d := by omega
  have a := crk_succ x (d - 1) (t - 1)
  have b := crk_succ x d (t - 1)
  have a' := crk_succ v (d - 1) (t - 1)
  have b' := crk_succ v d (t - 1)
  rw [hd] at a a'
  unfold CutD at *
  split_ifs at a b a' b' <;> omega

theorem witness_cutA {N d t : ℕ} {v : Inv} {H : List Inv}
    (W : Witness N d t v H) (hd1 : 1 ≤ d) (hd2 : d < N) (ht1 : 1 ≤ t) (ht2 : t ≤ N)
    (ht : t ≠ d + 1) {x : Inv} (hx : x ∈ Kset N v H) (hv : CutA d t v) :
    CutA d t x := by
  have e0 := witness_agree W hd1 hd2 ht2 hx (p := d - 1) (by omega) (by omega)
  have e1 := witness_agree W hd1 hd2 ht2 hx (p := d) (by omega) (by omega)
  have e2 := witness_agree W hd1 hd2 ht2 hx (p := d + 1) (by omega) (by omega)
  have hd : d - 1 + 1 = d := by omega
  have a := crk_succ x (d - 1) (t - 1)
  have b := crk_succ x d (t - 1)
  have a' := crk_succ v (d - 1) (t - 1)
  have b' := crk_succ v d (t - 1)
  rw [hd] at a a'
  unfold CutA at *
  split_ifs at a b a' b' <;> omega

theorem witness_theta_D {N d t : ℕ} {v : Inv} {H : List Inv}
    (W : Witness N d t v H) (hvy : v ∈ allInvs N) (hH : ∀ h ∈ H, h ∈ allInvs N)
    (hd1 : 1 ≤ d) (hd2 : d < N) (ht1 : 1 ≤ t) (ht2 : t ≤ N) (ht : t ≠ d + 1)
    (hv : CutD d t v) (hc : ∀ h ∈ H, CutD d t h) :
    Witness N d t (theta N d v) (H.map (theta N d)) := by
  intro h' hh' p hp1 hp2
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hq : t - 1 ≠ d := by omega
  by_cases hp : p = d
  · rw [hp]
    have s1 := (selector_cutD (hH h hh) hd1 hd2 ht (hc h hh) hq).1 (by omega)
    have s2 := (selector_cutD hvy hd1 hd2 ht hv hq).1 (by omega)
    have w := W h hh (d + 1) (by omega) (by omega)
    omega
  · rw [crk_theta_off (hH h hh) hd1 hd2 (by omega) (by omega) hp hq,
      crk_theta_off hvy hd1 hd2 (by omega) (by omega) hp hq]
    exact W h hh p hp1 hp2

theorem witness_theta_A {N d t : ℕ} {v : Inv} {H : List Inv}
    (W : Witness N d t v H) (hvy : v ∈ allInvs N) (hH : ∀ h ∈ H, h ∈ allInvs N)
    (hd1 : 1 ≤ d) (hd2 : d < N) (ht1 : 1 ≤ t) (ht2 : t ≤ N) (ht : t ≠ d + 1)
    (hv : CutA d t v) (hc : ∀ h ∈ H, CutA d t h) :
    Witness N d t (theta N d v) (H.map (theta N d)) := by
  intro h' hh' p hp1 hp2
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hq : t - 1 ≠ d := by omega
  by_cases hp : p = d
  · rw [hp]
    have s1 := (selector_cutA (hH h hh) hd1 hd2 ht (hc h hh) hq).1 (by omega)
    have s2 := (selector_cutA hvy hd1 hd2 ht hv hq).1 (by omega)
    have w := W h hh (d - 1) (by omega) (by omega)
    omega
  · rw [crk_theta_off (hH h hh) hd1 hd2 (by omega) (by omega) hp hq,
      crk_theta_off hvy hd1 hd2 (by omega) (by omega) hp hq]
    exact W h hh p hp1 hp2

#print axioms witness_cutD
#print axioms witness_cutA
#print axioms witness_theta_D
#print axioms witness_theta_A

end IG
