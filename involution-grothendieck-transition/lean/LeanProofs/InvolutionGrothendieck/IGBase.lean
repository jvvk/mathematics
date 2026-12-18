import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore
import LeanProofs.InvolutionGrothendieck.IGOp

open IGF

namespace IG

section Base

variable {S : Type*} [CommRing S] [IsDomain S]

/-- Purely combinatorial certificate, marked-arc base case (j<k):
K⁻={y}, K⁺={y,z}, y,z dominant, z has the involution diagram of y plus cell (k,j). -/
structure ArcBase (N : ℕ) (y : Inv) (j k : ℕ) : Prop where
  hy : y ∈ allInvs N
  domy : Dominant N y
  jk : j < k
  z_exists : ∃ z : Inv, z ∈ allInvs N ∧ Dominant N z ∧
    linv N z = linv N y + 1 ∧
    (k, j) ∉ invDiag N y ∧ invDiag N z = insert (k, j) (invDiag N y) ∧
    KmFin N y j = {y} ∧ KpFin N y k = {y, z}

theorem arc_main (β : S) (G : Inv → P S) {N : ℕ} {y : Inv} {j k : ℕ}
    (hG : IsInvGroth β N G) (h : ArcBase N y j k) : Main β G N y j k := by
  intro _ _ _
  obtain ⟨z, hz, domz, hl, hnm, hdiag, hKm, hKp⟩ := h.z_exists
  have hne : y ≠ z := by
    intro e; rw [← e] at hl; omega
  have hGy := hG.dom y h.hy h.domy
  have hGz := hG.dom z hz domz
  rw [hdiag, Finset.prod_insert hnm] at hGz
  have hGz' : G z = xsP β j k * G y := by rw [hGz, hGy]
  have e1 : linv N z - linv N y = 1 := by omega
  unfold Sy
  rw [hKm, hKp, Finset.sum_singleton, Finset.sum_pair hne, e1, hGz']
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul]
  ring

/-- Certificate for a marked central fixed point r=j=k: K⁻ ∈ {{y},{y,zm}}, K⁺={y,zp}. -/
structure FixedBase (N : ℕ) (y : Inv) (j k : ℕ) where
  hy : y ∈ allInvs N
  jk : j = k
  zp : Inv
  hzp : linv N zp = linv N y + 1
  hne_p : y ≠ zp
  Kp : KpFin N y k = {y, zp}
  zm : Option Inv
  Km : KmFin N y j = match zm with | none => {y} | some w => {y, w}
  hzm : ∀ w, zm = some w → linv N w = linv N y + 1 ∧ y ≠ w

def FixedPolyId (β : S) (G : Inv → P S) (y : Inv) (j : ℕ)
    (zm : Option Inv) (zp : Inv) : Prop :=
  (1 + MvPolynomial.C β * xsP β j j) *
      (G y + (match zm with | none => 0 | some w => MvPolynomial.C β * G w))
    = G y + MvPolynomial.C β * G zp

theorem fixed_main (β : S) (G : Inv → P S) {N : ℕ} {y : Inv} {j k : ℕ}
    (h : FixedBase N y j k) (hp : FixedPolyId β G y j h.zm h.zp) :
    Main β G N y j k := by
  intro _ _ _
  have hjk := h.jk
  subst hjk
  have e1 : linv N h.zp - linv N y = 1 := by have := h.hzp; omega
  have hR : Sy β G N y (KpFin N y j) = G y + MvPolynomial.C β * G h.zp := by
    unfold Sy
    rw [h.Kp, Finset.sum_pair h.hne_p, e1]
    simp
  have hS : Sy β G N y (KmFin N y j)
      = G y + (match h.zm with | none => 0 | some w => MvPolynomial.C β * G w) := by
    unfold Sy
    rcases hz : h.zm with _ | w
    · have hK : KmFin N y j = {y} := by simpa [hz] using h.Km
      rw [hK, Finset.sum_singleton]
      simp
    · have hK : KmFin N y j = {y, w} := by simpa [hz] using h.Km
      obtain ⟨hw1, hw2⟩ := h.hzm w hz
      have e2 : linv N w - linv N y = 1 := by omega
      rw [hK, Finset.sum_pair hw2, e2]
      simp
  rw [hR, hS]
  exact hp

end Base

end IG

#print axioms IG.arc_main
#print axioms IG.fixed_main
