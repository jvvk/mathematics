import Return
open Set MeasureTheory
noncomputable section
namespace Corner
variable {s : Pins} {b : Bool} {d H a : ℤ}
def excursionMass (p : ℝ) (H : ℤ) := flux p * (1/resistance p H - 1/resistance p (H+1))
theorem excursion_on_pins (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H) (hs : ahead s b a) :
    (law p q).real (excursionEvent b d H a ∩ s.area) =
      excursionMass (effective p q b d a) H * (law p q).real s.area := by
  have hp : 0 < H+1 := by omega
  have r : summit b d (H+1) a ⊆ summit b d H a := by
    intro w hw
    obtain ⟨j,l,e,g⟩ := (summit_iff hp).mp hw
    exact (summit_iff hh).mpr ⟨j,l,by omega,g⟩
  have u : excursionEvent b d H a ∩ s.area =ᵐ[law p q]
      (summit b d H a ∩ s.area) \ (summit b d (H+1) a ∩ s.area) := by
    filter_upwards [unbounded_after p q b a] with w hw
    apply propext
    constructor
    · intro v
      have t := excursion_subset hh v.1
      exact ⟨⟨t.1,v.2⟩,fun k => t.2 k.1⟩
    · exact fun v => ⟨returned hd hh hw ⟨v.1.1,fun k => v.2 ⟨k,v.1.2⟩⟩,v.1.2⟩
  rw [measureReal_congr u,measureReal_sdiff (inter_subset_inter_left _ r)
    ((summit_meas _ _ _ _).inter (Pins.meas _)),summit_mass p q hd hh hs,
      summit_mass p q hd hp hs,excursionMass]
  ring
theorem excursion_probability (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (b : Bool) (a : ℤ) :
    (law p q).real (excursionEvent b d H a) = excursionMass (effective p q b d a) H := by
  simpa [Pins.blank,Pins.area] using excursion_on_pins p q hd hh
    (s:=Pins.blank) (b:=b) (a:=a) (by simp [ahead,Pins.blank])
#print axioms excursion_probability
end Corner
