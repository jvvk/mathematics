import LeanProofs.NgonHalfDisc.Mixed
import LeanProofs.NgonHalfDisc.Refine
noncomputable section
open MeasureTheory Real Set
namespace Ngon

def bracket (m : ℝ) :=
  1 + π^2/(2*m) + π^2*(π^2-12)/(8*m^2) + π^2*((π^2)^2+30*π^2+168)/(48*m^3)

def rationalPart (m : ℝ) :=
  1 + m * (A*(6/den m 2) + 3*A^2*((720+36*(m-1))/den m 5) - B*(120/den m 4)) +
  m*(m-1)/2*(A^2*((720+36*(m-1))/den m 5)) +
  m*(m-1)*(m-2)/6*(A^3*((362880+12960*(m-1)+216*(m-1)*(m-2))/den m 8))

-- Coefficients in reverse order after clearing the rising product.
def residual (t : ℝ) :=
  (π^2)^3*(18+907*t-9288*t^2-19205*t^3-67284*t^4-118124*t^5-109584*t^6-40320*t^7) -
  (π^2)^2*(510+14610*t+164754*t^2+925974*t^3+2727264*t^4+4201224*t^5+3529440*t^6+1209600*t^7) -
  π^2*(360+12216*t+171288*t^2+1278120*t^3+5428800*t^4+12922464*t^5+15507072*t^6+6773760*t^7)

set_option maxHeartbeats 2000000 in
lemma residual_eq (m : ℝ) (hm : 0 < m) :
    rationalPart m - bracket m = residual (1/m) / 48 * m^4 / den m 8 := by
  unfold rationalPart bracket residual A B
  norm_num [den]
  field_simp
  ring

theorem rational_bound : ∃ c : ℝ, ∀ m : ℝ, 1 ≤ m →
    |rationalPart m - bracket m| ≤ c/m^4 := by
  have hc : Continuous (fun x => |residual x| / 48) := by unfold residual; fun_prop
  obtain ⟨c,hc'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image hc |>.bddAbove
  refine ⟨c,fun m hm => ?_⟩
  have hp := zero_lt_one.trans_le hm
  have h := hc' (show |residual (1/m)| / 48 ∈ (fun x => |residual x| / 48) '' Icc (0:ℝ) 1
    from ⟨1/m,⟨by positivity, (div_le_one hp).mpr hm⟩,rfl⟩)
  have hd := den_ge hp 8
  rw [residual_eq m hp,abs_div,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<48),
    abs_of_pos (pow_pos hp 4),abs_of_pos (lt_of_lt_of_le (pow_pos hp _) hd)]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans
  rw [show |residual (1/m)| / 48 * m^4 / m^8 = |residual (1/m)| / 48 / m^4 by field_simp]
  exact div_le_div_of_nonneg_right h (by positivity)
end Ngon
